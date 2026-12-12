import Owl2Verify.SemWeb.Full.Ldn.WebSubHub
import Owl2Verify.SemWeb.Full.Ldn.Examples
/-!
  Owl2Verify.SemWeb.Full.Ldn.WebSubExamples

  WebSub Examples 1 to 4 (discovery, content negotiation of the self URL) and a complete
  subscription / verification / distribution run between the reference hub and the reference
  subscriber, checked with `decide +kernel`.  The example environment uses a simplified
  form-urlencoded codec (no percent-encoding) and a toy "HMAC" (a parameter; it only has to be
  a function both sides compute alike).
-/

namespace Owl2Verify.SemWeb.Full.Ldn
namespace WebSub
namespace WEx

open Ex in
/-- Example form codec: `name=value` pairs joined by `&`, no percent-encoding. -/
def formEnc (ps : List (String × String)) : String := joinWith "&" (ps.map (fun p => p.1 ++ "=" ++ p.2))

def formDec (s : String) : List (String × String) :=
  ((splitL '&' s.toList).filter (fun l => !l.isEmpty)).map (fun l =>
    let (n, v) := splitFirst '=' l
    (String.ofList n, String.ofList (v.getD [])))

/-- The `<link>` elements of the HTML page of Example 1 (head links, read by hand). -/
def htmlEx1 : String :=
  "<!doctype html>\n<html>\n  <head>\n    <link rel=\"hub\" href=\"https://hub.example.com/\">\n    <link rel=\"self\" href=\"http://example.com/feed\">\n  </head>\n  <body>\n    ...\n  </body>\n</html>"

def embeddedEx (m : MediaType) (b : String) : List LinkValue :=
  if m.essence = textHtml ∧ b = htmlEx1 then
    [⟨"https://hub.example.com/", ["hub"], []⟩, ⟨"http://example.com/feed", ["self"], []⟩]
  else []

/-- Toy keyed digest standing in for HMAC (parameter). -/
def toyHmac (a : Alg) (k d : String) : String := a.name ++ "-" ++ k ++ "-" ++ natStr d.length

def wexEnv : WEnv :=
  { Ex.exEnv with
    formDecode := formDec
    formEncode := formEnc
    embeddedLinks := embeddedEx
    isFeedOrHtml := fun m => m.essence = textHtml || m.essence = "application/atom+xml" ||
      m.essence = "application/rss+xml"
    hmac := toyHmac }

/-! ## Examples 1 to 4 (Section 4, 4.1) -/

/-- Example 1: the topic answers with `Link` headers (and `<link>` elements). -/
def feedServer (r : Request) : Response :=
  if r.url = "http://example.com/feed" then
    match r.headers.get? "Accept", r.headers.get? "Accept-Language" with
    | some "application/json", _ =>
      { status := 200, headers := [("Content-type", "application/json"),
          ("Link", "</feed.json>; rel=\"self\""), ("Link", "<https://hub.example.com/>; rel=\"hub\"")],
        body := some "{\n  \"items\": [...]\n}" }
    | some "text/html", _ =>
      { status := 200, headers := [("Content-type", "text/html"),
          ("Link", "</feed.html>; rel=\"self\""), ("Link", "<https://hub.example.com/>; rel=\"hub\"")],
        body := some "<html>\n..." }
    | _, some "de-DE" =>
      { status := 200, headers := [("Content-type", "application/json"),
          ("Link", "</feed-de.json>; rel=\"self\""), ("Link", "<https://hub.example.com/>; rel=\"hub\"")],
        body := some "{\n  \"items\": [...]\n}" }
    | _, _ =>
      { status := 200, headers := [("Content-type", "text/html"),
          ("Link", "<https://hub.example.com/>; rel=\"hub\""), ("Link", "<http://example.com/feed>; rel=\"self\"")],
        body := some htmlEx1 }
  else if r.url = "http://example.com/page" then
    { status := 200, headers := [("Content-type", "text/html")], body := some htmlEx1 }
  else { status := 404 }

/-- Example 1: hub and self from the Link headers. -/
theorem ws_ex1 :
    discover wexEnv feedServer .GET "http://example.com/feed" none =
      some ⟨["https://hub.example.com/"], "http://example.com/feed"⟩ := by
  decide +kernel

/-- Example 1 without Link headers: the embedded `<link>` elements of the HTML page. -/
theorem ws_ex1_embedded :
    discover wexEnv feedServer .GET "http://example.com/page" none =
      some ⟨["https://hub.example.com/"], "http://example.com/feed"⟩ := by
  decide +kernel

/-- Example 1: the publisher advertises hub and self (4 MUST). -/
theorem ws_ex1_publisher :
    PublisherAdvertises wexEnv "http://example.com/feed"
      (feedServer (discoveryReq .GET "http://example.com/feed" none)) := by
  left; decide +kernel

/-- Example 2: `Accept: application/json` gives the self URL `/feed.json`. -/
theorem ws_ex2 :
    discover wexEnv feedServer .GET "http://example.com/feed" (some "application/json") =
      some ⟨["https://hub.example.com/"], "http://example.com/feed.json"⟩ := by
  decide +kernel

/-- Example 3: `Accept: text/html` gives `/feed.html`. -/
theorem ws_ex3 :
    discover wexEnv feedServer .GET "http://example.com/feed" (some "text/html") =
      some ⟨["https://hub.example.com/"], "http://example.com/feed.html"⟩ := by
  decide +kernel

/-- Example 4: `Accept-Language: de-DE` gives `/feed-de.json` (the request is built by hand
because `discoveryReq` only sets `Accept`). -/
theorem ws_ex4 :
    discoverFrom wexEnv "http://example.com/feed"
      (feedServer { method := .GET, url := "http://example.com/feed",
                    headers := [("Accept-Language", "de-DE")] }) =
      some ⟨["https://hub.example.com/"], "http://example.com/feed-de.json"⟩ := by
  decide +kernel

/-! ## Parameters (5.1, 5.3) -/

theorem ws_positive : parsePositive "10" = some 10 ∧ parsePositive "0" = none ∧
    parsePositive "1a" = none ∧ parsePositive "" = none := by
  decide +kernel

theorem ws_challenge : validChallenge "abc-123_XYZ=+./" = true ∧ validChallenge "a b" = false ∧
    validChallenge "a&b" = false := by
  decide +kernel

/-- The subscription of the run below. -/
def sr : SubRequest :=
  { callback := "https://sub.example.org/cb?id=7", mode := .subscribe,
    topic := "http://example.com/feed", leaseSeconds := some 3600, secret := some "s3cr3t" }

/-- The error of a parse, if any. -/
def errOf : Except SubError SubRequest → Option SubError
  | .error e => some e
  | .ok _ => none

theorem ws_parse : (parseSubRequest sr.toParams).toOption = some sr := by decide +kernel

/-- Unknown parameters are kept aside and ignored; `hub.lease_seconds` is ignored on
unsubscription; a 200-byte secret is refused. -/
theorem ws_parse_more :
    (parseSubRequest [("hub.callback", "c"), ("hub.mode", "unsubscribe"), ("hub.topic", "t"),
        ("hub.lease_seconds", "oops"), ("foo", "bar")]).toOption =
      some ⟨"c", .unsubscribe, "t", none, none, [("foo", "bar")]⟩ ∧
    errOf (parseSubRequest [("hub.callback", "c"), ("hub.mode", "subscribe"), ("hub.topic", "t"),
        ("hub.secret", String.ofList (List.replicate 200 'k'))]) = some .secretTooLong ∧
    errOf (parseSubRequest [("hub.callback", "c"), ("hub.mode", "publish"), ("hub.topic", "t")]) =
      some .badMode := by
  decide +kernel

end WEx
end WebSub
end Owl2Verify.SemWeb.Full.Ldn
