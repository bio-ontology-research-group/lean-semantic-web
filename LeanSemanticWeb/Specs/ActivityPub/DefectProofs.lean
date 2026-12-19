import LeanSemanticWeb.Specs.ActivityPub

/-!
  Defect statements for the ActivityPub module (batch d14).  Readings are defined here as
  small helpers over the module's `Json`, `Env` and example server definitions.
-/

namespace LeanSemanticWeb.Specs.ActivityPub.DefectProofs
open LeanSemanticWeb.Specs.ActivityPub LeanSemanticWeb.Specs.ActivityPub.Ex

/-- Reading A of 7.1.2 "the values of to, cc, and/or audience on the original object being
    forwarded": the object is the received activity (the module's reading, `forwardProps` of the
    activity itself).  Own helper. -/
def targetsA (a : Json) : List IRI := forwardProps.flatMap a.refsOf

/-- Reading B: "object" is read literally as the activity's `object` property: the addressing of
    the embedded `object`.  Own helper. -/
def targetsB (a : Json) : List IRI :=
  (a.embedded "object").flatMap fun o => forwardProps.flatMap o.refsOf

/-- ACTIVITY-PUB-O8, 7.1.2: "the original object being forwarded" can be the received activity
    or its `object`; on Ben's reply (the module's own forwarding example) reading A targets the
    followers collection, reading B targets nothing, so the two readings differ.  (Reading A is
    the one the module's forwarding example, `sentTo ... = [carol inbox]`, relies on.) -/
theorem activity_pub_o8_forwarded_object_ambiguous :
    targetsA benReply = ["https://social.example/alyssa/followers/"] ∧
    targetsB benReply = [] ∧ targetsA benReply ≠ targetsB benReply := by
  decide +kernel

/-- Reading 1 of "the actor's namespace" (3.1): the origin (scheme and authority) of the
    actor's IRI.  Own helper, using the module's `refOrigin`. -/
def inNamespace1 (actor id : String) : Bool := refOrigin actor == refOrigin id

/-- Reading 2: the IRI path-prefixed by the actor's IRI.  Own helper. -/
def inNamespace2 (actor id : String) : Bool := id.startsWith (actor ++ "/")

/-- ACTIVITY-PUB-O10, 3.1: "namespace" is not defined; an id minted on the server's origin but
    outside the actor's path is in the actor's namespace for reading 1 and not for reading 2;
    both readings accept an id below the actor's IRI.  (The module reads it as reading 1:
    `Env.WF.mint_origin`.) -/
theorem activity_pub_o10_actor_namespace_ambiguous :
    inNamespace1 "https://social.example/alyssa" "https://social.example/objects/1" = true ∧
    inNamespace2 "https://social.example/alyssa" "https://social.example/objects/1" = false ∧
    inNamespace1 "https://social.example/alyssa" "https://social.example/alyssa/objects/1" = true ∧
    inNamespace2 "https://social.example/alyssa" "https://social.example/alyssa/objects/1" = true := by
  decide +kernel

end LeanSemanticWeb.Specs.ActivityPub.DefectProofs
