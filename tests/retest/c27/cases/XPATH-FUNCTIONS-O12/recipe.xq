(: recipe of F&O 3.1 19.1.4 eg:convertTZtoString, run verbatim-in-spirit in Saxon :)
declare function local:convertTZtoString($tz as xs:dayTimeDuration?) as xs:string {
  if (empty($tz)) then ""
  else
    let $tzh := hours-from-duration($tz)
    let $tzm := minutes-from-duration($tz)
    let $plusMinus := if ($tzh >= 0) then "+" else "-"
    let $tzhs := fn:format-integer(fn:abs($tzh), "00")
    let $tzms := fn:format-integer(fn:abs($tzm), "00")
    return concat($plusMinus, $tzhs, ":", $tzms)
};
for $tz in (xs:dayTimeDuration("-PT30M"), xs:dayTimeDuration("PT30M"), xs:dayTimeDuration("-PT1H30M"), xs:dayTimeDuration("PT0S"))
return concat(string($tz), " => ", local:convertTZtoString($tz))
