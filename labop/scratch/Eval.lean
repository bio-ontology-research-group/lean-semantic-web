import LeanSemanticWeb.Specs.LabOp.Execution
open LeanSemanticWeb.Specs.LabOp
def s (x : Str) : String := String.ofList x
def cid (c : ClassId) : String := s!"{repr c.ns}:{s c.name}"
#eval (umlClasses.length, labopClasses.length, (allStatements umlClasses).length, (allStatements labopClasses).length, (allStatements importedClasses).length)
#eval ((labopClasses ++ umlClasses).map (·.id)).filter isTopLevelClass |>.map cid
-- classes not TopLevel and not the stated type of any reference property
#eval ((labopClasses ++ umlClasses).map (·.id)).filter (fun c => !isTopLevelClass c && !(allStatements allClasses).any (fun cp => match cp.2.type with | .cls t => isA allClasses c t && decide (t ≠ cIdentified) | _ => false)) |>.map cid
-- naming convention: property named like the class it points to, without "has"
#eval (allStatements allClasses).filter (fun cp => match cp.2.type with | .cls t => (match cp.2.id.name, t.name with | a :: as, b :: bs => a.toUpper == b && as == bs | _, _ => false) | _ => false) |>.map fun cp => (cid cp.1, s cp.2.id.name)
#eval (allStatements allClasses).filter (fun cp => (lcs% "has").isPrefixOf cp.2.id.name) |>.map fun cp => (cid cp.1, s cp.2.id.name)
-- specializations listed vs derived
#eval (umlClasses ++ labopClasses).filter (fun c => c.specializations != ((umlClasses ++ labopClasses).filter (fun d => d.parent == some c.id)).map (·.id.name)) |>.map fun c => (cid c.id, c.specializations.map s, ((umlClasses ++ labopClasses).filter (fun d => d.parent == some c.id)).map (fun d => cid d.id))
#eval firstEventStatements.map fun cp => (cid cp.1, repr cp.2.card)
-- concrete (not called abstract) classes that have subclasses
#eval (allClasses.filter fun c => !abstractInText.contains c.id && allClasses.any (fun d => d.parent == some c.id)).map (fun c => cid c.id)
#eval (allStatements allClasses).filter (fun cp => cp.2.kind == .reference && (match cp.2.type with | .cls _ => false | _ => true)) |>.map fun cp => (cid cp.1, s cp.2.id.name)
#eval digits 0 ++ digits 7 ++ digits 120
