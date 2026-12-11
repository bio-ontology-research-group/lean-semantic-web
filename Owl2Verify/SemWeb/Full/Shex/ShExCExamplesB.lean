import Owl2Verify.SemWeb.Full.Shex.ShExCExamples

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExCExamplesB

  Continuation of `ShExCExamples.lean` (helpers `exPre`, `agree`, `agreeWith`, `sch`).
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExCChecks

open ShExC ShExJ

/-- Sec. 5.7.2 (document line 2418): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L2418 : agree
  r##"ex:PersonShape {
      foaf:name .
    }
    ex:EmployeeShape {
      ex:dependent
        @ex:PersonShape
          *
    }"##
  r##"{"type" : "Schema",
  "shapes" : [ {
    "id" : "http://schema.example/#PersonShape",
    "type" : "Shape",
    "expression" : {
      "type" : "TripleConstraint",
      "predicate" : "http://xmlns.com/foaf/0.1/name"
    }
  }, {
    "id" : "http://schema.example/#EmployeeShape",
    "type" : "Shape",
    "expression" : {
      "type" : "TripleConstraint",
      "predicate" : "http://schema.example/#dependent",
      "valueExpr" : "http://schema.example/#PersonShape",
      "min" : 0,
      "max" : -1
    }
  } ]
}"## = true := by decide +kernel

/-- Sec. 5.7.2 (document line 2463): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L2463 : agree
  r##"ex:S1 {
  &ex:MissingShapeExpr
}"##
  r##"{ "type":"Schema", "shapes": [
    { "id": "http://schema.example/#S1",
      "type":"Shape", "expression":
        "http://schema.example/#MissingShapeExpr"
} ] }"## = true := by decide +kernel

/-- Sec. 5.7.2 (document line 2476): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L2476 : agree
  r##"ex:CustomerShape {
      $ex:discountExpr
        ex:discount .
    }
    ex:EmployeeShape {
      ex:contactFor
        @ex:discountExpr
    }"##
  r##"{"type" : "Schema",
  "shapes" : [ {
    "id" : "http://schema.example/#CustomerShape",
    "type" : "Shape",
    "expression" : {
      "id" : "http://schema.example/#discountExpr",
      "type" : "TripleConstraint",
      "predicate" : "http://schema.example/#discount"
    }
  }, {
    "id" : "http://schema.example/#EmployeeShape",
    "type" : "Shape",
    "expression" : {
      "type" : "TripleConstraint",
      "predicate" : "http://schema.example/#contactFor",
      "valueExpr" : "http://schema.example/#discountExpr"
    }
  } ]
}"## = true := by decide +kernel

/-- Sec. 5.7.2 (document line 2517): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L2517 : agree
  r##"ex:PersonShape
      @ex:EmployeeShape AND {
        foaf:name .
      }
    ex:EmployeeShape
      @ex:PersonShape AND {
        ex:employeeNumber .
    }"##
  r##"{"type" : "Schema",
  "shapes" : [ {
    "id" : "http://schema.example/#PersonShape",
    "type" : "ShapeAnd",
    "shapeExprs" : [ "http://schema.example/#EmployeeShape", {
      "type" : "Shape",
      "expression" : {
        "type" : "TripleConstraint",
        "predicate" : "http://xmlns.com/foaf/0.1/name"
      }
    } ]
  }, {
    "id" : "http://schema.example/#EmployeeShape",
    "type" : "ShapeAnd",
    "shapeExprs" : [ "http://schema.example/#PersonShape", {
      "type" : "Shape",
      "expression" : {
        "type" : "TripleConstraint",
        "predicate" : "http://schema.example/#employeeNumber"
      }
    } ]
  } ] }"## = true := by decide +kernel

/-- Sec. 5.7.3 (document line 2594): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L2594 : agree
  r##"ex:PersonShape {
      $ex:nameExpr foaf:name .
    }
    ex:EmployeeShape {
      &ex:nameExpr ;
      ex:employeeNumber .
    }"##
  r##"{ "type":"Schema", "shapes": [
    { "id": "http://schema.example/#PersonShape",
      "type":"Shape", "expression": {
        "id": "http://schema.example/#nameExpr",
        "type": "TripleConstraint",
        "predicate": "http://xmlns.com/foaf/0.1/name"
      } },
    { "id": "http://schema.example/#EmployeeShape",
      "type":"Shape", "expression": { "type":"EachOf", "expressions": [
        "http://schema.example/#nameExpr",
        { "type": "TripleConstraint",
          "predicate": "http://schema.example/#employeeNumber" }
] } } ] }"## = true := by decide +kernel

/-- Sec. 5.7.3 (document line 2625): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L2625 : agree
  r##"ex:S1 {
      &ex:missingTripleExpr
    }"##
  r##"{ "type":"Schema", "shapes": [
    { "id": "http://schema.example/#S1",
      "type":"Shape", "expression":
        "http://schema.example/#missingTripleExpr"
} ] }"## = true := by decide +kernel

/-- Sec. 5.7.4 (document line 2741): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L2741 : agree
  r##"ex:S {ex:p NOT @ex:S}"##
  r##"{ "type": "Schema", "shapes": [
    { "id": "http://schema.example/#S",
      "type": "Shape",
      "expression": { "type": "TripleConstraint",
        "predicate": "http://schema.example/#p",
        "valueExpr": { "type": "ShapeNot",
          "shapeExpr": "http://schema.example/#S" } } }
  ] }"## = true := by decide +kernel

/-- Sec. 5.7.4 (document line 2762): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L2762 : agree
  r##"ex:US {ex:Up NOT @ex:UT}
ex:UT { ex:Uq @ex:US}"##
  r##"{ "type": "Schema",
  "shapes": [
    { "id": "http://schema.example/#US",
      "type": "Shape",
      "expression": { "type": "TripleConstraint",
        "predicate": "http://schema.example/#Up",
        "valueExpr": { "type": "ShapeNot",
          "shapeExpr": "http://schema.example/#UT" } } },
    { "id": "http://schema.example/#UT",
      "type": "Shape",
      "expression": { "type": "TripleConstraint",
        "predicate": "http://schema.example/#Uq",
        "valueExpr": "http://schema.example/#US" } }
  ] }"## = true := by decide +kernel

/-- Sec. 5.7.4 (document line 2795): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L2795 : agree
  r##"ex:S {
      ex:p
        NOT
          @ex:T
    }
    ex:T {
      ex:q
        @ex:S
    }"##
  r##"{"type" : "Schema",
  "shapes" : [ {
    "id" : "http://schema.example/#S",
    "type" : "Shape",
    "expression" : {
      "type" : "TripleConstraint",
      "predicate" : "http://schema.example/#p",
      "valueExpr" : {
        "type" : "ShapeNot",
        "shapeExpr" : "http://schema.example/#T"
      }
    }
  } , {
    "id" : "http://schema.example/#T",
    "type" : "Shape",
    "expression" : {
      "type" : "TripleConstraint",
      "predicate" : "http://schema.example/#q",
      "valueExpr" : "http://schema.example/#S"
    }
  } ] }"## = true := by decide +kernel

/-- Sec. 5.7.4 (document line 2843): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L2843 : agree
  r##"ex:T {
      ex:p
        @ex:S
    }
    ex:S
     (NOT
        @ex:T)
     AND @ex:U
     ex:U ."##
  r##"{"type" : "Schema",
  "shapes" : [ {
    "id" : "http://schema.example/#T",
    "type" : "Shape",
    "expression" : {
      "type" : "TripleConstraint",
      "predicate" : "http://schema.example/#p",
      "valueExpr" : "http://schema.example/#S"
    }
  } , {
    "id" : "http://schema.example/#S",
    "type" : "ShapeAnd",
    "shapeExprs" : [ {
      "type" : "ShapeNot",
      "shapeExpr" : "http://schema.example/#T"
    }, "http://schema.example/#U" ]
  }, {
    "id" : "http://schema.example/#U",
    "type" : "Shape"
  } ] }"## = true := by decide +kernel

/-- Sec. 5.7.4 (document line 2888): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L2888 : agree
  r##"ex:T {
      ex:p
        @ex:S
    }
    ex:S
      NOT
                     (
                       (NOT
                          @ex:T)
                       AND @ex:U )
    ex:U ."##
  r##"{"type" : "Schema",
  "shapes" : [{
    "id" : "http://schema.example/#T",
    "type" : "Shape",
    "expression" : {
      "type" : "TripleConstraint",
      "predicate" : "http://schema.example/#p",
      "valueExpr" : "http://schema.example/#S"
    }
  } , {
    "id" : "http://schema.example/#S",
    "type" : "ShapeNot",
    "shapeExpr" : {
      "type" : "ShapeAnd",
      "shapeExprs" : [ {
        "type" : "ShapeNot",
        "shapeExpr" : "http://schema.example/#T"
      }, "http://schema.example/#U" ]
    }
  }, {
    "id" : "http://schema.example/#U",
    "type" : "Shape"
  } ] }"## = true := by decide +kernel

/-- Sec. 5.7.4 (document line 2939): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L2939 : agree
  r##"ex:T {
      ex:p
        NOT
          @ex:S
    }
    ex:U {
      ex:q
        @ex:S
    }
    ex:S
      (NOT
         @ex:T)
      AND @ex:U"##
  r##"{"type" : "Schema",
  "shapes" : [{
    "id" : "http://schema.example/#T",
    "type" : "Shape",
    "expression" : {
      "type" : "TripleConstraint",
      "predicate" : "http://schema.example/#p",
      "valueExpr" : {
        "type" : "ShapeNot",
        "shapeExpr" : "http://schema.example/#S"
      }
    }
  } , {
    "id" : "http://schema.example/#U",
    "type" : "Shape",
    "expression" : {
      "type" : "TripleConstraint",
      "predicate" : "http://schema.example/#q",
      "valueExpr" : "http://schema.example/#S"
    }
  }, {
    "id" : "http://schema.example/#S",
    "type" : "ShapeAnd",
    "shapeExprs" : [ {
      "type" : "ShapeNot",
      "shapeExpr" : "http://schema.example/#T"
    }, "http://schema.example/#U" ]
  } ] }"## = true := by decide +kernel

/-- Sec. 5.7.4 (document line 3001): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L3001 : agree
  r##"ex:T {
      ex:p
        NOT
          @ex:S
    }
    ex:U {
      ex:q .
    }
    ex:S
      (NOT
         @ex:T)
    AND @ex:U"##
  r##"{"type" : "Schema",
  "shapes" : [{
    "id" : "http://schema.example/#T",
    "type" : "Shape",
    "expression" : {
      "type" : "TripleConstraint",
      "predicate" : "http://schema.example/#p",
      "valueExpr" : {
        "type" : "ShapeNot",
        "shapeExpr" : "http://schema.example/#S"
      }
    }
  } , {
    "id" : "http://schema.example/#U",
    "type" : "Shape",
    "expression" : {
      "type" : "TripleConstraint",
      "predicate" : "http://schema.example/#q"
    }
  }, {
    "id" : "http://schema.example/#S",
    "type" : "ShapeAnd",
    "shapeExprs" : [ {
      "type" : "ShapeNot",
      "shapeExpr" : "http://schema.example/#T"
    }, "http://schema.example/#U" ]
  } ] }"## = true := by decide +kernel


end ShExCChecks

end Owl2Verify.SemWeb.Full.Shex
