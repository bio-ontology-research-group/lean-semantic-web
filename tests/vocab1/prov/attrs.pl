% PROV-CONSTRAINTS Inference 16 / 21 with non-empty attribute lists (Definition 2: entity(e) = entity(e,[]))
main :-
  I = [entity(e1,[attr1]), specializationOf(e2,e1)],
  normalize(I,J),
  length(J,N), format("size ~w~n",[N]),
  forall(member(X,J), (print(X),nl)).
