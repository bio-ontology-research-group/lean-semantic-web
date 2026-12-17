% usage: swipl -g main run.pl   (run inside orig/ or swap/ dir via -s)
main :-
  I = [wasInformedBy(_,a2,a1,[]), used(_,a2,e0,_,[]), wasStartedBy(_,a3,e0,a1,_,[])],
  normalize(I,J),
  length(J,N), format("size ~w~n",[N]),
  forall(member(X,J), (print(X),nl)).
