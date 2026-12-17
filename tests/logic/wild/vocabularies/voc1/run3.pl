main :- I = [wasInformedBy(_,a2,a1,[]), used(_,a2,e0,_,[]), wasStartedBy(_,a3,e0,a1,_,[])],
  ( valid(I) -> writeln(valid) ; writeln(invalid) ).
