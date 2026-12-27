---- MODULE lists ----
Two == /\ a
       /\ b
Nested ==
  /\ a
  /\ \/ b
     \/ c
     \/ /\ d
        /\ e
  /\ f
Inline == /\ a /\ b
          /\ c \/ d
Ends ==
     /\ a
     /\ b
  => c
Longer ==
  \/ a
  /\ b
Mixed == \/ /\ a
            /\ b
         \/ c
Inside == (/\ a
           /\ b)
Words ==
  /\ IF a
       THEN b
       ELSE c
  /\ LET d == 1
         e == 2
     IN d
  /\ \A g \in S :
       /\ g
       /\ h
  /\ CASE a -> b
       [] c -> d
Tabs ==
	/\ a
        /\ b
  	/\ c
DeepTabs ==
                /\ a
		/\ b
   	     	/\ c
Not == a \land
         b
Applied == /\ a
           /\ b
  '
EdgeTabs ==
      	/\ a
       	/\ b
        /\ c
====
