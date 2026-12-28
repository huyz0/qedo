---- MODULE M ----
\* What a specification can promise, and all kinds of properties.
EXTENDS Naturals
CONSTANT N
VARIABLES at, lamp

vars == <<at, lamp>>
Kid == 0..N

Init == /\ at = [k \in Kid |-> "home"]
        /\ lamp = 0

Go(k) == /\ at[k] = "home"
         /\ at' = [at EXCEPT ![k] = "school"]
         /\ UNCHANGED lamp
Return(k) == /\ at[k] = "school"
             /\ at' = [at EXCEPT ![k] = "home"]
             /\ UNCHANGED lamp
Switch == lamp' = 1 - lamp /\ UNCHANGED at

Next == Switch \/ \E k \in Kid : Go(k) \/ Return(k)

Kids == \A k \in Kid : /\ WF_at(Go(k))
                       /\ k # 0 => SF_<<at>>(Return(k))
                       /\ IF k = 0 THEN WF_vars(Return(k)) ELSE TRUE
Light == LET Dark == Switch /\ lamp = 1 IN WF_vars(Dark)

Spec == Init /\ [][Next]_vars /\ Kids /\ (Light /\ <>[][lamp = 1]_lamp)

Places == [Kid -> {"home", "school"}]
TypeOK == at \in Places /\ lamp \in 0..1
AllHome(when) == \A k \in Kid : at[k] = when
Start == AllHome("home")

Safe == Start /\ []TypeOK /\ \A k \in Kid : [](at[k] # "away")
Moves == [][LET Same(k) == at'[k] = at[k] IN
              \E k \in Kid : \A j \in Kid \ {k} : Same(j)]_at
Often == \A k \in Kid : []<><<Return(k)>>_at
Later == \A k \in Kid : LET here(place) == at[k] = place IN
           /\ here("home") ~> here("school")
           /\ []<>here("home") \/ <>[]here("school")
Ends == Spec => <>[](lamp = lamp)
Some == LET all == at IN
        \E k \in Kid : ~<>[](LET there == all[k] IN there = "school")
====
