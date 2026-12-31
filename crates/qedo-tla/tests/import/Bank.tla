---- MODULE Bank ----
EXTENDS Naturals, Sequences, TLC, Json, VectorClocks, IOUtils
VARIABLE x
Raw == ndJsonDeserialize("Bank.ndjson")
Log == LET entries == SubSeq(Raw, 2, Len(Raw))
       IN CausalOrder(entries, LAMBDA r: r.vc, LAMBDA r: r.node, LAMBDA v: DOMAIN v)
Init == x = 0
Next == x' = x + 1
Spec == Init /\ [][Next]_x
Projection == x % 1
Guard == LET i == TLCGet ( "level" ) IN /\ i <= Len(Log)
                                    /\ Log[i].number = x'
Accepted == LET d == TLCGet("stats").diameter IN
            IF d - 1 = Len(Log) THEN TRUE ELSE Print("bad", FALSE)
====
