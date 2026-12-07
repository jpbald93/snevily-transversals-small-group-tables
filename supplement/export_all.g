Read("export_groups.g");
for n in [2..24] do
  for i in [1..NumberSmallGroups(n)] do
    ExportGroup(n, i, Concatenation("gapgrp/SG_", String(n), "_", String(i), ".grp"));
  od;
od;
for n in [27] do
  for i in [1..NumberSmallGroups(n)] do
    ExportGroup(n, i, Concatenation("gapgrp/SG_", String(n), "_", String(i), ".grp"));
  od;
od;
Print(IdGroup(Group((1,2,3,4,5,6,7),(2,3,5)(4,7,6))), "\n");
QUIT;
