Read("export_groups.g");
for n in Filtered([3,5..99], m -> true) do
  for i in [1..NumberSmallGroups(n)] do
    if not IsAbelian(SmallGroup(n, i)) then
      ExportGroup(n, i, Concatenation("gapgrp/SG_", String(n), "_", String(i), ".grp"));
      Print(n, " ", i, " ", Size(AutomorphismGroup(SmallGroup(n,i))), "\n");
    fi;
  od;
od;
QUIT;
