# Export SmallGroup(n,i) as a .grp file for snev.c (identity first).
# Usage inside GAP: ExportGroup(n, i, "path");
ExportGroup := function(n, i, path)
  local G, els, idx, out, x, y, A, gens, ag, Z, mg;
  G := SmallGroup(n, i);
  els := Concatenation([One(G)], Filtered(AsSSortedList(G), x -> x <> One(G)));
  idx := function(x) return Position(els, x) - 1; end;
  out := OutputTextFile(path, false);
  SetPrintFormattingStatus(out, false);
  AppendTo(out, n, "\n");
  for x in els do
    AppendTo(out, JoinStringsWithSeparator(List(els, y -> String(idx(x*y))), " "), "\n");
  od;
  AppendTo(out, JoinStringsWithSeparator(List(els, x -> String(idx(x^-1))), " "), "\n");
  A := AutomorphismGroup(G);
  ag := SmallGeneratingSet(A);
  if Length(ag) = 0 then ag := [IdentityMapping(G)]; fi;
  AppendTo(out, Length(ag), "\n");
  for x in ag do
    AppendTo(out, JoinStringsWithSeparator(List(els, y -> String(idx(Image(x, y)))), " "), "\n");
  od;
  Z := Centre(G);
  mg := MinimalGeneratingSet(G);
  if Length(mg) = 0 then mg := [One(G)]; fi;
  AppendTo(out, Size(A), " ", Size(Z), " ", Length(mg), " ",
           JoinStringsWithSeparator(List(mg, idx), " "), "\n");
  CloseStream(out);
end;
