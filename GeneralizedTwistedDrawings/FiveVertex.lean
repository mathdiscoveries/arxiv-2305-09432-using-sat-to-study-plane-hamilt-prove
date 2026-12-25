/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedTwistedDrawings.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FinCases

@[expose] public section

namespace GeneralizedTwistedDrawings

/-!
# Section 5: Complete Six-Vertex Table Enumeration and Five-Vertex Corollary (`n = 5, 6`)

Proves `six_vertex_normalized_tables_witness` (Auxiliary 4) and
`five_vertex_corollary_five_and_six` (Core 3a) via pure-kernel enumeration of all `132` normalized
locally-`T_5` six-vertex crossing tables and explicit crossing-free 9-edge Hamiltonian witnesses.
-/

private structure Table10 where
  c0 : Fin 3
  c1 : Fin 3
  c2 : Fin 3
  c3 : Fin 3
  c4 : Fin 3
  c5 : Fin 3
  c6 : Fin 3
  c7 : Fin 3
  c8 : Fin 3
  c9 : Fin 3
  deriving DecidableEq

private def crossPairOfCode (a b c d : Fin 6) (code : Fin 3) : Sym2 (Sym2 (Fin 6)) :=
  match code with
  | ⟨0, _⟩ => s(s(a, d), s(b, c))
  | ⟨1, _⟩ => s(s(a, b), s(c, d))
  | ⟨2, _⟩ => s(s(a, c), s(b, d))

private def all15Quads : List (Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
  [ (0, 1, 2, 3), (0, 1, 2, 4), (0, 1, 3, 4), (0, 2, 3, 4), (1, 2, 3, 4),
    (0, 1, 2, 5), (0, 1, 3, 5), (0, 1, 4, 5), (0, 2, 3, 5), (0, 2, 4, 5),
    (0, 3, 4, 5), (1, 2, 3, 5), (1, 2, 4, 5), (1, 3, 4, 5), (2, 3, 4, 5) ]

private def tablePairsList (t : Table10) : List (Sym2 (Sym2 (Fin 6))) :=
  [ crossPairOfCode 0 1 2 3 0,
    crossPairOfCode 0 1 2 4 0,
    crossPairOfCode 0 1 3 4 0,
    crossPairOfCode 0 2 3 4 0,
    crossPairOfCode 1 2 3 4 0,
    crossPairOfCode 0 1 2 5 t.c0,
    crossPairOfCode 0 1 3 5 t.c1,
    crossPairOfCode 0 1 4 5 t.c2,
    crossPairOfCode 0 2 3 5 t.c3,
    crossPairOfCode 0 2 4 5 t.c4,
    crossPairOfCode 0 3 4 5 t.c5,
    crossPairOfCode 1 2 3 5 t.c6,
    crossPairOfCode 1 2 4 5 t.c7,
    crossPairOfCode 1 3 4 5 t.c8,
    crossPairOfCode 2 3 4 5 t.c9 ]

private def tableToFinset (t : Table10) : Finset (Sym2 (Sym2 (Fin 6))) :=
  (tablePairsList t).toFinset

private def twistedPairsOf5 : List (Fin 6) → List (Sym2 (Sym2 (Fin 6)))
  | [v0, v1, v2, v3, v4] =>
    [ s(s(v0, v3), s(v1, v2)),
      s(s(v0, v4), s(v1, v2)),
      s(s(v0, v4), s(v1, v3)),
      s(s(v0, v4), s(v2, v3)),
      s(s(v1, v4), s(v2, v3)) ]
  | _ => []

private def findCodeIn (ps : List (Sym2 (Sym2 (Fin 6)))) (a b c d : Fin 6) : Option (Fin 3) :=
  if crossPairOfCode a b c d 0 ∈ ps then some 0
  else if crossPairOfCode a b c d 1 ∈ ps then some 1
  else if crossPairOfCode a b c d 2 ∈ ps then some 2
  else none

private def omitBaseQuad : Fin 5 → Fin 6 × Fin 6 × Fin 6 × Fin 6
  | ⟨0, _⟩ => (1, 2, 3, 4)
  | ⟨1, _⟩ => (0, 2, 3, 4)
  | ⟨2, _⟩ => (0, 1, 3, 4)
  | ⟨3, _⟩ => (0, 1, 2, 4)
  | ⟨4, _⟩ => (0, 1, 2, 3)

private def omitQuads5 : Fin 5 → List (Fin 6 × Fin 6 × Fin 6 × Fin 6)
  | ⟨0, _⟩ => [(1, 2, 3, 5), (1, 2, 4, 5), (1, 3, 4, 5), (2, 3, 4, 5)]
  | ⟨1, _⟩ => [(0, 2, 3, 5), (0, 2, 4, 5), (0, 3, 4, 5), (2, 3, 4, 5)]
  | ⟨2, _⟩ => [(0, 1, 3, 5), (0, 1, 4, 5), (0, 3, 4, 5), (1, 3, 4, 5)]
  | ⟨3, _⟩ => [(0, 1, 2, 5), (0, 1, 4, 5), (0, 2, 4, 5), (1, 2, 4, 5)]
  | ⟨4, _⟩ => [(0, 1, 2, 5), (0, 1, 3, 5), (0, 2, 3, 5), (1, 2, 3, 5)]

private def extractOmitCodes (o : Fin 5) (p : List (Fin 6)) :
    Option (Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
  let ps := twistedPairsOf5 p
  let (ba, bb, bc, bd) := omitBaseQuad o
  if crossPairOfCode ba bb bc bd 0 ∈ ps then
    match omitQuads5 o with
    | [q0, q1, q2, q3] =>
      match findCodeIn ps q0.1 q0.2.1 q0.2.2.1 q0.2.2.2,
            findCodeIn ps q1.1 q1.2.1 q1.2.2.1 q1.2.2.2,
            findCodeIn ps q2.1 q2.2.1 q2.2.2.1 q2.2.2.2,
            findCodeIn ps q3.1 q3.2.1 q3.2.2.1 q3.2.2.2 with
      | some k0, some k1, some k2, some k3 => some (k0, k1, k2, k3)
      | _, _, _, _ => none
    | _ => none
  else none

private def optsWithPerm0 : List ((Fin 3 × Fin 3 × Fin 3 × Fin 3) × List (Fin 6)) :=
  [
  ((0, 0, 0, 0), [1, 2, 3, 4, 5]),
  ((0, 2, 2, 2), [1, 2, 3, 5, 4]),
  ((2, 2, 2, 2), [1, 2, 5, 3, 4]),
  ((0, 0, 0, 2), [1, 3, 2, 4, 5]),
  ((0, 2, 2, 0), [1, 3, 2, 5, 4]),
  ((1, 2, 2, 0), [1, 3, 5, 2, 4]),
  ((2, 2, 2, 1), [1, 5, 2, 3, 4]),
  ((1, 2, 2, 1), [1, 5, 3, 2, 4]),
  ((2, 2, 0, 0), [2, 1, 4, 3, 5]),
  ((0, 2, 1, 1), [2, 1, 4, 5, 3]),
  ((0, 0, 1, 1), [2, 1, 5, 4, 3]),
  ((2, 2, 1, 0), [2, 4, 1, 3, 5]),
  ((0, 2, 0, 1), [2, 4, 1, 5, 3]),
  ((0, 1, 0, 1), [2, 4, 5, 1, 3]),
  ((0, 0, 2, 1), [2, 5, 1, 4, 3]),
  ((0, 1, 2, 1), [2, 5, 4, 1, 3]),
  ((1, 0, 2, 2), [3, 1, 4, 2, 5]),
  ((1, 1, 2, 2), [3, 4, 1, 2, 5]),
  ((2, 1, 1, 1), [4, 2, 3, 1, 5]),
  ((1, 1, 1, 1), [4, 3, 2, 1, 5])
  ]

private def optsWithPerm1 : List ((Fin 3 × Fin 3 × Fin 3 × Fin 3) × List (Fin 6)) :=
  [
  ((0, 0, 0, 0), [0, 2, 3, 4, 5]),
  ((0, 2, 2, 2), [0, 2, 3, 5, 4]),
  ((2, 2, 2, 2), [0, 2, 5, 3, 4]),
  ((0, 0, 0, 2), [0, 3, 2, 4, 5]),
  ((0, 2, 2, 0), [0, 3, 2, 5, 4]),
  ((1, 2, 2, 0), [0, 3, 5, 2, 4]),
  ((2, 2, 2, 1), [0, 5, 2, 3, 4]),
  ((1, 2, 2, 1), [0, 5, 3, 2, 4]),
  ((2, 2, 0, 0), [2, 0, 4, 3, 5]),
  ((0, 2, 1, 1), [2, 0, 4, 5, 3]),
  ((0, 0, 1, 1), [2, 0, 5, 4, 3]),
  ((2, 2, 1, 0), [2, 4, 0, 3, 5]),
  ((0, 2, 0, 1), [2, 4, 0, 5, 3]),
  ((0, 1, 0, 1), [2, 4, 5, 0, 3]),
  ((0, 0, 2, 1), [2, 5, 0, 4, 3]),
  ((0, 1, 2, 1), [2, 5, 4, 0, 3]),
  ((1, 0, 2, 2), [3, 0, 4, 2, 5]),
  ((1, 1, 2, 2), [3, 4, 0, 2, 5]),
  ((2, 1, 1, 1), [4, 2, 3, 0, 5]),
  ((1, 1, 1, 1), [4, 3, 2, 0, 5])
  ]

private def optsWithPerm2 : List ((Fin 3 × Fin 3 × Fin 3 × Fin 3) × List (Fin 6)) :=
  [
  ((0, 0, 0, 0), [0, 1, 3, 4, 5]),
  ((0, 2, 2, 2), [0, 1, 3, 5, 4]),
  ((2, 2, 2, 2), [0, 1, 5, 3, 4]),
  ((0, 0, 0, 2), [0, 3, 1, 4, 5]),
  ((0, 2, 2, 0), [0, 3, 1, 5, 4]),
  ((1, 2, 2, 0), [0, 3, 5, 1, 4]),
  ((2, 2, 2, 1), [0, 5, 1, 3, 4]),
  ((1, 2, 2, 1), [0, 5, 3, 1, 4]),
  ((2, 2, 0, 0), [1, 0, 4, 3, 5]),
  ((0, 2, 1, 1), [1, 0, 4, 5, 3]),
  ((0, 0, 1, 1), [1, 0, 5, 4, 3]),
  ((2, 2, 1, 0), [1, 4, 0, 3, 5]),
  ((0, 2, 0, 1), [1, 4, 0, 5, 3]),
  ((0, 1, 0, 1), [1, 4, 5, 0, 3]),
  ((0, 0, 2, 1), [1, 5, 0, 4, 3]),
  ((0, 1, 2, 1), [1, 5, 4, 0, 3]),
  ((1, 0, 2, 2), [3, 0, 4, 1, 5]),
  ((1, 1, 2, 2), [3, 4, 0, 1, 5]),
  ((2, 1, 1, 1), [4, 1, 3, 0, 5]),
  ((1, 1, 1, 1), [4, 3, 1, 0, 5])
  ]

private def optsWithPerm3 : List ((Fin 3 × Fin 3 × Fin 3 × Fin 3) × List (Fin 6)) :=
  [
  ((0, 0, 0, 0), [0, 1, 2, 4, 5]),
  ((0, 2, 2, 2), [0, 1, 2, 5, 4]),
  ((2, 2, 2, 2), [0, 1, 5, 2, 4]),
  ((0, 0, 0, 2), [0, 2, 1, 4, 5]),
  ((0, 2, 2, 0), [0, 2, 1, 5, 4]),
  ((1, 2, 2, 0), [0, 2, 5, 1, 4]),
  ((2, 2, 2, 1), [0, 5, 1, 2, 4]),
  ((1, 2, 2, 1), [0, 5, 2, 1, 4]),
  ((2, 2, 0, 0), [1, 0, 4, 2, 5]),
  ((0, 2, 1, 1), [1, 0, 4, 5, 2]),
  ((0, 0, 1, 1), [1, 0, 5, 4, 2]),
  ((2, 2, 1, 0), [1, 4, 0, 2, 5]),
  ((0, 2, 0, 1), [1, 4, 0, 5, 2]),
  ((0, 1, 0, 1), [1, 4, 5, 0, 2]),
  ((0, 0, 2, 1), [1, 5, 0, 4, 2]),
  ((0, 1, 2, 1), [1, 5, 4, 0, 2]),
  ((1, 0, 2, 2), [2, 0, 4, 1, 5]),
  ((1, 1, 2, 2), [2, 4, 0, 1, 5]),
  ((2, 1, 1, 1), [4, 1, 2, 0, 5]),
  ((1, 1, 1, 1), [4, 2, 1, 0, 5])
  ]

private def optsWithPerm4 : List ((Fin 3 × Fin 3 × Fin 3 × Fin 3) × List (Fin 6)) :=
  [
  ((0, 0, 0, 0), [0, 1, 2, 3, 5]),
  ((0, 2, 2, 2), [0, 1, 2, 5, 3]),
  ((2, 2, 2, 2), [0, 1, 5, 2, 3]),
  ((0, 0, 0, 2), [0, 2, 1, 3, 5]),
  ((0, 2, 2, 0), [0, 2, 1, 5, 3]),
  ((1, 2, 2, 0), [0, 2, 5, 1, 3]),
  ((2, 2, 2, 1), [0, 5, 1, 2, 3]),
  ((1, 2, 2, 1), [0, 5, 2, 1, 3]),
  ((2, 2, 0, 0), [1, 0, 3, 2, 5]),
  ((0, 2, 1, 1), [1, 0, 3, 5, 2]),
  ((0, 0, 1, 1), [1, 0, 5, 3, 2]),
  ((2, 2, 1, 0), [1, 3, 0, 2, 5]),
  ((0, 2, 0, 1), [1, 3, 0, 5, 2]),
  ((0, 1, 0, 1), [1, 3, 5, 0, 2]),
  ((0, 0, 2, 1), [1, 5, 0, 3, 2]),
  ((0, 1, 2, 1), [1, 5, 3, 0, 2]),
  ((1, 0, 2, 2), [2, 0, 3, 1, 5]),
  ((1, 1, 2, 2), [2, 3, 0, 1, 5]),
  ((2, 1, 1, 1), [3, 1, 2, 0, 5]),
  ((1, 1, 1, 1), [3, 2, 1, 0, 5])
  ]

private def opts0 : List (Fin 3 × Fin 3 × Fin 3 × Fin 3) := optsWithPerm0.map Prod.fst
private def opts1 : List (Fin 3 × Fin 3 × Fin 3 × Fin 3) := optsWithPerm1.map Prod.fst
private def opts2 : List (Fin 3 × Fin 3 × Fin 3 × Fin 3) := optsWithPerm2.map Prod.fst
private def opts3 : List (Fin 3 × Fin 3 × Fin 3 × Fin 3) := optsWithPerm3.map Prod.fst
private def opts4 : List (Fin 3 × Fin 3 × Fin 3 × Fin 3) := optsWithPerm4.map Prod.fst

private def enumTables : List Table10 :=
  opts4.flatMap fun (c0, c1, c3, c6) =>
    opts3.flatMap fun (c0', c2, c4, c7) =>
      if c0' == c0 then
        opts2.flatMap fun (c1', c2', c5, c8) =>
          if c1' == c1 && c2' == c2 then
            opts1.flatMap fun (c3', c4', c5', c9) =>
              if c3' == c3 && c4' == c4 && c5' == c5 && (c6, c7, c8, c9) ∈ opts0 then
                [⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩]
              else []
          else []
      else []

private def witnessData : List (Table10 × List (Fin 6) × List (Fin 6 × Fin 6)) :=
  [
    (⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, [0, 1, 3, 5, 4, 2], [(0, 3), (1, 4), (2, 5)]),
    (⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 2⟩, [0, 1, 3, 4, 5, 2], [(0, 3), (1, 4), (2, 4)]),
    (⟨0, 0, 0, 0, 0, 1, 0, 0, 1, 1⟩, [0, 1, 4, 2, 5, 3], [(0, 2), (0, 4), (3, 4)]),
    (⟨0, 0, 0, 0, 0, 2, 0, 0, 1, 1⟩, [0, 1, 4, 2, 5, 3], [(0, 2), (1, 3), (3, 4)]),
    (⟨0, 0, 2, 0, 2, 2, 0, 2, 2, 2⟩, [0, 1, 3, 4, 5, 2], [(0, 3), (1, 5), (2, 4)]),
    (⟨0, 0, 2, 0, 2, 2, 0, 2, 2, 0⟩, [0, 1, 3, 5, 4, 2], [(0, 3), (1, 5), (2, 5)]),
    (⟨0, 0, 2, 0, 2, 1, 0, 2, 1, 1⟩, [0, 1, 5, 2, 4, 3], [(0, 2), (0, 5), (3, 5)]),
    (⟨0, 0, 2, 0, 2, 0, 0, 2, 1, 1⟩, [0, 1, 5, 2, 4, 3], [(0, 2), (1, 3), (3, 5)]),
    (⟨0, 0, 0, 0, 0, 0, 0, 2, 2, 0⟩, [0, 1, 3, 5, 4, 2], [(0, 3), (1, 5), (2, 5)]),
    (⟨0, 0, 0, 0, 0, 0, 0, 2, 2, 2⟩, [0, 1, 3, 4, 5, 2], [(0, 3), (1, 5), (2, 4)]),
    (⟨0, 0, 0, 0, 0, 1, 0, 2, 1, 1⟩, [0, 1, 5, 2, 4, 3], [(0, 2), (0, 4), (3, 5)]),
    (⟨0, 0, 0, 0, 0, 2, 0, 2, 1, 1⟩, [0, 1, 5, 2, 4, 3], [(0, 2), (0, 4), (4, 5)]),
    (⟨0, 0, 2, 0, 2, 2, 0, 0, 0, 2⟩, [0, 1, 3, 4, 5, 2], [(0, 3), (1, 4), (2, 4)]),
    (⟨0, 0, 2, 0, 2, 2, 0, 0, 0, 0⟩, [0, 1, 3, 5, 4, 2], [(0, 3), (1, 4), (2, 5)]),
    (⟨0, 0, 2, 0, 2, 1, 0, 0, 1, 1⟩, [0, 1, 4, 2, 5, 3], [(0, 2), (0, 5), (3, 4)]),
    (⟨0, 0, 2, 0, 2, 0, 0, 0, 1, 1⟩, [0, 1, 4, 2, 5, 3], [(0, 2), (0, 5), (4, 5)]),
    (⟨0, 0, 2, 0, 1, 2, 0, 1, 2, 1⟩, [0, 1, 5, 2, 4, 3], [(0, 2), (0, 5), (1, 4)]),
    (⟨0, 0, 2, 0, 1, 2, 0, 1, 0, 1⟩, [0, 1, 4, 2, 5, 3], [(0, 2), (0, 5), (1, 5)]),
    (⟨0, 0, 0, 0, 1, 0, 0, 1, 0, 1⟩, [0, 1, 4, 2, 5, 3], [(0, 2), (0, 4), (1, 5)]),
    (⟨0, 0, 0, 0, 1, 0, 0, 1, 2, 1⟩, [0, 1, 5, 2, 4, 3], [(0, 2), (0, 4), (1, 4)]),
    (⟨0, 0, 2, 0, 0, 2, 0, 1, 2, 1⟩, [0, 1, 3, 4, 5, 2], [(0, 3), (1, 4), (1, 5)]),
    (⟨0, 0, 2, 0, 0, 2, 0, 1, 0, 1⟩, [0, 1, 3, 4, 5, 2], [(0, 3), (1, 4), (2, 4)]),
    (⟨0, 0, 0, 0, 2, 0, 0, 1, 0, 1⟩, [0, 1, 3, 4, 5, 2], [(0, 3), (1, 4), (2, 4)]),
    (⟨0, 0, 0, 0, 2, 0, 0, 1, 2, 1⟩, [0, 1, 3, 4, 5, 2], [(0, 3), (1, 4), (1, 5)]),
    (⟨0, 2, 2, 2, 2, 2, 2, 2, 2, 2⟩, [0, 1, 3, 2, 4, 5], [(0, 2), (0, 3), (3, 4)]),
    (⟨0, 2, 2, 2, 2, 2, 2, 2, 2, 1⟩, [0, 1, 3, 5, 4, 2], [(0, 3), (0, 5), (3, 4)]),
    (⟨0, 2, 2, 2, 2, 0, 2, 2, 0, 0⟩, [0, 1, 3, 2, 4, 5], [(0, 2), (0, 3), (3, 5)]),
    (⟨0, 2, 2, 2, 2, 1, 2, 2, 0, 0⟩, [0, 1, 3, 2, 4, 5], [(0, 2), (1, 5), (3, 5)]),
    (⟨2, 2, 2, 2, 2, 2, 2, 2, 2, 2⟩, [0, 1, 2, 3, 4, 5], [(0, 2), (1, 3), (2, 4)]),
    (⟨2, 2, 2, 2, 2, 2, 2, 2, 2, 1⟩, [0, 1, 2, 4, 3, 5], [(0, 2), (1, 3), (2, 3)]),
    (⟨2, 2, 2, 2, 2, 0, 2, 2, 0, 0⟩, [0, 1, 3, 2, 4, 5], [(0, 2), (0, 3), (3, 5)]),
    (⟨2, 2, 2, 2, 2, 1, 2, 2, 0, 0⟩, [0, 1, 2, 3, 4, 5], [(0, 2), (1, 3), (2, 4)]),
    (⟨2, 2, 2, 2, 2, 2, 2, 1, 1, 1⟩, [0, 1, 2, 4, 3, 5], [(0, 2), (1, 3), (1, 4)]),
    (⟨2, 2, 1, 2, 1, 1, 2, 1, 1, 1⟩, [0, 1, 2, 4, 3, 5], [(0, 2), (1, 3), (1, 4)]),
    (⟨0, 0, 2, 0, 2, 2, 2, 2, 2, 2⟩, [0, 1, 5, 2, 4, 3], [(0, 2), (0, 5), (4, 5)]),
    (⟨0, 0, 2, 0, 2, 2, 2, 2, 0, 0⟩, [0, 1, 3, 5, 4, 2], [(0, 3), (1, 4), (1, 5)]),
    (⟨0, 0, 0, 0, 0, 0, 2, 2, 0, 0⟩, [0, 1, 3, 5, 4, 2], [(0, 3), (1, 4), (1, 5)]),
    (⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2⟩, [0, 1, 5, 2, 4, 3], [(0, 2), (0, 4), (4, 5)]),
    (⟨0, 0, 2, 0, 1, 0, 2, 1, 1, 1⟩, [0, 1, 4, 2, 5, 3], [(0, 2), (0, 4), (0, 5)]),
    (⟨0, 0, 0, 0, 1, 2, 2, 1, 1, 1⟩, [0, 1, 4, 2, 5, 3], [(0, 2), (1, 5), (3, 4)]),
    (⟨0, 0, 2, 0, 0, 1, 2, 1, 1, 1⟩, [0, 1, 4, 2, 5, 3], [(0, 2), (0, 4), (3, 4)]),
    (⟨0, 0, 1, 0, 0, 2, 2, 1, 1, 1⟩, [0, 1, 4, 2, 5, 3], [(0, 2), (1, 5), (3, 4)]),
    (⟨0, 0, 0, 0, 2, 1, 2, 1, 1, 1⟩, [0, 1, 4, 2, 5, 3], [(0, 2), (1, 5), (3, 4)]),
    (⟨0, 0, 1, 0, 2, 0, 2, 1, 1, 1⟩, [0, 1, 4, 2, 5, 3], [(0, 2), (0, 5), (1, 5)]),
    (⟨0, 2, 2, 2, 2, 2, 0, 2, 2, 2⟩, [0, 1, 3, 2, 4, 5], [(0, 2), (0, 3), (3, 4)]),
    (⟨0, 2, 2, 2, 2, 2, 0, 2, 1, 1⟩, [0, 1, 3, 4, 2, 5], [(0, 2), (1, 5), (3, 5)]),
    (⟨0, 2, 2, 2, 2, 2, 0, 0, 2, 1⟩, [0, 1, 3, 4, 2, 5], [(0, 2), (1, 4), (4, 5)]),
    (⟨0, 2, 2, 2, 2, 2, 0, 0, 1, 1⟩, [0, 1, 3, 4, 2, 5], [(0, 2), (1, 4), (3, 5)]),
    (⟨0, 2, 2, 2, 2, 0, 0, 0, 0, 0⟩, [0, 1, 3, 2, 4, 5], [(0, 2), (0, 3), (3, 5)]),
    (⟨0, 2, 2, 2, 2, 1, 0, 0, 0, 0⟩, [0, 1, 3, 2, 4, 5], [(0, 2), (2, 5), (3, 5)]),
    (⟨0, 2, 2, 2, 1, 1, 0, 1, 0, 1⟩, [0, 1, 3, 4, 2, 5], [(0, 2), (1, 4), (3, 5)]),
    (⟨1, 2, 2, 2, 2, 2, 0, 0, 2, 1⟩, [0, 1, 2, 4, 3, 5], [(0, 2), (1, 3), (2, 3)]),
    (⟨1, 2, 2, 2, 2, 2, 0, 0, 1, 1⟩, [0, 1, 2, 4, 3, 5], [(0, 2), (1, 3), (1, 4)]),
    (⟨1, 2, 2, 2, 2, 0, 0, 0, 0, 0⟩, [0, 1, 3, 2, 4, 5], [(0, 2), (0, 3), (3, 5)]),
    (⟨1, 2, 2, 2, 2, 1, 0, 0, 0, 0⟩, [0, 1, 2, 3, 4, 5], [(0, 2), (1, 3), (2, 4)]),
    (⟨1, 2, 2, 2, 2, 2, 0, 1, 2, 1⟩, [0, 1, 2, 4, 3, 5], [(0, 2), (1, 3), (1, 5)]),
    (⟨2, 2, 2, 2, 2, 2, 1, 2, 2, 1⟩, [0, 1, 3, 4, 2, 5], [(0, 2), (1, 2), (2, 3)]),
    (⟨2, 2, 2, 2, 2, 2, 1, 1, 2, 2⟩, [0, 1, 3, 2, 4, 5], [(0, 2), (0, 3), (3, 4)]),
    (⟨2, 2, 2, 2, 2, 2, 1, 1, 1, 1⟩, [0, 1, 3, 4, 2, 5], [(0, 2), (1, 2), (1, 4)]),
    (⟨2, 2, 1, 2, 1, 1, 1, 1, 1, 1⟩, [0, 1, 3, 4, 2, 5], [(0, 2), (1, 2), (1, 4)]),
    (⟨1, 2, 2, 2, 2, 2, 1, 0, 2, 2⟩, [0, 1, 2, 3, 4, 5], [(0, 2), (1, 3), (1, 5)]),
    (⟨1, 2, 2, 2, 2, 2, 1, 1, 2, 2⟩, [0, 1, 3, 2, 4, 5], [(0, 2), (0, 3), (3, 4)]),
    (⟨1, 2, 2, 2, 2, 2, 1, 1, 1, 1⟩, [0, 1, 5, 3, 4, 2], [(0, 5), (1, 3), (1, 4)]),
    (⟨1, 2, 1, 2, 1, 1, 1, 1, 1, 1⟩, [0, 1, 5, 3, 4, 2], [(0, 4), (0, 5), (1, 4)]),
    (⟨2, 2, 2, 0, 2, 2, 0, 2, 2, 2⟩, [0, 1, 3, 4, 2, 5], [(0, 2), (0, 3), (4, 5)]),
    (⟨2, 2, 2, 0, 2, 2, 0, 2, 2, 0⟩, [0, 1, 2, 4, 3, 5], [(0, 2), (1, 3), (4, 5)]),
    (⟨2, 2, 2, 0, 2, 0, 0, 2, 0, 1⟩, [0, 1, 3, 4, 5, 2], [(0, 3), (2, 4), (3, 5)]),
    (⟨2, 2, 2, 0, 2, 1, 0, 2, 0, 1⟩, [0, 1, 2, 4, 3, 5], [(0, 2), (1, 3), (1, 4)]),
    (⟨2, 2, 2, 0, 2, 0, 0, 1, 0, 1⟩, [0, 1, 3, 4, 5, 2], [(0, 3), (1, 4), (2, 4)]),
    (⟨2, 2, 2, 0, 2, 1, 0, 1, 0, 1⟩, [0, 1, 2, 4, 3, 5], [(0, 2), (1, 3), (1, 4)]),
    (⟨2, 2, 2, 0, 0, 2, 0, 0, 2, 1⟩, [0, 1, 3, 4, 5, 2], [(0, 3), (0, 5), (1, 4)]),
    (⟨2, 2, 2, 0, 0, 2, 0, 0, 1, 1⟩, [0, 1, 4, 2, 5, 3], [(0, 2), (1, 3), (3, 4)]),
    (⟨2, 2, 2, 0, 0, 0, 0, 0, 0, 0⟩, [0, 1, 3, 5, 4, 2], [(0, 3), (1, 4), (2, 5)]),
    (⟨2, 2, 2, 0, 0, 0, 0, 0, 0, 2⟩, [0, 1, 3, 4, 5, 2], [(0, 3), (1, 4), (2, 4)]),
    (⟨2, 2, 2, 0, 1, 2, 0, 0, 2, 1⟩, [0, 1, 2, 4, 3, 5], [(0, 2), (1, 3), (2, 5)]),
    (⟨2, 2, 2, 0, 1, 2, 0, 0, 1, 1⟩, [0, 1, 2, 4, 3, 5], [(0, 2), (1, 3), (1, 4)]),
    (⟨0, 2, 2, 1, 2, 2, 1, 2, 2, 0⟩, [0, 1, 3, 2, 4, 5], [(0, 2), (0, 3), (2, 5)]),
    (⟨0, 2, 2, 1, 2, 2, 1, 2, 2, 1⟩, [0, 1, 3, 4, 2, 5], [(0, 2), (0, 3), (2, 3)]),
    (⟨0, 2, 2, 1, 1, 2, 1, 1, 2, 2⟩, [0, 1, 3, 2, 4, 5], [(0, 3), (2, 5), (3, 4)]),
    (⟨0, 2, 2, 1, 0, 2, 1, 1, 2, 2⟩, [0, 1, 3, 4, 5, 2], [(0, 3), (0, 5), (1, 4)]),
    (⟨0, 0, 2, 1, 2, 2, 1, 2, 2, 0⟩, [0, 1, 5, 4, 2, 3], [(0, 2), (0, 5), (2, 5)]),
    (⟨0, 0, 2, 1, 2, 2, 1, 2, 2, 1⟩, [0, 1, 3, 4, 5, 2], [(0, 3), (1, 5), (2, 4)]),
    (⟨0, 0, 2, 1, 1, 2, 1, 1, 2, 2⟩, [0, 1, 5, 2, 4, 3], [(0, 2), (0, 5), (1, 4)]),
    (⟨0, 0, 2, 1, 1, 1, 1, 1, 1, 1⟩, [0, 1, 4, 2, 5, 3], [(0, 4), (0, 5), (3, 4)]),
    (⟨0, 0, 0, 1, 1, 1, 1, 1, 1, 1⟩, [0, 1, 4, 2, 5, 3], [(0, 4), (1, 5), (3, 4)]),
    (⟨0, 0, 2, 1, 0, 2, 1, 1, 2, 2⟩, [0, 1, 3, 4, 5, 2], [(0, 3), (1, 4), (1, 5)]),
    (⟨0, 0, 0, 1, 2, 2, 1, 1, 1, 1⟩, [0, 1, 4, 2, 5, 3], [(1, 3), (1, 5), (3, 4)]),
    (⟨0, 0, 1, 1, 2, 2, 1, 1, 1, 1⟩, [0, 1, 4, 2, 5, 3], [(0, 5), (1, 5), (3, 4)]),
    (⟨2, 2, 2, 1, 2, 2, 0, 2, 2, 0⟩, [0, 1, 2, 3, 4, 5], [(0, 2), (1, 3), (2, 4)]),
    (⟨2, 2, 2, 1, 2, 2, 0, 2, 1, 1⟩, [0, 1, 2, 4, 3, 5], [(1, 3), (1, 4), (1, 5)]),
    (⟨2, 2, 2, 1, 2, 2, 0, 1, 2, 1⟩, [0, 1, 2, 4, 3, 5], [(1, 3), (1, 5), (2, 5)]),
    (⟨0, 2, 2, 0, 2, 2, 1, 2, 2, 0⟩, [0, 1, 3, 5, 4, 2], [(0, 3), (0, 5), (2, 5)]),
    (⟨0, 2, 2, 0, 2, 2, 1, 0, 2, 2⟩, [0, 1, 3, 4, 2, 5], [(0, 2), (0, 3), (1, 4)]),
    (⟨0, 2, 2, 0, 1, 2, 1, 1, 1, 1⟩, [0, 1, 3, 4, 2, 5], [(0, 2), (0, 3), (1, 4)]),
    (⟨0, 2, 2, 0, 0, 2, 1, 1, 1, 1⟩, [0, 1, 4, 2, 5, 3], [(0, 2), (1, 3), (3, 4)]),
    (⟨0, 2, 1, 0, 0, 1, 1, 1, 1, 1⟩, [0, 1, 4, 2, 5, 3], [(0, 2), (0, 4), (3, 4)]),
    (⟨0, 2, 1, 0, 2, 1, 1, 1, 1, 1⟩, [0, 1, 3, 4, 2, 5], [(0, 2), (0, 3), (1, 4)]),
    (⟨0, 1, 0, 0, 0, 2, 1, 2, 2, 1⟩, [0, 1, 3, 4, 5, 2], [(0, 3), (0, 5), (1, 5)]),
    (⟨0, 1, 2, 0, 1, 2, 1, 1, 1, 1⟩, [0, 1, 3, 4, 2, 5], [(0, 2), (0, 3), (1, 4)]),
    (⟨0, 1, 2, 0, 0, 2, 1, 1, 1, 1⟩, [0, 1, 5, 2, 4, 3], [(0, 2), (1, 3), (1, 4)]),
    (⟨0, 1, 1, 0, 0, 1, 1, 1, 1, 1⟩, [0, 1, 5, 2, 4, 3], [(0, 2), (0, 4), (1, 4)]),
    (⟨0, 1, 0, 0, 2, 2, 1, 1, 2, 2⟩, [0, 1, 3, 4, 2, 5], [(0, 2), (0, 3), (1, 5)]),
    (⟨0, 1, 1, 0, 2, 2, 1, 1, 2, 2⟩, [0, 1, 3, 4, 2, 5], [(0, 2), (0, 3), (1, 4)]),
    (⟨0, 1, 1, 0, 2, 1, 1, 1, 1, 1⟩, [0, 1, 3, 4, 2, 5], [(0, 2), (0, 3), (1, 4)]),
    (⟨0, 0, 2, 2, 2, 2, 1, 2, 2, 1⟩, [0, 1, 3, 4, 5, 2], [(1, 2), (1, 5), (2, 4)]),
    (⟨0, 0, 2, 2, 2, 2, 1, 0, 2, 2⟩, [0, 1, 3, 4, 5, 2], [(1, 2), (1, 4), (1, 5)]),
    (⟨0, 0, 2, 2, 1, 1, 1, 1, 1, 1⟩, [0, 1, 4, 3, 5, 2], [(0, 4), (0, 5), (2, 4)]),
    (⟨0, 0, 0, 2, 1, 1, 1, 1, 1, 1⟩, [0, 1, 4, 3, 5, 2], [(0, 4), (1, 5), (2, 4)]),
    (⟨0, 0, 0, 2, 2, 2, 1, 1, 1, 1⟩, [0, 1, 4, 3, 5, 2], [(1, 3), (1, 5), (2, 4)]),
    (⟨0, 0, 1, 2, 2, 2, 1, 1, 1, 1⟩, [0, 1, 4, 3, 5, 2], [(0, 5), (1, 5), (2, 4)]),
    (⟨0, 1, 0, 2, 2, 2, 1, 1, 2, 2⟩, [0, 1, 3, 2, 4, 5], [(0, 2), (0, 3), (1, 5)]),
    (⟨0, 1, 1, 2, 2, 2, 1, 1, 2, 2⟩, [0, 1, 3, 4, 2, 5], [(0, 2), (1, 4), (1, 5)]),
    (⟨1, 0, 0, 2, 2, 0, 2, 2, 0, 0⟩, [0, 1, 3, 5, 4, 2], [(0, 3), (1, 4), (1, 5)]),
    (⟨1, 0, 0, 2, 2, 1, 2, 2, 1, 0⟩, [0, 1, 2, 3, 4, 5], [(0, 2), (1, 5), (2, 4)]),
    (⟨1, 0, 1, 2, 2, 0, 2, 2, 1, 0⟩, [0, 1, 5, 3, 4, 2], [(0, 3), (0, 4), (1, 4)]),
    (⟨1, 1, 2, 2, 2, 2, 2, 1, 1, 1⟩, [0, 2, 1, 4, 3, 5], [(1, 3), (1, 5), (2, 4)]),
    (⟨1, 1, 0, 2, 2, 2, 2, 2, 2, 2⟩, [0, 1, 2, 3, 4, 5], [(0, 2), (1, 3), (1, 5)]),
    (⟨1, 1, 0, 2, 2, 2, 2, 2, 2, 1⟩, [0, 2, 1, 3, 4, 5], [(0, 1), (1, 5), (2, 4)]),
    (⟨1, 1, 1, 2, 2, 2, 2, 2, 2, 2⟩, [0, 2, 1, 3, 4, 5], [(1, 4), (1, 5), (2, 4)]),
    (⟨1, 1, 1, 2, 2, 2, 2, 2, 2, 1⟩, [0, 2, 1, 3, 4, 5], [(1, 4), (1, 5), (2, 4)]),
    (⟨1, 1, 1, 2, 2, 1, 2, 2, 1, 0⟩, [0, 2, 1, 4, 3, 5], [(1, 3), (1, 5), (2, 4)]),
    (⟨1, 1, 1, 2, 1, 1, 2, 1, 1, 1⟩, [0, 2, 1, 4, 3, 5], [(1, 3), (1, 5), (2, 4)]),
    (⟨2, 1, 2, 1, 2, 2, 1, 1, 1, 1⟩, [0, 1, 3, 4, 2, 5], [(0, 2), (0, 3), (1, 4)]),
    (⟨2, 1, 1, 1, 1, 2, 1, 1, 2, 2⟩, [0, 1, 3, 4, 2, 5], [(0, 2), (0, 3), (1, 4)]),
    (⟨2, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩, [0, 1, 3, 4, 2, 5], [(0, 2), (0, 3), (1, 4)]),
    (⟨1, 1, 2, 1, 2, 2, 1, 1, 1, 1⟩, [0, 2, 4, 3, 1, 5], [(0, 1), (0, 3), (1, 4)]),
    (⟨1, 1, 0, 1, 2, 2, 1, 2, 2, 0⟩, [0, 1, 2, 3, 4, 5], [(0, 2), (1, 3), (1, 5)]),
    (⟨1, 1, 0, 1, 2, 2, 1, 2, 2, 1⟩, [0, 2, 1, 3, 4, 5], [(0, 1), (1, 5), (2, 4)]),
    (⟨1, 1, 1, 1, 2, 2, 1, 2, 2, 0⟩, [0, 2, 1, 3, 4, 5], [(1, 4), (1, 5), (2, 4)]),
    (⟨1, 1, 1, 1, 2, 2, 1, 2, 2, 1⟩, [0, 2, 1, 3, 4, 5], [(1, 4), (1, 5), (2, 4)]),
    (⟨1, 1, 1, 1, 1, 2, 1, 1, 2, 2⟩, [0, 2, 4, 3, 1, 5], [(0, 1), (0, 3), (1, 4)]),
    (⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩, [0, 2, 4, 3, 1, 5], [(0, 1), (0, 3), (1, 4)])
  ]
private def quadCode (t : Table10) : Fin 6 × Fin 6 × Fin 6 × Fin 6 → Fin 3
  | (0, 1, 2, 5) => t.c0
  | (0, 1, 3, 5) => t.c1
  | (0, 1, 4, 5) => t.c2
  | (0, 2, 3, 5) => t.c3
  | (0, 2, 4, 5) => t.c4
  | (0, 3, 4, 5) => t.c5
  | (1, 2, 3, 5) => t.c6
  | (1, 2, 4, 5) => t.c7
  | (1, 3, 4, 5) => t.c8
  | (2, 3, 4, 5) => t.c9
  | _ => 0

private lemma tablePairsList_eq_map (t : Table10) :
    tablePairsList t = all15Quads.map fun q =>
      crossPairOfCode q.1 q.2.1 q.2.2.1 q.2.2.2 (quadCode t q) := rfl

private def crossPairCodeDisjointB : Bool :=
  all15Quads.all fun q₁ =>
    all15Quads.all fun q₂ =>
      (List.finRange 3).all fun c₁ =>
        (List.finRange 3).all fun c₂ =>
          if crossPairOfCode q₁.1 q₁.2.1 q₁.2.2.1 q₁.2.2.2 c₁ ==
             crossPairOfCode q₂.1 q₂.2.1 q₂.2.2.1 q₂.2.2.2 c₂ then
            q₁ == q₂ && c₁ == c₂
          else true

private lemma crossPairCodeDisjointB_true : crossPairCodeDisjointB = true := by decide

private lemma crossPairOfCode_eq_iff {q₁ q₂ : Fin 6 × Fin 6 × Fin 6 × Fin 6}
    (hq₁ : q₁ ∈ all15Quads) (hq₂ : q₂ ∈ all15Quads) (c₁ c₂ : Fin 3)
    (heq : crossPairOfCode q₁.1 q₁.2.1 q₁.2.2.1 q₁.2.2.2 c₁ =
           crossPairOfCode q₂.1 q₂.2.1 q₂.2.2.1 q₂.2.2.2 c₂) :
    q₁ = q₂ ∧ c₁ = c₂ := by
  have h := crossPairCodeDisjointB_true
  simp only [crossPairCodeDisjointB, List.all_eq_true] at h
  have h' := h q₁ hq₁ q₂ hq₂ c₁ (List.mem_finRange c₁) c₂ (List.mem_finRange c₂)
  simp only [heq, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h'
  exact h'

private lemma crossPairOfCode_mem_tablePairs_iff (t : Table10)
    {q : Fin 6 × Fin 6 × Fin 6 × Fin 6} (hq : q ∈ all15Quads) (c : Fin 3) :
    crossPairOfCode q.1 q.2.1 q.2.2.1 q.2.2.2 c ∈ tablePairsList t ↔ c = quadCode t q := by
  rw [tablePairsList_eq_map, List.mem_map]
  constructor
  · rintro ⟨q', hq', heq⟩
    obtain ⟨rfl, hc⟩ := crossPairOfCode_eq_iff hq' hq (quadCode t q') c heq
    exact hc.symm
  · rintro rfl
    exact ⟨q, hq, rfl⟩

private lemma tableToFinset_injective : Function.Injective tableToFinset := by
  intro t₁ t₂ h
  have hq : ∀ q ∈ all15Quads, quadCode t₁ q = quadCode t₂ q := by
    intro q hq
    have hm : crossPairOfCode q.1 q.2.1 q.2.2.1 q.2.2.2 (quadCode t₁ q) ∈ tableToFinset t₂ := by
      rw [← h, tableToFinset, List.mem_toFinset]
      exact (crossPairOfCode_mem_tablePairs_iff t₁ hq (quadCode t₁ q)).mpr rfl
    rw [tableToFinset, List.mem_toFinset] at hm
    exact (crossPairOfCode_mem_tablePairs_iff t₂ hq _).mp hm
  have h0 := hq (0, 1, 2, 5) (by decide)
  have h1 := hq (0, 1, 3, 5) (by decide)
  have h2 := hq (0, 1, 4, 5) (by decide)
  have h3 := hq (0, 2, 3, 5) (by decide)
  have h4 := hq (0, 2, 4, 5) (by decide)
  have h5 := hq (0, 3, 4, 5) (by decide)
  have h6 := hq (1, 2, 3, 5) (by decide)
  have h7 := hq (1, 2, 4, 5) (by decide)
  have h8 := hq (1, 3, 4, 5) (by decide)
  have h9 := hq (2, 3, 4, 5) (by decide)
  cases t₁; cases t₂
  simp only [quadCode] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  subst h0; subst h1; subst h2; subst h3; subst h4
  subst h5; subst h6; subst h7; subst h8; subst h9
  rfl

private def distinct4MapsToQuadB : Bool :=
  (List.finRange 6).all fun x =>
    (List.finRange 6).all fun y =>
      (List.finRange 6).all fun z =>
        (List.finRange 6).all fun w =>
          if x != y && x != z && x != w && y != z && y != w && z != w then
            all15Quads.any fun q =>
              (List.finRange 3).any fun k0 =>
                (List.finRange 3).any fun k1 =>
                  (List.finRange 3).any fun k2 =>
                    k0 != k1 && k0 != k2 && k1 != k2 &&
                    (s(s(x, w), s(y, z)) == crossPairOfCode q.1 q.2.1 q.2.2.1 q.2.2.2 k0) &&
                    (s(s(x, y), s(z, w)) == crossPairOfCode q.1 q.2.1 q.2.2.1 q.2.2.2 k1) &&
                    (s(s(x, z), s(y, w)) == crossPairOfCode q.1 q.2.1 q.2.2.1 q.2.2.2 k2)
          else true

private lemma distinct4MapsToQuadB_true : distinct4MapsToQuadB = true := by decide

private lemma distinct4_to_quad {x y z w : Fin 6}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    ∃ q ∈ all15Quads, ∃ k0 k1 k2 : Fin 3,
      k0 ≠ k1 ∧ k0 ≠ k2 ∧ k1 ≠ k2 ∧
      s(s(x, w), s(y, z)) = crossPairOfCode q.1 q.2.1 q.2.2.1 q.2.2.2 k0 ∧
      s(s(x, y), s(z, w)) = crossPairOfCode q.1 q.2.1 q.2.2.1 q.2.2.2 k1 ∧
      s(s(x, z), s(y, w)) = crossPairOfCode q.1 q.2.1 q.2.2.1 q.2.2.2 k2 := by
  have h := distinct4MapsToQuadB_true
  simp only [distinct4MapsToQuadB, List.all_eq_true] at h
  have h' := h x (List.mem_finRange x) y (List.mem_finRange y)
    z (List.mem_finRange z) w (List.mem_finRange w)
  have hcond : (x != y && x != z && x != w && y != z && y != w && z != w) = true := by
    simp [hxy, hxz, hxw, hyz, hyw, hzw]
  simp only [hcond, ↓reduceIte] at h'
  simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h'
  rcases h' with ⟨q, hq, k0, _, k1, _, k2, _, ⟨⟨⟨⟨⟨h01, h02⟩, h12⟩, he0⟩, he1⟩, he2⟩⟩
  exact ⟨q, hq, k0, k1, k2, h01, h02, h12, he0, he1, he2⟩

private lemma quad_endpoints_valid :
    ∀ q ∈ all15Quads, ∀ c : Fin 3,
      ∀ e₁ e₂ : Sym2 (Fin 6), s(e₁, e₂) = crossPairOfCode q.1 q.2.1 q.2.2.1 q.2.2.2 c →
        (∀ v : Fin 6, ¬ (v ∈ e₁ ∧ v ∈ e₂)) ∧ ¬ e₁.IsDiag ∧ ¬ e₂.IsDiag := by
  have hb : (all15Quads.all fun q =>
      q.1 != q.2.1 && q.1 != q.2.2.1 && q.1 != q.2.2.2 &&
      q.2.1 != q.2.2.1 && q.2.1 != q.2.2.2 && q.2.2.1 != q.2.2.2) = true := by decide
  intro q hq c e₁ e₂ heq
  simp only [List.all_eq_true, Bool.and_eq_true, bne_iff_ne] at hb
  rcases hb q hq with ⟨⟨⟨⟨⟨h12, h13⟩, h14⟩, h23⟩, h24⟩, h34⟩
  rcases q with ⟨a, b, d1, d2⟩
  dsimp only at h12 h13 h14 h23 h24 h34 heq
  have checkPair : ∀ {u₁ u₂ v₁ v₂ : Fin 6}, u₁ ≠ u₂ → v₁ ≠ v₂ →
      u₁ ≠ v₁ → u₁ ≠ v₂ → u₂ ≠ v₁ → u₂ ≠ v₂ →
      s(e₁, e₂) = s(s(u₁, u₂), s(v₁, v₂)) →
      (∀ v : Fin 6, ¬ (v ∈ e₁ ∧ v ∈ e₂)) ∧ ¬ e₁.IsDiag ∧ ¬ e₂.IsDiag := by
    intro u₁ u₂ v₁ v₂ hu hv h1 h2 h3 h4 hEq
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨fun v ⟨hv1, hv2⟩ => ?_, fun hd => hu (Sym2.mk_isDiag_iff.mp hd),
        fun hd => hv (Sym2.mk_isDiag_iff.mp hd)⟩
      rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hv2 with h' | h'
      · exact h1 h'
      · exact h2 h'
      · exact h3 h'
      · exact h4 h'
    · refine ⟨fun v ⟨hv1, hv2⟩ => ?_, fun hd => hv (Sym2.mk_isDiag_iff.mp hd),
        fun hd => hu (Sym2.mk_isDiag_iff.mp hd)⟩
      rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hv2 with h' | h'
      · exact h1 h'.symm
      · exact h3 h'.symm
      · exact h2 h'.symm
      · exact h4 h'.symm
  fin_cases c
  · exact checkPair h14 h23 h12 h13 h24.symm h34.symm heq
  · exact checkPair h12 h34 h13 h14 h23 h24 heq
  · exact checkPair h13 h24 h12 h14 h23.symm h34 heq

private def tableToCrossSystem (t : Table10) : CrossSystem 6 where
  crosses e₁ e₂ := s(e₁, e₂) ∈ tableToFinset t
  symm h := by rwa [Sym2.eq_swap]
  disjoint h := by
    rw [tableToFinset, List.mem_toFinset, tablePairsList_eq_map, List.mem_map] at h
    rcases h with ⟨q, hq, heq⟩
    exact (quad_endpoints_valid q hq (quadCode t q) _ _ heq.symm).1
  nondeg h := by
    rw [tableToFinset, List.mem_toFinset, tablePairsList_eq_map, List.mem_map] at h
    rcases h with ⟨q, hq, heq⟩
    exact (quad_endpoints_valid q hq (quadCode t q) _ _ heq.symm).2

private def optsWithPerm : Fin 5 → List ((Fin 3 × Fin 3 × Fin 3 × Fin 3) × List (Fin 6))
  | ⟨0, _⟩ => optsWithPerm0
  | ⟨1, _⟩ => optsWithPerm1
  | ⟨2, _⟩ => optsWithPerm2
  | ⟨3, _⟩ => optsWithPerm3
  | ⟨4, _⟩ => optsWithPerm4

private def optsFor : Fin 5 → List (Fin 3 × Fin 3 × Fin 3 × Fin 3)
  | ⟨0, _⟩ => opts0
  | ⟨1, _⟩ => opts1
  | ⟨2, _⟩ => opts2
  | ⟨3, _⟩ => opts3
  | ⟨4, _⟩ => opts4

private def optPairsFor (o : Fin 5) (c4 : Fin 3 × Fin 3 × Fin 3 × Fin 3) :
    List (Sym2 (Sym2 (Fin 6))) :=
  let (ba, bb, bc, bd) := omitBaseQuad o
  match omitQuads5 o with
  | [q0, q1, q2, q3] =>
    [ crossPairOfCode ba bb bc bd 0,
      crossPairOfCode q0.1 q0.2.1 q0.2.2.1 q0.2.2.2 c4.1,
      crossPairOfCode q1.1 q1.2.1 q1.2.2.1 q1.2.2.2 c4.2.1,
      crossPairOfCode q2.1 q2.2.1 q2.2.2.1 q2.2.2.2 c4.2.2.1,
      crossPairOfCode q3.1 q3.2.1 q3.2.2.1 q3.2.2.2 c4.2.2.2 ]
  | _ => []

private def checkOptsSoundB : Bool :=
  (List.finRange 5).all fun o =>
    (optsWithPerm o).all fun (c4, p) =>
      p.length == 5 &&
      p.Nodup &&
      p.all (fun x => x != Fin.castSucc o) &&
      (twistedPairsOf5 p).all (fun pr => pr ∈ optPairsFor o c4)

private lemma checkOptsSoundB_true : checkOptsSoundB = true := by decide

private lemma mem_enumTables_iff (t : Table10) :
    t ∈ enumTables ↔
      (t.c0, t.c1, t.c3, t.c6) ∈ opts4 ∧
      (t.c0, t.c2, t.c4, t.c7) ∈ opts3 ∧
      (t.c1, t.c2, t.c5, t.c8) ∈ opts2 ∧
      (t.c3, t.c4, t.c5, t.c9) ∈ opts1 ∧
      (t.c6, t.c7, t.c8, t.c9) ∈ opts0 := by
  constructor
  · intro h
    simp only [enumTables, List.mem_flatMap] at h
    rcases h with ⟨⟨c0, c1, c3, c6⟩, h4, ⟨c0', c2, c4, c7⟩, h3, hrest⟩
    split_ifs at hrest with hc0
    · simp only [beq_iff_eq] at hc0; subst hc0
      simp only [List.mem_flatMap] at hrest
      rcases hrest with ⟨⟨c1', c2', c5, c8⟩, h2, hrest2⟩
      split_ifs at hrest2 with hc12
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc12
        rcases hc12 with ⟨rfl, rfl⟩
        simp only [List.mem_flatMap] at hrest2
        rcases hrest2 with ⟨⟨c3', c4', c5', c9⟩, h1, hrest3⟩
        split_ifs at hrest3 with hlast
        · simp only [List.mem_singleton] at hrest3
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlast
          rcases hlast with ⟨⟨⟨rfl, rfl⟩, rfl⟩, h0⟩
          subst hrest3
          exact ⟨h4, h3, h2, h1, h0⟩
        · simp at hrest3
      · simp at hrest2
    · simp at hrest
  · rintro ⟨h4, h3, h2, h1, h0⟩
    simp only [enumTables, List.mem_flatMap]
    refine ⟨(t.c0, t.c1, t.c3, t.c6), h4, (t.c0, t.c2, t.c4, t.c7), h3, ?_⟩
    simp only [beq_self_eq_true, ↓reduceIte, List.mem_flatMap]
    refine ⟨(t.c1, t.c2, t.c5, t.c8), h2, ?_⟩
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, List.mem_flatMap]
    refine ⟨(t.c3, t.c4, t.c5, t.c9), h1, ?_⟩
    simp only [beq_self_eq_true, Bool.and_self, Bool.true_and, decide_eq_true_eq, h0, ↓reduceIte,
      List.mem_singleton]

private lemma enumTables_sound (t : Table10) (ht : t ∈ enumTables) :
    IsNormalizedLocallyTwisted6 (tableToFinset t) := by
  have hmem := (mem_enumTables_iff t).mp ht
  refine ⟨tableToCrossSystem t, ?_, ?_, fun _ _ => Iff.rfl⟩
  · -- LocallyTwisted5 (tableToCrossSystem t)
    intro S hScard
    have hcomp : (Finset.univ \ S).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]
    obtain ⟨omitV, homitV⟩ := Finset.card_eq_one.mp hcomp
    have hS_eq : S = Finset.univ.erase omitV := by
      ext x
      have hx : x ∈ Finset.univ \ S ↔ x = omitV := by rw [homitV, Finset.mem_singleton]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun hxs hxo => hx.mpr hxo hxs, fun hne => by_contra fun hn => hne (hx.mp hn)⟩
    have build_from_list : ∀ (p : List (Fin 6)), p.length = 5 → p.Nodup →
        (∀ x ∈ p, x ≠ omitV) → (∀ pr ∈ twistedPairsOf5 p, pr ∈ tablePairsList t) →
        ∃ f : Fin 5 ↪ Fin 6, (∀ i : Fin 5, f i ∈ S) ∧
          ∀ a b c d : Fin 5, a < b → b < c → c < d →
            IsTwisted4On (tableToCrossSystem t) (f a) (f b) (f c) (f d) := by
      intro p hlen hnd hne hpairs
      rcases p with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
      let fn : Fin 5 → Fin 6 := fun i =>
        match i with
        | ⟨0, _⟩ => v0
        | ⟨1, _⟩ => v1
        | ⟨2, _⟩ => v2
        | ⟨3, _⟩ => v3
        | ⟨4, _⟩ => v4
      have hfn_inj : Function.Injective fn := by
        intro i j hij
        have hi : fn i = [v0, v1, v2, v3, v4][i.1]'(by simp) := by fin_cases i <;> rfl
        have hj : fn j = [v0, v1, v2, v3, v4][j.1]'(by simp) := by fin_cases j <;> rfl
        rw [hi, hj] at hij
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
      refine ⟨⟨fn, hfn_inj⟩, ?_, ?_⟩
      · intro i
        rw [hS_eq, Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        fin_cases i
        · exact hne v0 (by simp)
        · exact hne v1 (by simp)
        · exact hne v2 (by simp)
        · exact hne v3 (by simp)
        · exact hne v4 (by simp)
      · intro a b c d hab hbc hcd
        have hcross_in : s(s(fn a, fn d), s(fn b, fn c)) ∈ tablePairsList t := by
          apply hpairs
          have h5 : (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3) ∨ (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 4) ∨
              (a = 0 ∧ b = 1 ∧ c = 3 ∧ d = 4) ∨ (a = 0 ∧ b = 2 ∧ c = 3 ∧ d = 4) ∨
              (a = 1 ∧ b = 2 ∧ c = 3 ∧ d = 4) := by
            have ha := a.2; have hb := b.2; have hc := c.2; have hd := d.2
            have h1 : a.1 < b.1 := hab; have h2 : b.1 < c.1 := hbc; have h3 : c.1 < d.1 := hcd
            have hc' : (a.1 = 0 ∧ b.1 = 1 ∧ c.1 = 2 ∧ d.1 = 3) ∨
                (a.1 = 0 ∧ b.1 = 1 ∧ c.1 = 2 ∧ d.1 = 4) ∨
                (a.1 = 0 ∧ b.1 = 1 ∧ c.1 = 3 ∧ d.1 = 4) ∨
                (a.1 = 0 ∧ b.1 = 2 ∧ c.1 = 3 ∧ d.1 = 4) ∨
                (a.1 = 1 ∧ b.1 = 2 ∧ c.1 = 3 ∧ d.1 = 4) := by omega
            rcases hc' with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ |
                ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
            · exact Or.inl ⟨Fin.ext e1, Fin.ext e2, Fin.ext e3, Fin.ext e4⟩
            · exact Or.inr (Or.inl ⟨Fin.ext e1, Fin.ext e2, Fin.ext e3, Fin.ext e4⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨Fin.ext e1, Fin.ext e2, Fin.ext e3, Fin.ext e4⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext e1, Fin.ext e2, Fin.ext e3, Fin.ext e4⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Fin.ext e1, Fin.ext e2, Fin.ext e3, Fin.ext e4⟩)))
          rcases h5 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
              ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp [twistedPairsOf5, fn]
        obtain ⟨q, hq, k0, k1, k2, h01', h02', _, he0, he1, he2⟩ :=
          distinct4_to_quad (fun h => ne_of_lt hab (hfn_inj h))
            (fun h => ne_of_lt (lt_trans hab hbc) (hfn_inj h))
            (fun h => ne_of_lt (lt_trans (lt_trans hab hbc) hcd) (hfn_inj h))
            (fun h => ne_of_lt hbc (hfn_inj h))
            (fun h => ne_of_lt (lt_trans hbc hcd) (hfn_inj h))
            (fun h => ne_of_lt hcd (hfn_inj h))
        rw [he0] at hcross_in
        have hk0 : k0 = quadCode t q := (crossPairOfCode_mem_tablePairs_iff t hq k0).mp hcross_in
        refine ⟨?_, ?_, ?_⟩
        · change s(s(fn a, fn d), s(fn b, fn c)) ∈ tableToFinset t
          rw [tableToFinset, List.mem_toFinset, he0]; exact hcross_in
        · change s(s(fn a, fn b), s(fn c, fn d)) ∉ tableToFinset t
          rw [tableToFinset, List.mem_toFinset, he1, crossPairOfCode_mem_tablePairs_iff t hq k1]
          exact fun h => h01' (hk0.trans h.symm)
        · change s(s(fn a, fn c), s(fn b, fn d)) ∉ tableToFinset t
          rw [tableToFinset, List.mem_toFinset, he2, crossPairOfCode_mem_tablePairs_iff t hq k2]
          exact fun h => h02' (hk0.trans h.symm)
    have use_omit : ∀ (o : Fin 5) (c4 : Fin 3 × Fin 3 × Fin 3 × Fin 3),
        omitV = Fin.castSucc o → c4 ∈ optsFor o →
        (∀ pr ∈ optPairsFor o c4, pr ∈ tablePairsList t) →
        ∃ f : Fin 5 ↪ Fin 6, (∀ i : Fin 5, f i ∈ S) ∧
          ∀ a b c d : Fin 5, a < b → b < c → c < d →
            IsTwisted4On (tableToCrossSystem t) (f a) (f b) (f c) (f d) := by
      intro o c4 ho hc4 hsub
      have hmem_pair : ∃ p, (c4, p) ∈ optsWithPerm o := by
        have : c4 ∈ (optsWithPerm o).map Prod.fst := by fin_cases o <;> exact hc4
        rcases List.mem_map.mp this with ⟨⟨c4', p⟩, hp, rfl⟩
        exact ⟨p, hp⟩
      rcases hmem_pair with ⟨p, hp⟩
      have hsnd := checkOptsSoundB_true
      simp only [checkOptsSoundB, List.all_eq_true] at hsnd
      have hs := hsnd o (List.mem_finRange o) (c4, p) hp
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at hs
      rcases hs with ⟨⟨⟨hlen, hnd⟩, hne⟩, htwp⟩
      exact build_from_list p hlen hnd (fun x hx => ho ▸ hne x hx) (fun pr hpr => hsub pr (htwp pr hpr))
    fin_cases omitV
    · exact use_omit 0 (t.c6, t.c7, t.c8, t.c9) rfl hmem.2.2.2.2
        (by intro pr hpr; simp [optPairsFor, omitBaseQuad, omitQuads5] at hpr;
            rcases hpr with rfl | rfl | rfl | rfl | rfl <;> simp [tablePairsList])
    · exact use_omit 1 (t.c3, t.c4, t.c5, t.c9) rfl hmem.2.2.2.1
        (by intro pr hpr; simp [optPairsFor, omitBaseQuad, omitQuads5] at hpr;
            rcases hpr with rfl | rfl | rfl | rfl | rfl <;> simp [tablePairsList])
    · exact use_omit 2 (t.c1, t.c2, t.c5, t.c8) rfl hmem.2.2.1
        (by intro pr hpr; simp [optPairsFor, omitBaseQuad, omitQuads5] at hpr;
            rcases hpr with rfl | rfl | rfl | rfl | rfl <;> simp [tablePairsList])
    · exact use_omit 3 (t.c0, t.c2, t.c4, t.c7) rfl hmem.2.1
        (by intro pr hpr; simp [optPairsFor, omitBaseQuad, omitQuads5] at hpr;
            rcases hpr with rfl | rfl | rfl | rfl | rfl <;> simp [tablePairsList])
    · exact use_omit 4 (t.c0, t.c1, t.c3, t.c6) rfl hmem.1
        (by intro pr hpr; simp [optPairsFor, omitBaseQuad, omitQuads5] at hpr;
            rcases hpr with rfl | rfl | rfl | rfl | rfl <;> simp [tablePairsList])
    · exact build_from_list [0, 1, 2, 3, 4] rfl (by decide)
        (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide)
        (by intro pr hpr; simp [twistedPairsOf5] at hpr;
            rcases hpr with rfl | rfl | rfl | rfl | rfl <;> simp [tablePairsList, crossPairOfCode])
  · -- Normalized on {0, 1, 2, 3, 4}
    intro a b c d hab hbc hcd hd5
    have h5 : (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3) ∨ (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 4) ∨
        (a = 0 ∧ b = 1 ∧ c = 3 ∧ d = 4) ∨ (a = 0 ∧ b = 2 ∧ c = 3 ∧ d = 4) ∨
        (a = 1 ∧ b = 2 ∧ c = 3 ∧ d = 4) := by
      have h1 : a.1 < b.1 := hab; have h2 : b.1 < c.1 := hbc; have h3 : c.1 < d.1 := hcd
      have hc' : (a.1 = 0 ∧ b.1 = 1 ∧ c.1 = 2 ∧ d.1 = 3) ∨
          (a.1 = 0 ∧ b.1 = 1 ∧ c.1 = 2 ∧ d.1 = 4) ∨
          (a.1 = 0 ∧ b.1 = 1 ∧ c.1 = 3 ∧ d.1 = 4) ∨
          (a.1 = 0 ∧ b.1 = 2 ∧ c.1 = 3 ∧ d.1 = 4) ∨
          (a.1 = 1 ∧ b.1 = 2 ∧ c.1 = 3 ∧ d.1 = 4) := by omega
      rcases hc' with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ |
          ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
      · exact Or.inl ⟨Fin.ext e1, Fin.ext e2, Fin.ext e3, Fin.ext e4⟩
      · exact Or.inr (Or.inl ⟨Fin.ext e1, Fin.ext e2, Fin.ext e3, Fin.ext e4⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨Fin.ext e1, Fin.ext e2, Fin.ext e3, Fin.ext e4⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext e1, Fin.ext e2, Fin.ext e3, Fin.ext e4⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Fin.ext e1, Fin.ext e2, Fin.ext e3, Fin.ext e4⟩)))
    have hq_mem : (a, b, c, d) ∈ all15Quads ∧ quadCode t (a, b, c, d) = 0 := by
      rcases h5 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> exact ⟨by decide, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · change crossPairOfCode a b c d 0 ∈ tableToFinset t
      rw [tableToFinset, List.mem_toFinset, crossPairOfCode_mem_tablePairs_iff t hq_mem.1 0]
      exact hq_mem.2.symm
    · change crossPairOfCode a b c d 1 ∉ tableToFinset t
      rw [tableToFinset, List.mem_toFinset, crossPairOfCode_mem_tablePairs_iff t hq_mem.1 1, hq_mem.2]
      decide
    · change crossPairOfCode a b c d 2 ∉ tableToFinset t
      rw [tableToFinset, List.mem_toFinset, crossPairOfCode_mem_tablePairs_iff t hq_mem.1 2, hq_mem.2]
      decide

private def permsOf4 {α : Type*} : List α → List (List α)
  | [a, b, c, d] =>
    [ [a, b, c, d], [a, b, d, c], [a, c, b, d], [a, c, d, b], [a, d, b, c], [a, d, c, b],
      [b, a, c, d], [b, a, d, c], [b, c, a, d], [b, c, d, a], [b, d, a, c], [b, d, c, a],
      [c, a, b, d], [c, a, d, b], [c, b, a, d], [c, b, d, a], [c, d, a, b], [c, d, b, a],
      [d, a, b, c], [d, a, c, b], [d, b, a, c], [d, b, c, a], [d, c, a, b], [d, c, b, a] ]
  | _ => []

private def permsOf5 {α : Type*} : List α → List (List α)
  | [a, b, c, d, e] =>
    (permsOf4 [b, c, d, e]).map (a :: ·) ++
    (permsOf4 [a, c, d, e]).map (b :: ·) ++
    (permsOf4 [a, b, d, e]).map (c :: ·) ++
    (permsOf4 [a, b, c, e]).map (d :: ·) ++
    (permsOf4 [a, b, c, d]).map (e :: ·)
  | _ => []

private lemma perm3_cases {α : Type*} [DecidableEq α] {x y z u v w : α}
    (h : [x, y, z].Perm [u, v, w]) :
    [x, y, z] = [u, v, w] ∨ [x, y, z] = [u, w, v] ∨
    [x, y, z] = [v, u, w] ∨ [x, y, z] = [v, w, u] ∨
    [x, y, z] = [w, u, v] ∨ [x, y, z] = [w, v, u] := by
  have hx : x = u ∨ x = v ∨ x = w := by
    have := h.subset (by simp : x ∈ [x, y, z]); simpa using this
  rcases hx with hxu | hxv | hxw
  · rw [hxu] at h ⊢
    have h1 : [y, z].Perm [v, w] := h.cons_inv
    rcases List.perm_pair.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rw [hxv] at h ⊢
    have h1 : [y, z].Perm [u, w] := (h.trans (List.Perm.swap v u [w])).cons_inv
    rcases List.perm_pair.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rw [hxw] at h ⊢
    have h1 : [y, z].Perm [u, v] :=
      (h.trans ((List.Perm.swap w v []).cons u |>.trans (List.Perm.swap w u [v]))).cons_inv
    rcases List.perm_pair.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private lemma mem_permsOf4_of_perm {α : Type*} [DecidableEq α] {a b c d : α} {l : List α}
    (h : l.Perm [a, b, c, d]) : l ∈ permsOf4 [a, b, c, d] := by
  have hlen : l.length = 4 := h.length_eq
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _ | _⟩⟩⟩⟩ <;> simp at hlen
  have hx : x = a ∨ x = b ∨ x = c ∨ x = d := by
    have := h.subset (by simp : x ∈ [x, y, z, w]); simpa using this
  rcases hx with hxa | hxb | hxc | hxd
  · rw [hxa] at h ⊢
    have h1 : [y, z, w].Perm [b, c, d] := h.cons_inv
    rcases perm3_cases h1 with heq | heq | heq | heq | heq | heq <;> simp [permsOf4, heq]
  · rw [hxb] at h ⊢
    have h1 : [y, z, w].Perm [a, c, d] := (h.trans (List.Perm.swap b a [c, d])).cons_inv
    rcases perm3_cases h1 with heq | heq | heq | heq | heq | heq <;> simp [permsOf4, heq]
  · rw [hxc] at h ⊢
    have h1 : [y, z, w].Perm [a, b, d] :=
      (h.trans (((List.Perm.swap c b [d]).cons a).trans (List.Perm.swap c a [b, d]))).cons_inv
    rcases perm3_cases h1 with heq | heq | heq | heq | heq | heq <;> simp [permsOf4, heq]
  · rw [hxd] at h ⊢
    have h1 : [y, z, w].Perm [a, b, c] :=
      (h.trans ((((List.Perm.swap d c []).cons b).trans (List.Perm.swap d b [c])).cons a
        |>.trans (List.Perm.swap d a [b, c]))).cons_inv
    rcases perm3_cases h1 with heq | heq | heq | heq | heq | heq <;> simp [permsOf4, heq]

private lemma mem_permsOf5_of_perm {α : Type*} [DecidableEq α] {a b c d e : α} {l : List α}
    (h : l.Perm [a, b, c, d, e]) : l ∈ permsOf5 [a, b, c, d, e] := by
  have hlen : l.length = 5 := h.length_eq
  rcases l with _ | ⟨x, rest⟩ <;> simp at hlen
  have hx : x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e := by
    have := h.subset (by simp : x ∈ x :: rest); simpa using this
  simp only [permsOf5, List.mem_append, List.mem_map]
  rcases hx with hxa | hxb | hxc | hxd | hxe
  · rw [hxa] at h ⊢
    left; left; left; left
    exact ⟨rest, mem_permsOf4_of_perm h.cons_inv, rfl⟩
  · rw [hxb] at h ⊢
    left; left; left; right
    exact ⟨rest, mem_permsOf4_of_perm (h.trans (List.Perm.swap b a [c, d, e])).cons_inv, rfl⟩
  · rw [hxc] at h ⊢
    left; left; right
    have hsw : [a, b, c, d, e].Perm [c, a, b, d, e] :=
      ((List.Perm.swap c b [d, e]).cons a).trans (List.Perm.swap c a [b, d, e])
    exact ⟨rest, mem_permsOf4_of_perm (h.trans hsw).cons_inv, rfl⟩
  · rw [hxd] at h ⊢
    left; right
    have hsw : [a, b, c, d, e].Perm [d, a, b, c, e] :=
      ((((List.Perm.swap d c [e]).cons b).trans (List.Perm.swap d b [c, e])).cons a).trans
        (List.Perm.swap d a [b, c, e])
    exact ⟨rest, mem_permsOf4_of_perm (h.trans hsw).cons_inv, rfl⟩
  · rw [hxe] at h ⊢
    right
    have hsw : [a, b, c, d, e].Perm [e, a, b, c, d] :=
      ((((((List.Perm.swap e d []).cons c).trans (List.Perm.swap e c [d])).cons b).trans
        (List.Perm.swap e b [c, d])).cons a).trans (List.Perm.swap e a [b, c, d])
    exact ⟨rest, mem_permsOf4_of_perm (h.trans hsw).cons_inv, rfl⟩

private def checkOptsCompleteB : Bool :=
  (List.finRange 5).all fun o =>
    (permsOf5 ((List.finRange 6).erase (Fin.castSucc o))).all fun p =>
      match extractOmitCodes o p with
      | none => true
      | some c4 => c4 ∈ optsFor o

private lemma checkOptsCompleteB_true : checkOptsCompleteB = true := by decide

private lemma all15Quads_has_omit :
    ∀ q ∈ all15Quads,
      q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧
      ∃ o : Fin 6, o ≠ q.1 ∧ o ≠ q.2.1 ∧ o ≠ q.2.2.1 ∧ o ≠ q.2.2.2 := by
  have hb : (all15Quads.all fun q =>
      q.1 < q.2.1 && q.2.1 < q.2.2.1 && q.2.2.1 < q.2.2.2 &&
      (List.finRange 6).any fun o =>
        o != q.1 && o != q.2.1 && o != q.2.2.1 && o != q.2.2.2) = true := by decide
  intro q hq
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    bne_iff_ne] at hb
  rcases hb q hq with ⟨⟨⟨h1, h2⟩, h3⟩, o, _, ⟨⟨⟨ho1, ho2⟩, ho3⟩, ho4⟩⟩
  exact ⟨h1, h2, h3, o, ho1, ho2, ho3, ho4⟩

private lemma all15Quads_eq_of_set_eq {q' q : Fin 6 × Fin 6 × Fin 6 × Fin 6}
    (hq' : q' ∈ all15Quads) (hq : q ∈ all15Quads)
    (hs : ({q'.1, q'.2.1, q'.2.2.1, q'.2.2.2} : Finset (Fin 6)) =
          {q.1, q.2.1, q.2.2.1, q.2.2.2}) : q' = q := by
  have hinj : (all15Quads.all fun r₁ => all15Quads.all fun r₂ =>
      if r₁ == r₂ then true else
        !(r₁.1 ∈ [r₂.1, r₂.2.1, r₂.2.2.1, r₂.2.2.2] &&
          r₁.2.1 ∈ [r₂.1, r₂.2.1, r₂.2.2.1, r₂.2.2.2] &&
          r₁.2.2.1 ∈ [r₂.1, r₂.2.1, r₂.2.2.1, r₂.2.2.2] &&
          r₁.2.2.2 ∈ [r₂.1, r₂.2.1, r₂.2.2.1, r₂.2.2.2])) = true := by decide
  simp only [List.all_eq_true] at hinj
  have h' := hinj q' hq' q hq
  by_contra hne
  simp only [beq_iff_eq, hne, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at h'
  have hm : ∀ u, u ∈ ({q'.1, q'.2.1, q'.2.2.1, q'.2.2.2} : Finset (Fin 6)) →
      u ∈ [q.1, q.2.1, q.2.2.1, q.2.2.2] := by
    intro u hu; rw [hs] at hu; simpa using hu
  rcases h' with ((h' | h') | h') | h'
  · exact h' (hm q'.1 (by simp))
  · exact h' (hm q'.2.1 (by simp))
  · exact h' (hm q'.2.2.1 (by simp))
  · exact h' (hm q'.2.2.2 (by simp))

private lemma crossPairOfCode_support {x y z w : Fin 6} {r : Fin 6 × Fin 6 × Fin 6 × Fin 6}
    {k : Fin 3} (heq : s(s(x, w), s(y, z)) = crossPairOfCode r.1 r.2.1 r.2.2.1 r.2.2.2 k) :
    ({x, y, z, w} : Finset (Fin 6)) = {r.1, r.2.1, r.2.2.1, r.2.2.2} := by
  have hpair_set : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : Fin 6},
      s(s(a₁, a₂), s(b₁, b₂)) = s(s(c₁, c₂), s(d₁, d₂)) →
      ({a₁, a₂, b₁, b₂} : Finset (Fin 6)) = {c₁, c₂, d₁, d₂} := by
    intro a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ h
    have h2 : ∀ {u₁ u₂ v₁ v₂ : Fin 6}, s(u₁, u₂) = s(v₁, v₂) →
        ({u₁, u₂} : Finset (Fin 6)) = {v₁, v₂} := by
      intro u₁ u₂ v₁ v₂ h'; rcases Sym2.eq_iff.mp h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · ext u; simp only [Finset.mem_insert, Finset.mem_singleton, or_comm]
    have h4u : ∀ {u₁ u₂ v₁ v₂ : Fin 6},
        ({u₁, u₂, v₁, v₂} : Finset (Fin 6)) = ({u₁, u₂} : Finset (Fin 6)) ∪ {v₁, v₂} := by
      intro u₁ u₂ v₁ v₂; ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
    rw [h4u, h4u]
    rcases Sym2.eq_iff.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · rw [h2 hA, h2 hB]
    · rw [h2 hA, h2 hB, Finset.union_comm]
  rcases r with ⟨r1, r2, r3, r4⟩
  have hperm1 : ∀ {u₁ u₂ u₃ u₄ : Fin 6}, ({u₁, u₄, u₂, u₃} : Finset (Fin 6)) = {u₁, u₂, u₃, u₄} := by
    intro u₁ u₂ u₃ u₄; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
  have hperm2 : ∀ {u₁ u₂ u₃ u₄ : Fin 6}, ({u₁, u₃, u₂, u₄} : Finset (Fin 6)) = {u₁, u₂, u₃, u₄} := by
    intro u₁ u₂ u₃ u₄; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
  fin_cases k <;> simp only [crossPairOfCode] at heq
  · rw [← hperm1, hpair_set heq, hperm1]
  · rw [← hperm1, hpair_set heq]
  · rw [← hperm1, hpair_set heq, hperm2]

private lemma omit_quads_in_opts {C : CrossSystem 6} (hC : LocallyTwisted5 C)
    {X : Finset (Sym2 (Sym2 (Fin 6)))}
    (hCX : ∀ e₁ e₂ : Sym2 (Fin 6), C.crosses e₁ e₂ ↔ s(e₁, e₂) ∈ X)
    (t : Table10) (ht_eq : tableToFinset t = X) (o : Fin 5) :
    match omitQuads5 o with
    | [q0, q1, q2, q3] => (quadCode t q0, quadCode t q1, quadCode t q2, quadCode t q3) ∈ optsFor o
    | _ => True := by
  have hcard5 : (Finset.univ.erase (Fin.castSucc o) : Finset (Fin 6)).card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  obtain ⟨f, hfS, hftw⟩ := hC (Finset.univ.erase (Fin.castSucc o)) hcard5
  let p : List (Fin 6) := [f 0, f 1, f 2, f 3, f 4]
  have hp_nodup : p.Nodup := by
    have hi : ∀ i j : Fin 5, i ≠ j → f i ≠ f j := fun i j h => fun heq => h (f.injective heq)
    simp [p, hi 0 1 (by decide), hi 0 2 (by decide), hi 0 3 (by decide), hi 0 4 (by decide),
      hi 1 2 (by decide), hi 1 3 (by decide), hi 1 4 (by decide),
      hi 2 3 (by decide), hi 2 4 (by decide), hi 3 4 (by decide)]
  have hp_perm : p.Perm ((List.finRange 6).erase (Fin.castSucc o)) := by
    rw [List.perm_ext_iff_of_nodup hp_nodup ((List.nodup_finRange 6).erase _)]
    intro x
    rw [List.Nodup.mem_erase_iff (List.nodup_finRange 6)]
    simp only [List.mem_finRange, and_true]
    constructor
    · intro hx
      simp only [p, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (Finset.mem_erase.mp (hfS 0)).1
      · exact (Finset.mem_erase.mp (hfS 1)).1
      · exact (Finset.mem_erase.mp (hfS 2)).1
      · exact (Finset.mem_erase.mp (hfS 3)).1
      · exact (Finset.mem_erase.mp (hfS 4)).1
    · intro hne
      have him : Finset.univ.image f = Finset.univ.erase (Fin.castSucc o) := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy; rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact hfS i
        · rw [Finset.card_image_of_injective _ f.injective, hcard5, Finset.card_univ, Fintype.card_fin]
      have hx' : x ∈ Finset.univ.image f := by rw [him]; exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      rcases Finset.mem_image.mp hx' with ⟨i, _, rfl⟩
      fin_cases i <;> simp [p]
  have hp_in_perms : p ∈ permsOf5 ((List.finRange 6).erase (Fin.castSucc o)) := by
    fin_cases o <;> exact mem_permsOf5_of_perm hp_perm
  have htw_sub : ∀ pr ∈ twistedPairsOf5 p, pr ∈ tablePairsList t := by
    intro pr hpr
    have hinX : pr ∈ X := by
      simp only [p, twistedPairsOf5, List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl | rfl
      · exact (hCX _ _).mp (hftw 0 1 2 3 (by decide) (by decide) (by decide)).1
      · exact (hCX _ _).mp (hftw 0 1 2 4 (by decide) (by decide) (by decide)).1
      · exact (hCX _ _).mp (hftw 0 1 3 4 (by decide) (by decide) (by decide)).1
      · exact (hCX _ _).mp (hftw 0 2 3 4 (by decide) (by decide) (by decide)).1
      · exact (hCX _ _).mp (hftw 1 2 3 4 (by decide) (by decide) (by decide)).1
    rw [← ht_eq, tableToFinset, List.mem_toFinset] at hinX
    exact hinX
  have hfind : ∀ q : Fin 6 × Fin 6 × Fin 6 × Fin 6, q ∈ all15Quads →
      q.1 ≠ Fin.castSucc o → q.2.1 ≠ Fin.castSucc o →
      q.2.2.1 ≠ Fin.castSucc o → q.2.2.2 ≠ Fin.castSucc o →
      crossPairOfCode q.1 q.2.1 q.2.2.1 q.2.2.2 (quadCode t q) ∈ twistedPairsOf5 p ∧
      findCodeIn (twistedPairsOf5 p) q.1 q.2.1 q.2.2.1 q.2.2.2 = some (quadCode t q) := by
    intro q hq h1 h2 h3 h4
    have hsurj : ∀ u : Fin 6, u ≠ Fin.castSucc o → ∃ i : Fin 5, f i = u := by
      intro u hu
      have hu' : u ∈ p := hp_perm.mem_iff.mpr ((List.Nodup.mem_erase_iff (List.nodup_finRange 6)).mpr ⟨hu, List.mem_finRange u⟩)
      simp only [p, List.mem_cons, List.not_mem_nil, or_false] at hu'
      rcases hu' with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
    have hpair_in_tw : ∃ c : Fin 3, crossPairOfCode q.1 q.2.1 q.2.2.1 q.2.2.2 c ∈ twistedPairsOf5 p := by
      obtain ⟨i1, hi1⟩ := hsurj q.1 h1
      obtain ⟨i2, hi2⟩ := hsurj q.2.1 h2
      obtain ⟨i3, hi3⟩ := hsurj q.2.2.1 h3
      obtain ⟨i4, hi4⟩ := hsurj q.2.2.2 h4
      obtain ⟨hql1, hql2, hql3, _⟩ := all15Quads_has_omit q hq
      have hne12 : i1 ≠ i2 := fun h => ne_of_lt hql1 (by rw [← hi1, ← hi2, h])
      have hne13 : i1 ≠ i3 := fun h => ne_of_lt (lt_trans hql1 hql2) (by rw [← hi1, ← hi3, h])
      have hne14 : i1 ≠ i4 := fun h => ne_of_lt (lt_trans (lt_trans hql1 hql2) hql3) (by rw [← hi1, ← hi4, h])
      have hne23 : i2 ≠ i3 := fun h => ne_of_lt hql2 (by rw [← hi2, ← hi3, h])
      have hne24 : i2 ≠ i4 := fun h => ne_of_lt (lt_trans hql2 hql3) (by rw [← hi2, ← hi4, h])
      have hne34 : i3 ≠ i4 := fun h => ne_of_lt hql3 (by rw [← hi3, ← hi4, h])
      have hcard4 : ({i1, i2, i3, i4} : Finset (Fin 5)).card = 4 := by
        simp [hne12, hne13, hne14, hne23, hne24, hne34]
      have hcomp5 : (Finset.univ \ ({i1, i2, i3, i4} : Finset (Fin 5))).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard4]
      obtain ⟨jo, hjo⟩ := Finset.card_eq_one.mp hcomp5
      have hmem4 : ∀ x : Fin 5, x ∈ ({i1, i2, i3, i4} : Finset (Fin 5)) ↔ x ≠ jo := by
        intro x
        have hx : x ∈ Finset.univ \ ({i1, i2, i3, i4} : Finset (Fin 5)) ↔ x = jo := by
          rw [hjo, Finset.mem_singleton]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
        exact ⟨fun hm he => hx.mpr he hm, fun hne => by_contra fun hn => hne (hx.mp hn)⟩
      have hsorted : ∃ a b c d : Fin 5, a < b ∧ b < c ∧ c < d ∧
          s(s(f a, f d), s(f b, f c)) ∈ twistedPairsOf5 p ∧
          ({f a, f b, f c, f d} : Finset (Fin 6)) = {q.1, q.2.1, q.2.2.1, q.2.2.2} := by
        have build4 : ∀ (a b c d : Fin 5), a < b → b < c → c < d →
            ({a, b, c, d} : Finset (Fin 5)) = {i1, i2, i3, i4} →
            s(s(f a, f d), s(f b, f c)) ∈ twistedPairsOf5 p →
            ∃ a' b' c' d' : Fin 5, a' < b' ∧ b' < c' ∧ c' < d' ∧
              s(s(f a', f d'), s(f b', f c')) ∈ twistedPairsOf5 p ∧
              ({f a', f b', f c', f d'} : Finset (Fin 6)) = {q.1, q.2.1, q.2.2.1, q.2.2.2} := by
          intro a b c d h1' h2' h3' hs' hm'
          refine ⟨a, b, c, d, h1', h2', h3', hm', ?_⟩
          have h1'' : ({f a, f b, f c, f d} : Finset (Fin 6)) = ({a, b, c, d} : Finset (Fin 5)).image f := by simp
          have h2'' : ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin 6)) = ({i1, i2, i3, i4} : Finset (Fin 5)).image f := by
            simp [hi1, hi2, hi3, hi4]
          rw [h1'', h2'', hs']
        fin_cases jo
        · exact build4 1 2 3 4 (by decide) (by decide) (by decide) (by ext x; rw [hmem4]; fin_cases x <;> decide) (by simp [p, twistedPairsOf5])
        · exact build4 0 2 3 4 (by decide) (by decide) (by decide) (by ext x; rw [hmem4]; fin_cases x <;> decide) (by simp [p, twistedPairsOf5])
        · exact build4 0 1 3 4 (by decide) (by decide) (by decide) (by ext x; rw [hmem4]; fin_cases x <;> decide) (by simp [p, twistedPairsOf5])
        · exact build4 0 1 2 4 (by decide) (by decide) (by decide) (by ext x; rw [hmem4]; fin_cases x <;> decide) (by simp [p, twistedPairsOf5])
        · exact build4 0 1 2 3 (by decide) (by decide) (by decide) (by ext x; rw [hmem4]; fin_cases x <;> decide) (by simp [p, twistedPairsOf5])
      rcases hsorted with ⟨a, b, c, d, hab, hbc, hcd, htw_m, hset4⟩
      obtain ⟨q', hq', k0, _, _, _, _, _, he0, _, _⟩ :=
        distinct4_to_quad (fun h => ne_of_lt hab (f.injective h))
          (fun h => ne_of_lt (lt_trans hab hbc) (f.injective h))
          (fun h => ne_of_lt (lt_trans (lt_trans hab hbc) hcd) (f.injective h))
          (fun h => ne_of_lt hbc (f.injective h))
          (fun h => ne_of_lt (lt_trans hbc hcd) (f.injective h))
          (fun h => ne_of_lt hcd (f.injective h))
      have hq'_eq : q' = q :=
        all15Quads_eq_of_set_eq hq' hq ((crossPairOfCode_support he0).symm.trans hset4)
      subst hq'_eq
      exact ⟨k0, he0 ▸ htw_m⟩
    rcases hpair_in_tw with ⟨c, hc⟩
    have hct : c = quadCode t q :=
      (crossPairOfCode_mem_tablePairs_iff t hq c).mp (htw_sub _ hc)
    subst hct
    refine ⟨hc, ?_⟩
    have hnot : ∀ c' : Fin 3, c' ≠ quadCode t q →
        crossPairOfCode q.1 q.2.1 q.2.2.1 q.2.2.2 c' ∉ twistedPairsOf5 p := by
      intro c' hne hmem'
      exact hne ((crossPairOfCode_mem_tablePairs_iff t hq c').mp (htw_sub _ hmem'))
    unfold findCodeIn
    rcases Fin.eq_zero_or_eq_succ (quadCode t q) with h0 | ⟨c', hc'⟩
    · simp only [h0, h0 ▸ hc, ↓reduceIte]
    · have hne0 : (0 : Fin 3) ≠ quadCode t q := by rw [hc']; exact (Fin.succ_ne_zero c').symm
      simp only [hnot 0 hne0, ↓reduceIte]
      rcases Fin.eq_zero_or_eq_succ c' with h1' | ⟨c'', hc''⟩
      · have hq1 : quadCode t q = 1 := by rw [hc', h1']; rfl
        simp only [hq1, hq1 ▸ hc, ↓reduceIte]
      · have hq2 : quadCode t q = 2 := by
          have : c'' = 0 := Subsingleton.elim _ _
          rw [hc', hc'', this]; rfl
        have hne1 : (1 : Fin 3) ≠ quadCode t q := by rw [hq2]; decide
        simp only [hnot 1 hne1, hq2, hq2 ▸ hc, ↓reduceIte]
  have hcomp := checkOptsCompleteB_true
  simp only [checkOptsCompleteB, List.all_eq_true] at hcomp
  have hco := hcomp o (List.mem_finRange o) p hp_in_perms
  fin_cases o
  · have hb := (hfind (1, 2, 3, 4) (by decide) (by decide) (by decide) (by decide) (by decide)).1
    have hq0 := (hfind (1, 2, 3, 5) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    have hq1 := (hfind (1, 2, 4, 5) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    have hq2 := (hfind (1, 3, 4, 5) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    have hq3 := (hfind (2, 3, 4, 5) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    simp only [quadCode] at hb
    simp only [extractOmitCodes, omitBaseQuad, omitQuads5, hb, ↓reduceIte, hq0, hq1, hq2, hq3,
      decide_eq_true_eq] at hco
    exact hco
  · have hb := (hfind (0, 2, 3, 4) (by decide) (by decide) (by decide) (by decide) (by decide)).1
    have hq0 := (hfind (0, 2, 3, 5) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    have hq1 := (hfind (0, 2, 4, 5) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    have hq2 := (hfind (0, 3, 4, 5) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    have hq3 := (hfind (2, 3, 4, 5) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    simp only [quadCode] at hb
    simp only [extractOmitCodes, omitBaseQuad, omitQuads5, hb, ↓reduceIte, hq0, hq1, hq2, hq3,
      decide_eq_true_eq] at hco
    exact hco
  · have hb := (hfind (0, 1, 3, 4) (by decide) (by decide) (by decide) (by decide) (by decide)).1
    have hq0 := (hfind (0, 1, 3, 5) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    have hq1 := (hfind (0, 1, 4, 5) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    have hq2 := (hfind (0, 3, 4, 5) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    have hq3 := (hfind (1, 3, 4, 5) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    simp only [quadCode] at hb
    simp only [extractOmitCodes, omitBaseQuad, omitQuads5, hb, ↓reduceIte, hq0, hq1, hq2, hq3,
      decide_eq_true_eq] at hco
    exact hco
  · have hb := (hfind (0, 1, 2, 4) (by decide) (by decide) (by decide) (by decide) (by decide)).1
    have hq0 := (hfind (0, 1, 2, 5) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    have hq1 := (hfind (0, 1, 4, 5) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    have hq2 := (hfind (0, 2, 4, 5) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    have hq3 := (hfind (1, 2, 4, 5) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    simp only [quadCode] at hb
    simp only [extractOmitCodes, omitBaseQuad, omitQuads5, hb, ↓reduceIte, hq0, hq1, hq2, hq3,
      decide_eq_true_eq] at hco
    exact hco
  · have hb := (hfind (0, 1, 2, 3) (by decide) (by decide) (by decide) (by decide) (by decide)).1
    have hq0 := (hfind (0, 1, 2, 5) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    have hq1 := (hfind (0, 1, 3, 5) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    have hq2 := (hfind (0, 2, 3, 5) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    have hq3 := (hfind (1, 2, 3, 5) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    simp only [quadCode] at hb
    simp only [extractOmitCodes, omitBaseQuad, omitQuads5, hb, ↓reduceIte, hq0, hq1, hq2, hq3,
      decide_eq_true_eq] at hco
    exact hco

private lemma enumTables_complete {X : Finset (Sym2 (Sym2 (Fin 6)))}
    (hX : IsNormalizedLocallyTwisted6 X) :
    ∃ t ∈ enumTables, tableToFinset t = X := by
  rcases hX with ⟨C, hC, hnorm, hCX⟩
  have hquad_uniq : ∀ q ∈ all15Quads, ∃! k : Fin 3,
      crossPairOfCode q.1 q.2.1 q.2.2.1 q.2.2.2 k ∈ X := by
    intro q hq
    obtain ⟨h12, h23, h34, o, ho1, ho2, ho3, ho4⟩ := all15Quads_has_omit q hq
    have hcard_o : (Finset.univ.erase o : Finset (Fin 6)).card = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ, Fintype.card_fin]
    obtain ⟨f, hfS, hftw⟩ := hC (Finset.univ.erase o) hcard_o
    have hsurj : ∀ u : Fin 6, u ≠ o → ∃ i : Fin 5, f i = u := by
      intro u hu
      have him : Finset.univ.image f = Finset.univ.erase o := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hfS i
        · rw [Finset.card_image_of_injective _ f.injective, hcard_o, Finset.card_univ, Fintype.card_fin]
      have hu' : u ∈ Finset.univ.image f := by rw [him]; exact Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩
      rcases Finset.mem_image.mp hu' with ⟨i, _, hi⟩
      exact ⟨i, hi⟩
    obtain ⟨i1, hi1⟩ := hsurj q.1 ho1.symm
    obtain ⟨i2, hi2⟩ := hsurj q.2.1 ho2.symm
    obtain ⟨i3, hi3⟩ := hsurj q.2.2.1 ho3.symm
    obtain ⟨i4, hi4⟩ := hsurj q.2.2.2 ho4.symm
    have h4set : ({i1, i2, i3, i4} : Finset (Fin 5)).card = 4 := by
      have hne12 : i1 ≠ i2 := fun h => ne_of_lt h12 (by rw [← hi1, ← hi2, h])
      have hne13 : i1 ≠ i3 := fun h => ne_of_lt (lt_trans h12 h23) (by rw [← hi1, ← hi3, h])
      have hne14 : i1 ≠ i4 := fun h => ne_of_lt (lt_trans (lt_trans h12 h23) h34) (by rw [← hi1, ← hi4, h])
      have hne23 : i2 ≠ i3 := fun h => ne_of_lt h23 (by rw [← hi2, ← hi3, h])
      have hne24 : i2 ≠ i4 := fun h => ne_of_lt (lt_trans h23 h34) (by rw [← hi2, ← hi4, h])
      have hne34 : i3 ≠ i4 := fun h => ne_of_lt h34 (by rw [← hi3, ← hi4, h])
      simp [hne12, hne13, hne14, hne23, hne24, hne34]
    have hcomp5 : (Finset.univ \ ({i1, i2, i3, i4} : Finset (Fin 5))).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, h4set]
    obtain ⟨j_omit, hj_omit⟩ := Finset.card_eq_one.mp hcomp5
    have h_sorted : ∃ a b c d : Fin 5, a < b ∧ b < c ∧ c < d ∧
        ∀ x : Fin 5, x ∈ ({i1, i2, i3, i4} : Finset (Fin 5)) ↔ x = a ∨ x = b ∨ x = c ∨ x = d := by
      have hj_eq : ∀ x : Fin 5, x ∈ ({i1, i2, i3, i4} : Finset (Fin 5)) ↔ x ≠ j_omit := by
        intro x
        have hx : x ∈ Finset.univ \ ({i1, i2, i3, i4} : Finset (Fin 5)) ↔ x = j_omit := by
          rw [hj_omit, Finset.mem_singleton]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
        exact ⟨fun hm heq => hx.mpr heq hm, fun hne => by_contra fun hn => hne (hx.mp hn)⟩
      fin_cases j_omit
      · exact ⟨1, 2, 3, 4, by decide, by decide, by decide, fun x => by rw [hj_eq]; fin_cases x <;> decide⟩
      · exact ⟨0, 2, 3, 4, by decide, by decide, by decide, fun x => by rw [hj_eq]; fin_cases x <;> decide⟩
      · exact ⟨0, 1, 3, 4, by decide, by decide, by decide, fun x => by rw [hj_eq]; fin_cases x <;> decide⟩
      · exact ⟨0, 1, 2, 4, by decide, by decide, by decide, fun x => by rw [hj_eq]; fin_cases x <;> decide⟩
      · exact ⟨0, 1, 2, 3, by decide, by decide, by decide, fun x => by rw [hj_eq]; fin_cases x <;> decide⟩
    rcases h_sorted with ⟨a, b, c, d, hab, hbc, hcd, hmem4⟩
    have htw := hftw a b c d hab hbc hcd
    obtain ⟨q', hq', k0, k1, k2, h01, h02, h12', he0, he1, he2⟩ :=
      distinct4_to_quad (fun h => ne_of_lt hab (f.injective h))
        (fun h => ne_of_lt (lt_trans hab hbc) (f.injective h))
        (fun h => ne_of_lt (lt_trans (lt_trans hab hbc) hcd) (f.injective h))
        (fun h => ne_of_lt hbc (f.injective h))
        (fun h => ne_of_lt (lt_trans hbc hcd) (f.injective h))
        (fun h => ne_of_lt hcd (f.injective h))
    have hq'_eq : q' = q := by
      have hset_eq : ({f a, f b, f c, f d} : Finset (Fin 6)) = {q.1, q.2.1, q.2.2.1, q.2.2.2} := by
        ext u
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl)
          · have h' := (hmem4 a).mpr (Or.inl rfl)
            simp only [Finset.mem_insert, Finset.mem_singleton] at h'
            rcases h' with rfl | rfl | rfl | rfl <;> simp [hi1, hi2, hi3, hi4]
          · have h' := (hmem4 b).mpr (Or.inr (Or.inl rfl))
            simp only [Finset.mem_insert, Finset.mem_singleton] at h'
            rcases h' with rfl | rfl | rfl | rfl <;> simp [hi1, hi2, hi3, hi4]
          · have h' := (hmem4 c).mpr (Or.inr (Or.inr (Or.inl rfl)))
            simp only [Finset.mem_insert, Finset.mem_singleton] at h'
            rcases h' with rfl | rfl | rfl | rfl <;> simp [hi1, hi2, hi3, hi4]
          · have h' := (hmem4 d).mpr (Or.inr (Or.inr (Or.inr rfl)))
            simp only [Finset.mem_insert, Finset.mem_singleton] at h'
            rcases h' with rfl | rfl | rfl | rfl <;> simp [hi1, hi2, hi3, hi4]
        · rintro (rfl | rfl | rfl | rfl)
          · rcases (hmem4 i1).mp (by simp) with rfl | rfl | rfl | rfl <;> simp [hi1]
          · rcases (hmem4 i2).mp (by simp) with rfl | rfl | rfl | rfl <;> simp [hi2]
          · rcases (hmem4 i3).mp (by simp) with rfl | rfl | rfl | rfl <;> simp [hi3]
          · rcases (hmem4 i4).mp (by simp) with rfl | rfl | rfl | rfl <;> simp [hi4]
      exact all15Quads_eq_of_set_eq hq' hq ((crossPairOfCode_support he0).symm.trans hset_eq)
    subst hq'_eq
    refine ⟨k0, ?_, ?_⟩
    · dsimp only; rw [← he0]; exact (hCX _ _).mp htw.1
    · intro k hk
      by_contra hkne
      have hcases : k = k1 ∨ k = k2 := by
        fin_cases k0 <;> fin_cases k1 <;> fin_cases k2 <;> fin_cases k <;> simp_all
      rcases hcases with rfl | rfl
      · exact htw.2.1 ((hCX _ _).mpr (by rwa [he1]))
      · exact htw.2.2 ((hCX _ _).mpr (by rwa [he2]))
  choose getCode hgetCode_mem hgetCode_uniq using hquad_uniq
  let t : Table10 :=
    ⟨getCode (0, 1, 2, 5) (by decide), getCode (0, 1, 3, 5) (by decide),
     getCode (0, 1, 4, 5) (by decide), getCode (0, 2, 3, 5) (by decide),
     getCode (0, 2, 4, 5) (by decide), getCode (0, 3, 4, 5) (by decide),
     getCode (1, 2, 3, 5) (by decide), getCode (1, 2, 4, 5) (by decide),
     getCode (1, 3, 4, 5) (by decide), getCode (2, 3, 4, 5) (by decide)⟩
  have hcode_eq : ∀ q (hq : q ∈ all15Quads), quadCode t q = getCode q hq := by
    intro q hq
    have hbase : ∀ (a b c d : Fin 6) (hq' : (a, b, c, d) ∈ all15Quads),
        a < b → b < c → c < d → d.1 < 5 → quadCode t (a, b, c, d) = 0 →
        getCode (a, b, c, d) hq' = 0 := by
      intro a b c d hq' h1 h2 h3 h4 _
      exact (hgetCode_uniq (a, b, c, d) hq' 0 ((hCX _ _).mp (hnorm a b c d h1 h2 h3 h4).1)).symm
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (hbase 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) rfl).symm
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (hbase 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) rfl).symm
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (hbase 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) rfl).symm
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (hbase 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) rfl).symm
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (hbase 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) rfl).symm
    rcases List.mem_cons.mp hq with rfl | hq; · simp only [quadCode, t]
    rcases List.mem_cons.mp hq with rfl | hq; · simp only [quadCode, t]
    rcases List.mem_cons.mp hq with rfl | hq; · simp only [quadCode, t]
    rcases List.mem_cons.mp hq with rfl | hq; · simp only [quadCode, t]
    rcases List.mem_cons.mp hq with rfl | hq; · simp only [quadCode, t]
    rcases List.mem_cons.mp hq with rfl | hq; · simp only [quadCode, t]
    rcases List.mem_cons.mp hq with rfl | hq; · simp only [quadCode, t]
    rcases List.mem_cons.mp hq with rfl | hq; · simp only [quadCode, t]
    rcases List.mem_cons.mp hq with rfl | hq; · simp only [quadCode, t]
    rcases List.mem_cons.mp hq with rfl | hq; · simp only [quadCode, t]
    exact absurd hq (by simp)
  have ht_eq : tableToFinset t = X := by
    ext pr
    constructor
    · intro hpr
      rw [tableToFinset, List.mem_toFinset, tablePairsList_eq_map, List.mem_map] at hpr
      rcases hpr with ⟨q, hq, rfl⟩
      rw [hcode_eq q hq]
      exact hgetCode_mem q hq
    · intro hpr
      induction pr using Sym2.ind with
      | _ e₁ e₂ =>
        have hcr : C.crosses e₁ e₂ := (hCX e₁ e₂).mpr hpr
        induction e₁ using Sym2.ind with
        | _ x w =>
          induction e₂ using Sym2.ind with
          | _ y z =>
            have hdisj := C.disjoint hcr
            have hnd := C.nondeg hcr
            have hxw : x ≠ w := fun h => hnd.1 (Sym2.mk_isDiag_iff.mpr h)
            have hyz : y ≠ z := fun h => hnd.2 (Sym2.mk_isDiag_iff.mpr h)
            have hxy : x ≠ y := fun h => hdisj x ⟨by simp, by simp [h]⟩
            have hxz : x ≠ z := fun h => hdisj x ⟨by simp, by simp [h]⟩
            have hyw : y ≠ w := fun h => hdisj y ⟨by simp [h], by simp⟩
            have hzw : z ≠ w := fun h => hdisj z ⟨by simp [h], by simp⟩
            obtain ⟨q, hq, k0, _, _, _, _, _, he0, _, _⟩ :=
              distinct4_to_quad hxy hxz hxw hyz hyw hzw
            rw [he0] at hpr ⊢
            have hk0 : k0 = quadCode t q := by
              rw [hcode_eq q hq]
              exact hgetCode_uniq q hq k0 hpr
            rw [tableToFinset, List.mem_toFinset, crossPairOfCode_mem_tablePairs_iff t hq k0]
            exact hk0
  refine ⟨t, ?_, ht_eq⟩
  rw [mem_enumTables_iff]
  exact ⟨omit_quads_in_opts hC hCX t ht_eq 4, omit_quads_in_opts hC hCX t ht_eq 3,
    omit_quads_in_opts hC hCX t ht_eq 2, omit_quads_in_opts hC hCX t ht_eq 1,
    omit_quads_in_opts hC hCX t ht_eq 0⟩

private def witnessEdgeList (cyc : List (Fin 6)) (extra : List (Fin 6 × Fin 6)) :
    List (Sym2 (Fin 6)) :=
  match cyc with
  | [v0, v1, v2, v3, v4, v5] =>
    [s(v0, v1), s(v1, v2), s(v2, v3), s(v3, v4), s(v4, v5), s(v5, v0)] ++
      extra.map (fun p => s(p.1, p.2))
  | _ => []

private def checkPairDisjointFromEdges (edges : List (Sym2 (Fin 6)))
    (a b c d : Fin 6) (code : Fin 3) : Bool :=
  match code with
  | ⟨0, _⟩ => !(s(a, d) ∈ edges && s(b, c) ∈ edges)
  | ⟨1, _⟩ => !(s(a, b) ∈ edges && s(c, d) ∈ edges)
  | ⟨2, _⟩ => !(s(a, c) ∈ edges && s(b, d) ∈ edges)

private def checkWitnessEntry (entry : Table10 × List (Fin 6) × List (Fin 6 × Fin 6)) : Bool :=
  let (t, cyc, extra) := entry
  let edges := witnessEdgeList cyc extra
  cyc.length == 6 &&
  cyc.Nodup &&
  edges.length == 9 &&
  edges.Nodup &&
  edges.all (fun e => !e.IsDiag) &&
  all15Quads.all fun q =>
    checkPairDisjointFromEdges edges q.1 q.2.1 q.2.2.1 q.2.2.2 (quadCode t q)

private lemma list_split4 {α : Type} (l : List α) :
    l = (l.take 33 ++ (l.drop 33).take 33) ++ ((l.drop 66).take 33 ++ l.drop 99) := by
  have h1 : (l.drop 66).take 33 ++ l.drop 99 = l.drop 66 := by
    have : l.drop 99 = (l.drop 66).drop 33 := by simp [List.drop_drop]
    rw [this, List.take_append_drop]
  have h2 : (l.drop 33).take 33 ++ l.drop 66 = l.drop 33 := by
    have : l.drop 66 = (l.drop 33).drop 33 := by simp [List.drop_drop]
    rw [this, List.take_append_drop]
  rw [h1, List.append_assoc, h2, List.take_append_drop]

private lemma witnessData_matches_enum : witnessData.map Prod.fst = enumTables := by
  have h0 : (witnessData.take 33).map Prod.fst = enumTables.take 33 := by decide
  have h1 : ((witnessData.drop 33).take 33).map Prod.fst = (enumTables.drop 33).take 33 := by decide
  have h2 : ((witnessData.drop 66).take 33).map Prod.fst = (enumTables.drop 66).take 33 := by decide
  have h3 : (witnessData.drop 99).map Prod.fst = enumTables.drop 99 := by decide
  rw [list_split4 witnessData, list_split4 enumTables,
    List.map_append, List.map_append, List.map_append, h0, h1, h2, h3]

private lemma enumTables_length : enumTables.length = 132 := by
  have h0 : (enumTables.take 33).length = 33 := by decide
  have h1 : ((enumTables.drop 33).take 33).length = 33 := by decide
  have h2 : ((enumTables.drop 66).take 33).length = 33 := by decide
  have h3 : (enumTables.drop 99).length = 33 := by decide
  rw [list_split4 enumTables, List.length_append, List.length_append, List.length_append,
    h0, h1, h2, h3]

private lemma nodup_append_of_disj {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hd : l₁.all (fun x => decide (x ∉ l₂)) = true) :
    (l₁ ++ l₂).Nodup := by
  rw [List.nodup_append]
  refine ⟨h1, h2, fun x hx1 y hx2 hxy => ?_⟩
  subst hxy
  have := List.all_eq_true.mp hd x hx1
  simp only [decide_eq_true_eq] at this
  exact this hx2

private lemma enumTables_nodup : enumTables.Nodup := by
  let c0 := enumTables.take 33
  let c1 := (enumTables.drop 33).take 33
  let c2 := (enumTables.drop 66).take 33
  let c3 := enumTables.drop 99
  have hsplit : enumTables = (c0 ++ c1) ++ (c2 ++ c3) := by
    change enumTables = (enumTables.take 33 ++ (enumTables.drop 33).take 33) ++
      ((enumTables.drop 66).take 33 ++ enumTables.drop 99)
    have h1 : (enumTables.drop 66).take 33 ++ enumTables.drop 99 = enumTables.drop 66 := by
      have : enumTables.drop 99 = (enumTables.drop 66).drop 33 := by simp [List.drop_drop]
      rw [this, List.take_append_drop]
    have h2 : (enumTables.drop 33).take 33 ++ enumTables.drop 66 = enumTables.drop 33 := by
      have : enumTables.drop 66 = (enumTables.drop 33).drop 33 := by simp [List.drop_drop]
      rw [this, List.take_append_drop]
    rw [h1, List.append_assoc, h2, List.take_append_drop]
  rw [hsplit]
  have hn0 : c0.Nodup := by decide
  have hn1 : c1.Nodup := by decide
  have hn2 : c2.Nodup := by decide
  have hn3 : c3.Nodup := by decide
  have hd01 : c0.all (fun x => decide (x ∉ c1)) = true := by decide
  have hd23 : c2.all (fun x => decide (x ∉ c3)) = true := by decide
  have hd02 : c0.all (fun x => decide (x ∉ c2)) = true := by decide
  have hd03 : c0.all (fun x => decide (x ∉ c3)) = true := by decide
  have hd12 : c1.all (fun x => decide (x ∉ c2)) = true := by decide
  have hd13 : c1.all (fun x => decide (x ∉ c3)) = true := by decide
  have hd_left_right : (c0 ++ c1).all (fun x => decide (x ∉ c2 ++ c3)) = true := by
    rw [List.all_eq_true]
    intro x hx
    simp only [decide_eq_true_eq, List.mem_append, not_or]
    rcases List.mem_append.mp hx with h | h
    · exact ⟨of_decide_eq_true (List.all_eq_true.mp hd02 x h),
        of_decide_eq_true (List.all_eq_true.mp hd03 x h)⟩
    · exact ⟨of_decide_eq_true (List.all_eq_true.mp hd12 x h),
        of_decide_eq_true (List.all_eq_true.mp hd13 x h)⟩
  exact nodup_append_of_disj (nodup_append_of_disj hn0 hn1 hd01)
    (nodup_append_of_disj hn2 hn3 hd23) hd_left_right

private lemma witnessData_valid : witnessData.all checkWitnessEntry = true := by
  let w0 := witnessData.take 33
  let w1 := (witnessData.drop 33).take 33
  let w2 := (witnessData.drop 66).take 33
  let w3 := witnessData.drop 99
  have hsplit : witnessData = (w0 ++ w1) ++ (w2 ++ w3) := by
    have h1 : (witnessData.drop 66).take 33 ++ witnessData.drop 99 = witnessData.drop 66 := by
      have : witnessData.drop 99 = (witnessData.drop 66).drop 33 := by simp [List.drop_drop]
      rw [this, List.take_append_drop]
    have h2 : (witnessData.drop 33).take 33 ++ witnessData.drop 66 = witnessData.drop 33 := by
      have : witnessData.drop 66 = (witnessData.drop 33).drop 33 := by simp [List.drop_drop]
      rw [this, List.take_append_drop]
    rw [h1, List.append_assoc, h2, List.take_append_drop]
  have h0 : w0.all checkWitnessEntry = true := by decide
  have h1 : w1.all checkWitnessEntry = true := by decide
  have h2 : w2.all checkWitnessEntry = true := by decide
  have h3 : w3.all checkWitnessEntry = true := by decide
  rw [hsplit, List.all_append, List.all_append, List.all_append, h0, h1, h2, h3]
  rfl

private lemma witness_of_entry {t : Table10} {cyc : List (Fin 6)} {extra : List (Fin 6 × Fin 6)}
    (hvalid : checkWitnessEntry (t, cyc, extra) = true) :
    ∃ (E : Finset (Sym2 (Fin 6))) (cycE : Fin 6 ≃ Fin 6),
      IsSimpleEdgeSet E ∧ IsHamiltonianCycle E cycE ∧ E.card = 9 ∧
      ∀ e₁ ∈ E, ∀ e₂ ∈ E, s(e₁, e₂) ∉ tableToFinset t := by
  simp only [checkWitnessEntry, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, Bool.not_eq_true'] at hvalid
  rcases hvalid with ⟨⟨⟨⟨⟨hclen, hcnd⟩, helen⟩, hend⟩, hsimp⟩, hplane⟩
  rcases cyc with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hclen
  let edges := witnessEdgeList [v0, v1, v2, v3, v4, v5] extra
  let cycFn : Fin 6 → Fin 6 := fun i =>
    match i with
    | ⟨0, _⟩ => v0
    | ⟨1, _⟩ => v1
    | ⟨2, _⟩ => v2
    | ⟨3, _⟩ => v3
    | ⟨4, _⟩ => v4
    | ⟨5, _⟩ => v5
  have hcyc_inj : Function.Injective cycFn := by
    intro i j hij
    have hi : cycFn i = [v0, v1, v2, v3, v4, v5][i.1]'(by simp) := by fin_cases i <;> rfl
    have hj : cycFn j = [v0, v1, v2, v3, v4, v5][j.1]'(by simp) := by fin_cases j <;> rfl
    rw [hi, hj] at hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hcnd).mp hij)
  let cycE : Fin 6 ≃ Fin 6 := Equiv.ofBijective cycFn (Finite.injective_iff_bijective.mp hcyc_inj)
  refine ⟨edges.toFinset, cycE, ?_, ?_, ?_, ?_⟩
  · intro e he
    rw [List.mem_toFinset] at he
    have := hsimp e he
    simpa [Bool.eq_false_iff] using this
  · refine ⟨by decide, fun i => ?_⟩
    rw [List.mem_toFinset]
    fin_cases i <;> simp [edges, witnessEdgeList, cycE, cycFn, cycNext]
  · rw [List.toFinset_card_of_nodup hend]; exact helen
  · intro e₁ he₁ e₂ he₂ hcr
    rw [List.mem_toFinset] at he₁ he₂
    rw [tableToFinset, List.mem_toFinset, tablePairsList_eq_map, List.mem_map] at hcr
    rcases hcr with ⟨q, hq, heq⟩
    have hdisj := hplane q hq
    rcases q with ⟨a, b, c, d⟩
    dsimp only at heq hdisj
    have hkc : checkPairDisjointFromEdges edges a b c d (quadCode t (a, b, c, d)) = true := hdisj
    generalize hc : quadCode t (a, b, c, d) = c0 at heq hkc
    fin_cases c0
    · simp only [crossPairOfCode] at heq
      simp only [checkPairDisjointFromEdges, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at hkc
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hkc with h | h <;> contradiction
    · simp only [crossPairOfCode] at heq
      simp only [checkPairDisjointFromEdges, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at hkc
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hkc with h | h <;> contradiction
    · simp only [crossPairOfCode] at heq
      simp only [checkPairDisjointFromEdges, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at hkc
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hkc with h | h <;> contradiction

/-- Auxiliary 4: Complete six-vertex normalized table enumeration (exact count `132`) and
    crossing-free 9-edge Hamiltonian witness for every table (§5). -/
theorem six_vertex_normalized_tables_witness :
    ∃ tables : Finset (Finset (Sym2 (Sym2 (Fin 6)))),
      tables.card = 132 ∧
      (∀ X, X ∈ tables ↔ IsNormalizedLocallyTwisted6 X) ∧
      ∀ X ∈ tables, ∃ (E : Finset (Sym2 (Fin 6))) (cyc : Fin 6 ≃ Fin 6),
        IsSimpleEdgeSet E ∧ IsHamiltonianCycle E cyc ∧ E.card = 9 ∧
        ∀ e₁ ∈ E, ∀ e₂ ∈ E, s(e₁, e₂) ∉ X := by
  let tables : Finset (Finset (Sym2 (Sym2 (Fin 6)))) := (enumTables.map tableToFinset).toFinset
  refine ⟨tables, ?_, ?_, ?_⟩
  · have hnd : (enumTables.map tableToFinset).Nodup :=
      enumTables_nodup.map tableToFinset_injective
    rw [List.toFinset_card_of_nodup hnd, List.length_map, enumTables_length]
  · intro X
    simp only [tables, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact enumTables_sound t ht
    · intro hX
      exact enumTables_complete hX
  · intro X hX
    simp only [tables, List.mem_toFinset, List.mem_map] at hX
    rcases hX with ⟨t, ht, rfl⟩
    rw [← witnessData_matches_enum, List.mem_map] at ht
    rcases ht with ⟨⟨t', cyc, extra⟩, hmem, rfl⟩
    have hval := List.all_eq_true.mp witnessData_valid (t', cyc, extra) hmem
    exact witness_of_entry hval

/-- Core 3a: Unconditional five-vertex corollary for `n = 5` and `n = 6`. -/
theorem five_vertex_corollary_five_and_six (n : ℕ) (hn : n = 5 ∨ n = 6)
    (C : CrossSystem n) (hC : LocallyTwisted5 C) :
    ∃ (E : Finset (Sym2 (Fin n))) (cyc : Fin n ≃ Fin n),
      IsPlaneEdgeSet C E ∧ IsHamiltonianCycle E cyc ∧ E.card + 3 = 2 * n := by
  rcases hn with rfl | rfl
  · -- Case n = 5: use the single T_5 embedding and the seven pairwise noncrossing edges
    -- {01, 02, 03, 13, 14, 24, 34}, which contain the 5-cycle 0-2-4-1-3-0.
    -- The two remaining edges 01 and 34 alternate along this cycle, so the set is
    -- a plane Hamiltonian witness and not a polygon triangulation.
    obtain ⟨f, _, hftw⟩ := hC Finset.univ (by decide)
    let π : Fin 5 ≃ Fin 5 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective)
    let E0 : Finset (Sym2 (Fin 5)) :=
      {s(0, 1), s(0, 2), s(0, 3), s(1, 3), s(1, 4), s(2, 4), s(3, 4)}
    let E : Finset (Sym2 (Fin 5)) := E0.image (Sym2.map π)
    let c0Fn : Fin 5 → Fin 5 := fun i =>
      match i with
      | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 3
    have hc0_inj : Function.Injective c0Fn := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [c0Fn]
    let cyc0 : Fin 5 ≃ Fin 5 := Equiv.ofBijective c0Fn (Finite.injective_iff_bijective.mp hc0_inj)
    let cyc : Fin 5 ≃ Fin 5 := cyc0.trans π
    refine ⟨E, cyc, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro e he
        rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
        induction e₀ using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := by
            simp only [E0, Finset.mem_insert, Finset.mem_singleton] at he₀
            rcases he₀ with h | h | h | h | h | h | h <;>
              (intro heq; subst heq; fin_cases u <;> revert h <;> decide)
          intro hd
          exact huv (π.injective (Sym2.mk_isDiag_iff.mp hd))
      · intro e₁ he₁ e₂ he₂ hcr
        rcases Finset.mem_image.mp he₁ with ⟨a₀, ha₀, rfl⟩
        rcases Finset.mem_image.mp he₂ with ⟨b₀, hb₀, rfl⟩
        -- Pull back through π: the only possible crossings on Fin 5 are ad × bc for a < b < c < d,
        -- none of which have both edges in E0!
        have hdisj := C.disjoint hcr
        have hnd := C.nondeg hcr
        induction a₀ using Sym2.ind with
        | _ u₁ u₂ =>
          induction b₀ using Sym2.ind with
          | _ v₁ v₂ =>
            have hne : u₁ ≠ u₂ ∧ u₁ ≠ v₁ ∧ u₁ ≠ v₂ ∧ u₂ ≠ v₁ ∧ u₂ ≠ v₂ ∧ v₁ ≠ v₂ := by
              refine ⟨fun h => hnd.1 (Sym2.mk_isDiag_iff.mpr (congr_arg π h)),
                fun h => hdisj (π u₁) ⟨by simp, by simp [h]⟩,
                fun h => hdisj (π u₁) ⟨by simp, by simp [h]⟩,
                fun h => hdisj (π u₂) ⟨by simp, by simp [h]⟩,
                fun h => hdisj (π u₂) ⟨by simp, by simp [h]⟩,
                fun h => hnd.2 (Sym2.mk_isDiag_iff.mpr (congr_arg π h))⟩
            have hmemE0 : ∀ x y : Fin 5, s(x, y) ∈ E0 ↔
                (s(x, y) = s(0, 1) ∨ s(x, y) = s(0, 2) ∨ s(x, y) = s(0, 3) ∨
                 s(x, y) = s(1, 3) ∨ s(x, y) = s(1, 4) ∨ s(x, y) = s(2, 4) ∨ s(x, y) = s(3, 4)) := by
              intro x y; simp [E0]
            have hno_cross : ∀ x₁ x₂ y₁ y₂ : Fin 5,
                s(x₁, x₂) ∈ E0 → s(y₁, y₂) ∈ E0 →
                x₁ ≠ x₂ → x₁ ≠ y₁ → x₁ ≠ y₂ → x₂ ≠ y₁ → x₂ ≠ y₂ → y₁ ≠ y₂ →
                ∃ a b c d : Fin 5, a < b ∧ b < c ∧ c < d ∧
                  ((s(x₁, x₂) = s(a, b) ∧ s(y₁, y₂) = s(c, d)) ∨
                   (s(x₁, x₂) = s(c, d) ∧ s(y₁, y₂) = s(a, b)) ∨
                   (s(x₁, x₂) = s(a, c) ∧ s(y₁, y₂) = s(b, d)) ∨
                   (s(x₁, x₂) = s(b, d) ∧ s(y₁, y₂) = s(a, c))) := by
              have hb : ((List.finRange 5).all fun x₁ => (List.finRange 5).all fun x₂ =>
                  (List.finRange 5).all fun y₁ => (List.finRange 5).all fun y₂ =>
                    if s(x₁, x₂) ∈ E0 && s(y₁, y₂) ∈ E0 &&
                       x₁ != x₂ && x₁ != y₁ && x₁ != y₂ && x₂ != y₁ && x₂ != y₂ && y₁ != y₂ then
                      (List.finRange 5).any fun a => (List.finRange 5).any fun b =>
                        (List.finRange 5).any fun c => (List.finRange 5).any fun d =>
                          decide (a < b ∧ b < c ∧ c < d ∧
                            ((s(x₁, x₂) = s(a, b) ∧ s(y₁, y₂) = s(c, d)) ∨
                             (s(x₁, x₂) = s(c, d) ∧ s(y₁, y₂) = s(a, b)) ∨
                             (s(x₁, x₂) = s(a, c) ∧ s(y₁, y₂) = s(b, d)) ∨
                             (s(x₁, x₂) = s(b, d) ∧ s(y₁, y₂) = s(a, c))))
                    else true) = true := by decide
              intro x₁ x₂ y₁ y₂ hx hy h1 h2 h3 h4 h5 h6
              simp only [List.all_eq_true] at hb
              have h' := hb x₁ (List.mem_finRange _) x₂ (List.mem_finRange _)
                y₁ (List.mem_finRange _) y₂ (List.mem_finRange _)
              have hc : (s(x₁, x₂) ∈ E0 && s(y₁, y₂) ∈ E0 &&
                  x₁ != x₂ && x₁ != y₁ && x₁ != y₂ && x₂ != y₁ && x₂ != y₂ && y₁ != y₂) = true := by
                simp [hx, hy, h1, h2, h3, h4, h5, h6]
              simp only [hc, ↓reduceIte] at h'
              simp only [List.any_eq_true, decide_eq_true_eq] at h'
              rcases h' with ⟨a, _, b, _, c, _, d, _, h1, h2, h3, h4⟩
              exact ⟨a, b, c, d, h1, h2, h3, h4⟩
            obtain ⟨a, b, c, d, hab, hbc, hcd, hcases⟩ :=
              hno_cross u₁ u₂ v₁ v₂ ha₀ hb₀ hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2
            have htw := hftw a b c d hab hbc hcd
            have map_π : ∀ {p q r s : Fin 5}, s(p, q) = s(r, s) →
                s(f p, f q) = s(f r, f s) := fun h => congr_arg (Sym2.map f) h
            have hcr' : C.crosses s(f u₁, f u₂) s(f v₁, f v₂) := hcr
            rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact htw.2.1 (map_π h1 ▸ map_π h2 ▸ hcr')
            · exact htw.2.1 (map_π h2 ▸ map_π h1 ▸ C.symm hcr')
            · exact htw.2.2 (map_π h1 ▸ map_π h2 ▸ hcr')
            · exact htw.2.2 (map_π h2 ▸ map_π h1 ▸ C.symm hcr')
    · refine ⟨by decide, fun i => ?_⟩
      apply Finset.mem_image.mpr
      refine ⟨s(cyc0 i, cyc0 (cycNext i)), ?_, rfl⟩
      change s(c0Fn i, c0Fn (cycNext i)) ∈ E0
      fin_cases i <;> decide
    · have hinj : Function.Injective (Sym2.map π) := Sym2.map.injective π.injective
      rw [Finset.card_image_of_injective _ hinj]
      decide
  · -- Case n = 6: normalize {0, 1, 2, 3, 4} to T_5 and apply Auxiliary 4
    obtain ⟨f, hfS, hftw⟩ := hC (Finset.univ.erase (5 : Fin 6)) (by decide)
    let πFn : Fin 6 → Fin 6 := fun i =>
      if h : i.1 < 5 then f ⟨i.1, h⟩ else 5
    have hπ_inj : Function.Injective πFn := by
      intro i j hij
      simp only [πFn] at hij
      by_cases hi : i.1 < 5 <;> by_cases hj : j.1 < 5
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact Fin.ext (congr_arg (Fin.val : Fin 5 → ℕ) (f.injective hij))
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact absurd hij (Finset.mem_erase.mp (hfS ⟨i.1, hi⟩)).1
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact absurd hij.symm (Finset.mem_erase.mp (hfS ⟨j.1, hj⟩)).1
      · exact Fin.ext (by omega)
    let π : Fin 6 ≃ Fin 6 := Equiv.ofBijective πFn (Finite.injective_iff_bijective.mp hπ_inj)
    let C' : CrossSystem 6 :=
      { crosses := fun e₁ e₂ => C.crosses (e₁.map π) (e₂.map π)
        symm := fun h => C.symm h
        disjoint := fun h v ⟨h1, h2⟩ =>
          C.disjoint h (π v) ⟨Sym2.mem_map.mpr ⟨v, h1, rfl⟩, Sym2.mem_map.mpr ⟨v, h2, rfl⟩⟩
        nondeg := fun {e₁ e₂} h =>
          ⟨fun hd => (C.nondeg h).1 (by
              induction e₁ using Sym2.ind with
              | _ a b => exact Sym2.mk_isDiag_iff.mpr (congr_arg π (Sym2.mk_isDiag_iff.mp hd))),
           fun hd => (C.nondeg h).2 (by
              induction e₂ using Sym2.ind with
              | _ a b => exact Sym2.mk_isDiag_iff.mpr (congr_arg π (Sym2.mk_isDiag_iff.mp hd)))⟩ }
    have hC'_tw : LocallyTwisted5 C' := by
      intro S hScard
      obtain ⟨g, hgS, hgtw⟩ := hC (S.image π)
        (by rw [Finset.card_image_of_injective _ π.injective]; exact hScard)
      refine ⟨g.trans π.symm.toEmbedding, ?_, ?_⟩
      · intro i
        have := hgS i
        rcases Finset.mem_image.mp this with ⟨u, hu, heq⟩
        simpa [← heq] using hu
      · intro a b c d hab hbc hcd
        have h := hgtw a b c d hab hbc hcd
        simpa [C', IsTwisted4On] using h
    have hC'_norm : ∀ a b c d : Fin 6, a < b → b < c → c < d → d.1 < 5 → IsTwisted4On C' a b c d := by
      intro a b c d hab hbc hcd hd5
      have ha5 : a.1 < 5 := lt_trans (lt_trans hab hbc) (lt_trans hcd hd5)
      have hb5 : b.1 < 5 := lt_trans hbc (lt_trans hcd hd5)
      have hc5 : c.1 < 5 := lt_trans hcd hd5
      have h := hftw ⟨a.1, ha5⟩ ⟨b.1, hb5⟩ ⟨c.1, hc5⟩ ⟨d.1, hd5⟩ hab hbc hcd
      simpa [C', IsTwisted4On, π, πFn, ha5, hb5, hc5, hd5] using h
    classical
    let allPairs : Finset (Sym2 (Sym2 (Fin 6))) :=
      (all15Quads.flatMap fun q => (List.finRange 3).map fun c =>
        crossPairOfCode q.1 q.2.1 q.2.2.1 q.2.2.2 c).toFinset
    let X : Finset (Sym2 (Sym2 (Fin 6))) :=
      allPairs.filter (fun pr => ∃ e₁ e₂, pr = s(e₁, e₂) ∧ C'.crosses e₁ e₂)
    have hX_iff : ∀ e₁ e₂ : Sym2 (Fin 6), C'.crosses e₁ e₂ ↔ s(e₁, e₂) ∈ X := by
      intro e₁ e₂
      simp only [X, Finset.mem_filter]
      constructor
      · intro h
        refine ⟨?_, e₁, e₂, rfl, h⟩
        induction e₁ using Sym2.ind with
        | _ x w =>
          induction e₂ using Sym2.ind with
          | _ y z =>
            have hdisj := C'.disjoint h
            have hnd := C'.nondeg h
            have hxw : x ≠ w := fun he => hnd.1 (Sym2.mk_isDiag_iff.mpr he)
            have hyz : y ≠ z := fun he => hnd.2 (Sym2.mk_isDiag_iff.mpr he)
            have hxy : x ≠ y := fun he => hdisj x ⟨by simp, by simp [he]⟩
            have hxz : x ≠ z := fun he => hdisj x ⟨by simp, by simp [he]⟩
            have hyw : y ≠ w := fun he => hdisj y ⟨by simp [he], by simp⟩
            have hzw : z ≠ w := fun he => hdisj z ⟨by simp [he], by simp⟩
            obtain ⟨q, hq, k0, _, _, _, _, _, he0, _, _⟩ :=
              distinct4_to_quad hxy hxz hxw hyz hyw hzw
            rw [he0]
            simp only [allPairs, List.mem_toFinset, List.mem_flatMap, List.mem_map]
            exact ⟨q, hq, k0, List.mem_finRange k0, rfl⟩
      · rintro ⟨_, a, b, heq, h⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h
        · exact C'.symm h
    obtain ⟨tables, _, htab_iff, htab_wit⟩ := six_vertex_normalized_tables_witness
    have hX_in : X ∈ tables := (htab_iff X).mpr ⟨C', hC'_tw, hC'_norm, hX_iff⟩
    obtain ⟨E', cyc', hE'_simp, hE'_ham, hE'_card, hE'_plane⟩ := htab_wit X hX_in
    refine ⟨E'.image (Sym2.map π), cyc'.trans π, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro e he
        rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
        induction e₀ using Sym2.ind with
        | _ u v =>
          intro hd
          exact hE'_simp s(u, v) he₀ (Sym2.mk_isDiag_iff.mpr (π.injective (Sym2.mk_isDiag_iff.mp hd)))
      · intro e₁ he₁ e₂ he₂ hcr
        rcases Finset.mem_image.mp he₁ with ⟨a₀, ha₀, rfl⟩
        rcases Finset.mem_image.mp he₂ with ⟨b₀, hb₀, rfl⟩
        exact hE'_plane a₀ ha₀ b₀ hb₀ ((hX_iff a₀ b₀).mp hcr)
    · refine ⟨by decide, fun i => ?_⟩
      exact Finset.mem_image.mpr ⟨s(cyc' i, cyc' (cycNext i)), hE'_ham.2 i, rfl⟩
    · rw [Finset.card_image_of_injective _ (Sym2.map.injective π.injective), hE'_card]

end GeneralizedTwistedDrawings
