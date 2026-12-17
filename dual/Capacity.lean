import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/- SPDX-License-Identifier: Apache-2.0
   Integer certificates for packing six distinct exponents of sum one.
   Grid size 229. One unit of allocation has mass 1/100000. -/
namespace AdditiveDual

structure Packet where
  a : ℕ
  b : ℕ
  c : ℕ
  m : ℕ

def valid (j : ℕ) (p : Packet) : Bool :=
  decide (j < p.a ∧ p.a < p.b ∧ p.b < p.c ∧ p.c < 92 ∧ p.a+p.b+p.c=113)

def mass : List Packet → ℕ
  | [] => 0
  | p::ps => p.m + mass ps

def unitAt (p : Packet) (i : ℕ) : ℕ :=
  (if p.a = i then p.m else 0) + (if p.b = i then p.m else 0) +
  (if p.c = i then p.m else 0)

def usage (i : ℕ) : List Packet → ℕ
  | [] => 0
  | p::ps => unitAt p i + usage i ps

def fits (j i x : ℕ) : Bool :=
  let d := 2*x*(i+1)
  decide (d*229 ≤ 458*100000+d*(4*j+2*i) ∧
    (d ≤ 100000 ∨ 1000*d*229 ≤ 8*3562*j*100000+1000*d*(8*i)))

def check (j : ℕ) (ps : List Packet) : Bool :=
  ps.all (valid j) && decide (101300 ≤ mass ps) &&
    (List.range 69).all (fun i => fits j i (usage i ps))

end AdditiveDual
