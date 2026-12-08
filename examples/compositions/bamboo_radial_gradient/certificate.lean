import Mathlib
noncomputable section
namespace LeanStaticComposition
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
@[ext] structure O0 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
@[ext] structure O1 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
@[ext] structure O2 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
  c5 : ℝ
  c6 : ℝ
  c7 : ℝ
  c8 : ℝ
  c9 : ℝ
  c10 : ℝ
  c11 : ℝ
  c12 : ℝ
  c13 : ℝ
  c14 : ℝ
  c15 : ℝ
@[ext] structure O3 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
  c5 : ℝ
  c6 : ℝ
  c7 : ℝ
  c8 : ℝ
  c9 : ℝ
  c10 : ℝ
  c11 : ℝ
  c12 : ℝ
  c13 : ℝ
  c14 : ℝ
  c15 : ℝ
  c16 : ℝ
  c17 : ℝ
  c18 : ℝ
  c19 : ℝ
  c20 : ℝ
  c21 : ℝ
@[ext] structure O4 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
  c5 : ℝ
  c6 : ℝ
  c7 : ℝ
  c8 : ℝ
  c9 : ℝ
  c10 : ℝ
  c11 : ℝ
  c12 : ℝ
  c13 : ℝ
  c14 : ℝ
@[ext] structure O5 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
  c5 : ℝ
  c6 : ℝ
  c7 : ℝ
  c8 : ℝ
  c9 : ℝ
  c10 : ℝ
  c11 : ℝ
  c12 : ℝ
  c13 : ℝ
  c14 : ℝ
  c15 : ℝ
  c16 : ℝ
  c17 : ℝ
  c18 : ℝ
  c19 : ℝ
  c20 : ℝ
  c21 : ℝ
  c22 : ℝ
  c23 : ℝ
@[ext] structure O6 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
  c5 : ℝ
  c6 : ℝ
  c7 : ℝ
  c8 : ℝ
  c9 : ℝ
  c10 : ℝ
  c11 : ℝ
  c12 : ℝ
  c13 : ℝ
  c14 : ℝ
  c15 : ℝ
  c16 : ℝ
  c17 : ℝ
  c18 : ℝ
  c19 : ℝ
  c20 : ℝ
  c21 : ℝ
  c22 : ℝ
  c23 : ℝ
  c24 : ℝ
  c25 : ℝ
  c26 : ℝ
  c27 : ℝ
  c28 : ℝ
  c29 : ℝ
  c30 : ℝ
  c31 : ℝ
@[ext] structure O7 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
  c5 : ℝ
def ValidParameters (p : O0) : Prop := (p.c0 ≥ (0 : ℝ)) ∧ (p.c1 ≥ (0 : ℝ)) ∧ (p.c2 ≥ (2 : ℝ)) ∧ (p.c2 ≤ (2 : ℝ)) ∧ (p.c0 > (0 : ℝ)) ∧ (p.c1 > (0 : ℝ)) ∧ (p.c2 = (2 : ℝ))
def ValidO1 (p : O0) (x : O1) : Prop := (x.c0 ≥ (0 : ℝ)) ∧ (x.c1 ≥ (0 : ℝ)) ∧ (x.c2 ≥ (0 : ℝ)) ∧ (x.c3 ≥ (0 : ℝ)) ∧ (x.c4 ≥ (0 : ℝ)) ∧ (x.c1 > x.c0) ∧ (x.c2 > x.c1) ∧ (x.c3 > (0 : ℝ)) ∧ (x.c4 ≥ x.c3)
def ValidO2 (p : O0) (x : O2) : Prop := (x.c0 ≥ (0 : ℝ)) ∧ (x.c1 ≥ (0 : ℝ)) ∧ (x.c2 ≥ (0 : ℝ)) ∧ (x.c3 ≥ (0 : ℝ)) ∧ (x.c4 ≥ (0 : ℝ)) ∧ (x.c5 ≥ (0 : ℝ)) ∧ (x.c6 ≥ (0 : ℝ)) ∧ (x.c7 ≥ (0 : ℝ)) ∧ (x.c8 ≥ (0 : ℝ)) ∧ (x.c9 ≥ (0 : ℝ)) ∧ (x.c10 ≥ (0 : ℝ)) ∧ (x.c11 ≥ (0 : ℝ)) ∧ (x.c12 ≥ (0 : ℝ)) ∧ (x.c13 ≥ (0 : ℝ)) ∧ (x.c14 ≥ (0 : ℝ)) ∧ (x.c15 ≥ (0 : ℝ)) ∧ (x.c1 > x.c0) ∧ (x.c2 > x.c1) ∧ (x.c3 > (0 : ℝ)) ∧ (x.c4 ≥ x.c3) ∧ (x.c5 = (x.c1 - x.c0)) ∧ (x.c6 = (x.c2 - x.c1)) ∧ (x.c7 = (x.c5 + x.c6)) ∧ (x.c5 > (0 : ℝ)) ∧ (x.c6 > (0 : ℝ)) ∧ (x.c7 > (0 : ℝ)) ∧ (x.c8 = (x.c4 - x.c3)) ∧ ((x.c7 * x.c9) = ((x.c6 * x.c3) + (x.c5 * x.c4))) ∧ (((x.c5 * x.c7) * x.c10) = x.c8) ∧ (((x.c6 * x.c7) * x.c11) = x.c8) ∧ (x.c9 = (x.c3 + (x.c10 * (x.c5 ^ (2 : ℕ))))) ∧ (x.c9 = (x.c4 - (x.c11 * (x.c6 ^ (2 : ℕ))))) ∧ ((x.c10 * x.c5) = (x.c11 * x.c6)) ∧ (x.c9 ≥ x.c3) ∧ (x.c9 ≤ x.c4) ∧ (((2 : ℝ) * x.c12) = x.c3) ∧ (((2 : ℝ) * x.c13) = x.c10) ∧ (((2 : ℝ) * x.c14) = x.c4) ∧ (((2 : ℝ) * x.c15) = x.c11)
def ValidO3 (p : O0) (x : O3) : Prop := (x.c0 ≥ (0 : ℝ)) ∧ (x.c1 ≥ (0 : ℝ)) ∧ (x.c2 ≥ (0 : ℝ)) ∧ (x.c3 ≥ (0 : ℝ)) ∧ (x.c4 ≥ (0 : ℝ)) ∧ (x.c5 ≥ (0 : ℝ)) ∧ (x.c6 ≥ (0 : ℝ)) ∧ (x.c7 ≥ (0 : ℝ)) ∧ (x.c8 ≥ (0 : ℝ)) ∧ (x.c9 ≥ (0 : ℝ)) ∧ (x.c10 ≥ (0 : ℝ)) ∧ (x.c11 ≥ (0 : ℝ)) ∧ (x.c12 ≥ (0 : ℝ)) ∧ (x.c13 ≥ (0 : ℝ)) ∧ (x.c14 ≥ (0 : ℝ)) ∧ (x.c15 ≥ (0 : ℝ)) ∧ (x.c16 ≥ (0 : ℝ)) ∧ (x.c17 ≥ (0 : ℝ)) ∧ (x.c18 ≥ (0 : ℝ)) ∧ (x.c19 ≥ (0 : ℝ)) ∧ (x.c20 ≥ (0 : ℝ)) ∧ (x.c21 ≥ (0 : ℝ)) ∧ (x.c1 > x.c0) ∧ (x.c2 > x.c1) ∧ (x.c3 > (0 : ℝ)) ∧ (x.c4 ≥ x.c3) ∧ (x.c5 = (x.c1 - x.c0)) ∧ (x.c6 = (x.c2 - x.c1)) ∧ (x.c7 = (x.c5 + x.c6)) ∧ (x.c5 > (0 : ℝ)) ∧ (x.c6 > (0 : ℝ)) ∧ (x.c7 > (0 : ℝ)) ∧ (x.c8 = (x.c4 - x.c3)) ∧ ((x.c7 * x.c9) = ((x.c6 * x.c3) + (x.c5 * x.c4))) ∧ (((x.c5 * x.c7) * x.c10) = x.c8) ∧ (((x.c6 * x.c7) * x.c11) = x.c8) ∧ (x.c9 = (x.c3 + (x.c10 * (x.c5 ^ (2 : ℕ))))) ∧ (x.c9 = (x.c4 - (x.c11 * (x.c6 ^ (2 : ℕ))))) ∧ ((x.c10 * x.c5) = (x.c11 * x.c6)) ∧ (x.c9 ≥ x.c3) ∧ (x.c9 ≤ x.c4) ∧ (((2 : ℝ) * x.c12) = x.c3) ∧ (((2 : ℝ) * x.c13) = x.c10) ∧ (((2 : ℝ) * x.c14) = x.c4) ∧ (((2 : ℝ) * x.c15) = x.c11) ∧ (((12 : ℝ) * x.c16) = ((((6 : ℝ) * x.c3) * ((x.c1 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ)))) + (x.c10 * ((((4 : ℝ) * x.c0) * (x.c5 ^ (3 : ℕ))) + ((3 : ℝ) * (x.c5 ^ (4 : ℕ))))))) ∧ (((12 : ℝ) * x.c17) = ((((6 : ℝ) * x.c4) * ((x.c2 ^ (2 : ℕ)) - (x.c1 ^ (2 : ℕ)))) - (x.c11 * ((((4 : ℝ) * x.c2) * (x.c6 ^ (3 : ℕ))) - ((3 : ℝ) * (x.c6 ^ (4 : ℕ))))))) ∧ (((60 : ℝ) * x.c18) = ((((15 : ℝ) * x.c3) * ((x.c1 ^ (4 : ℕ)) - (x.c0 ^ (4 : ℕ)))) + (x.c10 * ((((((20 : ℝ) * (x.c0 ^ (3 : ℕ))) * (x.c5 ^ (3 : ℕ))) + (((45 : ℝ) * (x.c0 ^ (2 : ℕ))) * (x.c5 ^ (4 : ℕ)))) + (((36 : ℝ) * x.c0) * (x.c5 ^ (5 : ℕ)))) + ((10 : ℝ) * (x.c5 ^ (6 : ℕ))))))) ∧ (((60 : ℝ) * x.c19) = ((((15 : ℝ) * x.c4) * ((x.c2 ^ (4 : ℕ)) - (x.c1 ^ (4 : ℕ)))) - (x.c11 * ((((((20 : ℝ) * (x.c2 ^ (3 : ℕ))) * (x.c6 ^ (3 : ℕ))) - (((45 : ℝ) * (x.c2 ^ (2 : ℕ))) * (x.c6 ^ (4 : ℕ)))) + (((36 : ℝ) * x.c2) * (x.c6 ^ (5 : ℕ)))) - ((10 : ℝ) * (x.c6 ^ (6 : ℕ))))))) ∧ (((2 : ℝ) * x.c20) = x.c18) ∧ (((2 : ℝ) * x.c21) = x.c19) ∧ (x.c16 > (0 : ℝ)) ∧ (x.c17 > (0 : ℝ)) ∧ (x.c18 > (0 : ℝ)) ∧ (x.c19 > (0 : ℝ))
def ValidO4 (p : O0) (x : O4) : Prop := (x.c0 ≥ (0 : ℝ)) ∧ (x.c1 ≥ (0 : ℝ)) ∧ (x.c2 ≥ (0 : ℝ)) ∧ (x.c3 ≥ (0 : ℝ)) ∧ (x.c4 ≥ (0 : ℝ)) ∧ (x.c5 ≥ (0 : ℝ)) ∧ (x.c6 ≥ (0 : ℝ)) ∧ (x.c7 ≥ (0 : ℝ)) ∧ (x.c8 ≥ (0 : ℝ)) ∧ (x.c11 ≥ (0 : ℝ)) ∧ (x.c12 ≥ (0 : ℝ)) ∧ (x.c13 ≥ (0 : ℝ)) ∧ (x.c14 ≥ (0 : ℝ)) ∧ (x.c1 > x.c0) ∧ (x.c2 > x.c1) ∧ (x.c3 > (0 : ℝ)) ∧ (x.c4 ≥ x.c3) ∧ (x.c5 = (x.c1 - x.c0)) ∧ (x.c6 = (x.c2 - x.c1)) ∧ (x.c7 = (x.c5 + x.c6)) ∧ (x.c5 > (0 : ℝ)) ∧ (x.c6 > (0 : ℝ)) ∧ (x.c7 > (0 : ℝ)) ∧ (x.c8 = (x.c4 - x.c3)) ∧ (((12 : ℝ) * x.c9) = ((((((4 : ℝ) * x.c0) * (x.c5 ^ (2 : ℕ))) + ((3 : ℝ) * (x.c5 ^ (3 : ℕ)))) - (((4 : ℝ) * x.c2) * (x.c6 ^ (2 : ℕ)))) + ((3 : ℝ) * (x.c6 ^ (3 : ℕ))))) ∧ (((60 : ℝ) * x.c10) = ((((((((((20 : ℝ) * (x.c0 ^ (3 : ℕ))) * (x.c5 ^ (2 : ℕ))) + (((45 : ℝ) * (x.c0 ^ (2 : ℕ))) * (x.c5 ^ (3 : ℕ)))) + (((36 : ℝ) * x.c0) * (x.c5 ^ (4 : ℕ)))) + ((10 : ℝ) * (x.c5 ^ (5 : ℕ)))) - (((20 : ℝ) * (x.c2 ^ (3 : ℕ))) * (x.c6 ^ (2 : ℕ)))) + (((45 : ℝ) * (x.c2 ^ (2 : ℕ))) * (x.c6 ^ (3 : ℕ)))) - (((36 : ℝ) * x.c2) * (x.c6 ^ (4 : ℕ)))) + ((10 : ℝ) * (x.c6 ^ (5 : ℕ))))) ∧ ((((2 : ℝ) * x.c7) * x.c11) = ((x.c7 * ((x.c3 * ((x.c1 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ)))) + (x.c4 * ((x.c2 ^ (2 : ℕ)) - (x.c1 ^ (2 : ℕ)))))) + (((2 : ℝ) * x.c8) * x.c9))) ∧ ((((4 : ℝ) * x.c7) * x.c12) = ((x.c7 * ((x.c3 * ((x.c1 ^ (4 : ℕ)) - (x.c0 ^ (4 : ℕ)))) + (x.c4 * ((x.c2 ^ (4 : ℕ)) - (x.c1 ^ (4 : ℕ)))))) + (((4 : ℝ) * x.c8) * x.c10))) ∧ (((2 : ℝ) * x.c13) = x.c12) ∧ (x.c14 = ((((((((((20 : ℝ) * (x.c0 ^ (2 : ℕ))) * ((((x.c5 ^ (3 : ℕ)) + (((4 : ℝ) * (x.c5 ^ (2 : ℕ))) * x.c6)) + (((4 : ℝ) * x.c5) * (x.c6 ^ (2 : ℕ)))) + (x.c6 ^ (3 : ℕ)))) + (x.c0 * ((((((22 : ℝ) * (x.c5 ^ (4 : ℕ))) + (((110 : ℝ) * (x.c5 ^ (3 : ℕ))) * x.c6)) + (((160 : ℝ) * (x.c5 ^ (2 : ℕ))) * (x.c6 ^ (2 : ℕ)))) + (((90 : ℝ) * x.c5) * (x.c6 ^ (3 : ℕ)))) + ((18 : ℝ) * (x.c6 ^ (4 : ℕ)))))) + ((5 : ℝ) * (x.c5 ^ (5 : ℕ)))) + (((30 : ℝ) * (x.c5 ^ (4 : ℕ))) * x.c6)) + (((55 : ℝ) * (x.c5 ^ (3 : ℕ))) * (x.c6 ^ (2 : ℕ)))) + (((45 : ℝ) * (x.c5 ^ (2 : ℕ))) * (x.c6 ^ (3 : ℕ)))) + (((18 : ℝ) * x.c5) * (x.c6 ^ (4 : ℕ)))) + ((3 : ℝ) * (x.c6 ^ (5 : ℕ))))) ∧ ((((60 : ℝ) * x.c7) * (((2 : ℝ) * x.c12) - (((x.c2 ^ (2 : ℕ)) + (x.c0 ^ (2 : ℕ))) * x.c11))) = (x.c8 * x.c14)) ∧ (x.c14 > (0 : ℝ)) ∧ (x.c11 > (0 : ℝ)) ∧ (x.c12 > (0 : ℝ)) ∧ (((2 : ℝ) * x.c11) ≥ (x.c3 * ((x.c2 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ))))) ∧ (((4 : ℝ) * x.c12) ≥ (x.c3 * ((x.c2 ^ (4 : ℕ)) - (x.c0 ^ (4 : ℕ))))) ∧ (((2 : ℝ) * x.c12) ≥ (((x.c2 ^ (2 : ℕ)) + (x.c0 ^ (2 : ℕ))) * x.c11))
def ValidO5 (p : O0) (x : O5) : Prop := (x.c0 ≥ (0 : ℝ)) ∧ (x.c1 ≥ (0 : ℝ)) ∧ (x.c2 ≥ (0 : ℝ)) ∧ (x.c3 ≥ (0 : ℝ)) ∧ (x.c4 ≥ (0 : ℝ)) ∧ (x.c5 ≥ (0 : ℝ)) ∧ (x.c6 ≥ (0 : ℝ)) ∧ (x.c7 ≥ (0 : ℝ)) ∧ (x.c8 ≥ (0 : ℝ)) ∧ (x.c11 ≥ (0 : ℝ)) ∧ (x.c12 ≥ (0 : ℝ)) ∧ (x.c13 ≥ (0 : ℝ)) ∧ (x.c14 ≥ (0 : ℝ)) ∧ (x.c15 ≥ (0 : ℝ)) ∧ (x.c16 ≥ (0 : ℝ)) ∧ (x.c17 ≥ (0 : ℝ)) ∧ (x.c18 ≥ (0 : ℝ)) ∧ (x.c19 ≥ (0 : ℝ)) ∧ (x.c20 ≥ (0 : ℝ)) ∧ (x.c21 ≥ (0 : ℝ)) ∧ (x.c21 ≤ (0 : ℝ)) ∧ (x.c22 ≥ (0 : ℝ)) ∧ (x.c23 ≥ (0 : ℝ)) ∧ (x.c1 > x.c0) ∧ (x.c2 > x.c1) ∧ (x.c3 > (0 : ℝ)) ∧ (x.c4 ≥ x.c3) ∧ (x.c5 = (x.c1 - x.c0)) ∧ (x.c6 = (x.c2 - x.c1)) ∧ (x.c7 = (x.c5 + x.c6)) ∧ (x.c5 > (0 : ℝ)) ∧ (x.c6 > (0 : ℝ)) ∧ (x.c7 > (0 : ℝ)) ∧ (x.c8 = (x.c4 - x.c3)) ∧ (((12 : ℝ) * x.c9) = ((((((4 : ℝ) * x.c0) * (x.c5 ^ (2 : ℕ))) + ((3 : ℝ) * (x.c5 ^ (3 : ℕ)))) - (((4 : ℝ) * x.c2) * (x.c6 ^ (2 : ℕ)))) + ((3 : ℝ) * (x.c6 ^ (3 : ℕ))))) ∧ (((60 : ℝ) * x.c10) = ((((((((((20 : ℝ) * (x.c0 ^ (3 : ℕ))) * (x.c5 ^ (2 : ℕ))) + (((45 : ℝ) * (x.c0 ^ (2 : ℕ))) * (x.c5 ^ (3 : ℕ)))) + (((36 : ℝ) * x.c0) * (x.c5 ^ (4 : ℕ)))) + ((10 : ℝ) * (x.c5 ^ (5 : ℕ)))) - (((20 : ℝ) * (x.c2 ^ (3 : ℕ))) * (x.c6 ^ (2 : ℕ)))) + (((45 : ℝ) * (x.c2 ^ (2 : ℕ))) * (x.c6 ^ (3 : ℕ)))) - (((36 : ℝ) * x.c2) * (x.c6 ^ (4 : ℕ)))) + ((10 : ℝ) * (x.c6 ^ (5 : ℕ))))) ∧ ((((2 : ℝ) * x.c7) * x.c11) = ((x.c7 * ((x.c3 * ((x.c1 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ)))) + (x.c4 * ((x.c2 ^ (2 : ℕ)) - (x.c1 ^ (2 : ℕ)))))) + (((2 : ℝ) * x.c8) * x.c9))) ∧ ((((4 : ℝ) * x.c7) * x.c12) = ((x.c7 * ((x.c3 * ((x.c1 ^ (4 : ℕ)) - (x.c0 ^ (4 : ℕ)))) + (x.c4 * ((x.c2 ^ (4 : ℕ)) - (x.c1 ^ (4 : ℕ)))))) + (((4 : ℝ) * x.c8) * x.c10))) ∧ (((2 : ℝ) * x.c13) = x.c12) ∧ (x.c14 = ((((((((((20 : ℝ) * (x.c0 ^ (2 : ℕ))) * ((((x.c5 ^ (3 : ℕ)) + (((4 : ℝ) * (x.c5 ^ (2 : ℕ))) * x.c6)) + (((4 : ℝ) * x.c5) * (x.c6 ^ (2 : ℕ)))) + (x.c6 ^ (3 : ℕ)))) + (x.c0 * ((((((22 : ℝ) * (x.c5 ^ (4 : ℕ))) + (((110 : ℝ) * (x.c5 ^ (3 : ℕ))) * x.c6)) + (((160 : ℝ) * (x.c5 ^ (2 : ℕ))) * (x.c6 ^ (2 : ℕ)))) + (((90 : ℝ) * x.c5) * (x.c6 ^ (3 : ℕ)))) + ((18 : ℝ) * (x.c6 ^ (4 : ℕ)))))) + ((5 : ℝ) * (x.c5 ^ (5 : ℕ)))) + (((30 : ℝ) * (x.c5 ^ (4 : ℕ))) * x.c6)) + (((55 : ℝ) * (x.c5 ^ (3 : ℕ))) * (x.c6 ^ (2 : ℕ)))) + (((45 : ℝ) * (x.c5 ^ (2 : ℕ))) * (x.c6 ^ (3 : ℕ)))) + (((18 : ℝ) * x.c5) * (x.c6 ^ (4 : ℕ)))) + ((3 : ℝ) * (x.c6 ^ (5 : ℕ))))) ∧ ((((60 : ℝ) * x.c7) * (((2 : ℝ) * x.c12) - (((x.c2 ^ (2 : ℕ)) + (x.c0 ^ (2 : ℕ))) * x.c11))) = (x.c8 * x.c14)) ∧ (x.c14 > (0 : ℝ)) ∧ (x.c11 > (0 : ℝ)) ∧ (x.c12 > (0 : ℝ)) ∧ (((2 : ℝ) * x.c11) ≥ (x.c3 * ((x.c2 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ))))) ∧ (((4 : ℝ) * x.c12) ≥ (x.c3 * ((x.c2 ^ (4 : ℕ)) - (x.c0 ^ (4 : ℕ))))) ∧ (x.c15 = ((x.c2 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ)))) ∧ (x.c16 = ((x.c2 ^ (4 : ℕ)) - (x.c0 ^ (4 : ℕ)))) ∧ (x.c17 = ((x.c2 ^ (2 : ℕ)) + (x.c0 ^ (2 : ℕ)))) ∧ (x.c16 = (x.c15 * x.c17)) ∧ (x.c15 > (0 : ℝ)) ∧ (x.c16 > (0 : ℝ)) ∧ (x.c17 > (0 : ℝ)) ∧ ((x.c18 * x.c15) = ((2 : ℝ) * x.c11)) ∧ (x.c18 ≥ x.c3) ∧ (x.c18 ≤ x.c4) ∧ (((4 : ℝ) * x.c19) = x.c16) ∧ (x.c19 > (0 : ℝ)) ∧ (x.c20 = ((2 : ℝ) * x.c11)) ∧ (x.c20 = (x.c18 * x.c15)) ∧ (x.c21 = (0 : ℝ)) ∧ (x.c22 = (x.c18 * x.c19)) ∧ (((2 : ℝ) * x.c22) = (x.c17 * x.c11)) ∧ (x.c22 > (0 : ℝ)) ∧ (((2 : ℝ) * x.c23) = x.c22) ∧ (x.c12 ≥ x.c22) ∧ (x.c13 ≥ x.c23)
def ValidO6 (p : O0) (x : O6) : Prop := (x.c0 ≥ (0 : ℝ)) ∧ (x.c1 ≥ (0 : ℝ)) ∧ (x.c2 ≥ (0 : ℝ)) ∧ (x.c3 ≥ (0 : ℝ)) ∧ (x.c4 ≥ (0 : ℝ)) ∧ (x.c5 ≥ (0 : ℝ)) ∧ (x.c6 ≥ (0 : ℝ)) ∧ (x.c7 ≥ (0 : ℝ)) ∧ (x.c8 ≥ (0 : ℝ)) ∧ (x.c11 ≥ (0 : ℝ)) ∧ (x.c12 ≥ (0 : ℝ)) ∧ (x.c13 ≥ (0 : ℝ)) ∧ (x.c14 ≥ (0 : ℝ)) ∧ (x.c15 ≥ (0 : ℝ)) ∧ (x.c16 ≥ (0 : ℝ)) ∧ (x.c17 ≥ (0 : ℝ)) ∧ (x.c18 ≥ (0 : ℝ)) ∧ (x.c19 ≥ (0 : ℝ)) ∧ (x.c20 ≥ (0 : ℝ)) ∧ (x.c21 ≥ (0 : ℝ)) ∧ (x.c21 ≤ (0 : ℝ)) ∧ (x.c22 ≥ (0 : ℝ)) ∧ (x.c23 ≥ (0 : ℝ)) ∧ (x.c24 ≥ (0 : ℝ)) ∧ (x.c25 ≥ (0 : ℝ)) ∧ (x.c26 ≥ (0 : ℝ)) ∧ (x.c27 ≥ (0 : ℝ)) ∧ (x.c28 ≥ (0 : ℝ)) ∧ (x.c29 ≥ (0 : ℝ)) ∧ (x.c30 ≥ (0 : ℝ)) ∧ (x.c31 ≥ (1 : ℝ)) ∧ (x.c1 > x.c0) ∧ (x.c2 > x.c1) ∧ (x.c3 > (0 : ℝ)) ∧ (x.c4 ≥ x.c3) ∧ (x.c5 = (x.c1 - x.c0)) ∧ (x.c6 = (x.c2 - x.c1)) ∧ (x.c7 = (x.c5 + x.c6)) ∧ (x.c5 > (0 : ℝ)) ∧ (x.c6 > (0 : ℝ)) ∧ (x.c7 > (0 : ℝ)) ∧ (x.c8 = (x.c4 - x.c3)) ∧ (((12 : ℝ) * x.c9) = ((((((4 : ℝ) * x.c0) * (x.c5 ^ (2 : ℕ))) + ((3 : ℝ) * (x.c5 ^ (3 : ℕ)))) - (((4 : ℝ) * x.c2) * (x.c6 ^ (2 : ℕ)))) + ((3 : ℝ) * (x.c6 ^ (3 : ℕ))))) ∧ (((60 : ℝ) * x.c10) = ((((((((((20 : ℝ) * (x.c0 ^ (3 : ℕ))) * (x.c5 ^ (2 : ℕ))) + (((45 : ℝ) * (x.c0 ^ (2 : ℕ))) * (x.c5 ^ (3 : ℕ)))) + (((36 : ℝ) * x.c0) * (x.c5 ^ (4 : ℕ)))) + ((10 : ℝ) * (x.c5 ^ (5 : ℕ)))) - (((20 : ℝ) * (x.c2 ^ (3 : ℕ))) * (x.c6 ^ (2 : ℕ)))) + (((45 : ℝ) * (x.c2 ^ (2 : ℕ))) * (x.c6 ^ (3 : ℕ)))) - (((36 : ℝ) * x.c2) * (x.c6 ^ (4 : ℕ)))) + ((10 : ℝ) * (x.c6 ^ (5 : ℕ))))) ∧ ((((2 : ℝ) * x.c7) * x.c11) = ((x.c7 * ((x.c3 * ((x.c1 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ)))) + (x.c4 * ((x.c2 ^ (2 : ℕ)) - (x.c1 ^ (2 : ℕ)))))) + (((2 : ℝ) * x.c8) * x.c9))) ∧ ((((4 : ℝ) * x.c7) * x.c12) = ((x.c7 * ((x.c3 * ((x.c1 ^ (4 : ℕ)) - (x.c0 ^ (4 : ℕ)))) + (x.c4 * ((x.c2 ^ (4 : ℕ)) - (x.c1 ^ (4 : ℕ)))))) + (((4 : ℝ) * x.c8) * x.c10))) ∧ (((2 : ℝ) * x.c13) = x.c12) ∧ (x.c14 = ((((((((((20 : ℝ) * (x.c0 ^ (2 : ℕ))) * ((((x.c5 ^ (3 : ℕ)) + (((4 : ℝ) * (x.c5 ^ (2 : ℕ))) * x.c6)) + (((4 : ℝ) * x.c5) * (x.c6 ^ (2 : ℕ)))) + (x.c6 ^ (3 : ℕ)))) + (x.c0 * ((((((22 : ℝ) * (x.c5 ^ (4 : ℕ))) + (((110 : ℝ) * (x.c5 ^ (3 : ℕ))) * x.c6)) + (((160 : ℝ) * (x.c5 ^ (2 : ℕ))) * (x.c6 ^ (2 : ℕ)))) + (((90 : ℝ) * x.c5) * (x.c6 ^ (3 : ℕ)))) + ((18 : ℝ) * (x.c6 ^ (4 : ℕ)))))) + ((5 : ℝ) * (x.c5 ^ (5 : ℕ)))) + (((30 : ℝ) * (x.c5 ^ (4 : ℕ))) * x.c6)) + (((55 : ℝ) * (x.c5 ^ (3 : ℕ))) * (x.c6 ^ (2 : ℕ)))) + (((45 : ℝ) * (x.c5 ^ (2 : ℕ))) * (x.c6 ^ (3 : ℕ)))) + (((18 : ℝ) * x.c5) * (x.c6 ^ (4 : ℕ)))) + ((3 : ℝ) * (x.c6 ^ (5 : ℕ))))) ∧ ((((60 : ℝ) * x.c7) * (((2 : ℝ) * x.c12) - (((x.c2 ^ (2 : ℕ)) + (x.c0 ^ (2 : ℕ))) * x.c11))) = (x.c8 * x.c14)) ∧ (x.c14 > (0 : ℝ)) ∧ (x.c11 > (0 : ℝ)) ∧ (x.c12 > (0 : ℝ)) ∧ (((2 : ℝ) * x.c11) ≥ (x.c3 * ((x.c2 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ))))) ∧ (((4 : ℝ) * x.c12) ≥ (x.c3 * ((x.c2 ^ (4 : ℕ)) - (x.c0 ^ (4 : ℕ))))) ∧ (x.c15 = ((x.c2 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ)))) ∧ (x.c16 = ((x.c2 ^ (4 : ℕ)) - (x.c0 ^ (4 : ℕ)))) ∧ (x.c17 = ((x.c2 ^ (2 : ℕ)) + (x.c0 ^ (2 : ℕ)))) ∧ (x.c16 = (x.c15 * x.c17)) ∧ (x.c15 > (0 : ℝ)) ∧ (x.c16 > (0 : ℝ)) ∧ (x.c17 > (0 : ℝ)) ∧ ((x.c18 * x.c15) = ((2 : ℝ) * x.c11)) ∧ (x.c18 ≥ x.c3) ∧ (x.c18 ≤ x.c4) ∧ (((4 : ℝ) * x.c19) = x.c16) ∧ (x.c19 > (0 : ℝ)) ∧ (x.c20 = ((2 : ℝ) * x.c11)) ∧ (x.c20 = (x.c18 * x.c15)) ∧ (x.c21 = (0 : ℝ)) ∧ (x.c22 = (x.c18 * x.c19)) ∧ (((2 : ℝ) * x.c22) = (x.c17 * x.c11)) ∧ (x.c22 > (0 : ℝ)) ∧ (((2 : ℝ) * x.c23) = x.c22) ∧ (x.c12 ≥ x.c22) ∧ (x.c13 ≥ x.c23) ∧ ((p.c1 * x.c24) = (1 : ℝ)) ∧ (x.c24 > (0 : ℝ)) ∧ ((x.c12 * x.c25) = (x.c24 * (p.c0 ^ (3 : ℕ)))) ∧ ((x.c22 * x.c26) = (x.c24 * (p.c0 ^ (3 : ℕ)))) ∧ (x.c25 > (0 : ℝ)) ∧ (x.c26 > (0 : ℝ)) ∧ (((2 : ℝ) * x.c27) = x.c25) ∧ (((2 : ℝ) * x.c28) = x.c26) ∧ (((p.c0 ^ (3 : ℕ)) * x.c29) = (p.c1 * x.c12)) ∧ (((p.c0 ^ (3 : ℕ)) * x.c30) = (p.c1 * x.c22)) ∧ (x.c29 > (0 : ℝ)) ∧ (x.c30 > (0 : ℝ)) ∧ ((x.c29 * x.c25) = (1 : ℝ)) ∧ ((x.c30 * x.c26) = (1 : ℝ)) ∧ ((x.c31 * x.c22) = x.c12) ∧ ((x.c31 * x.c30) = x.c29) ∧ (x.c29 ≥ x.c30)
def ValidO7 (p : O0) (x : O7) : Prop := (x.c0 ≥ (0 : ℝ)) ∧ (x.c1 ≥ (0 : ℝ)) ∧ (x.c2 ≥ (0 : ℝ)) ∧ (x.c3 ≥ (0 : ℝ)) ∧ (x.c4 ≥ (1 : ℝ)) ∧ (x.c5 ≥ (0 : ℝ)) ∧ (x.c0 > (0 : ℝ)) ∧ (x.c1 > (0 : ℝ)) ∧ (x.c2 > (0 : ℝ)) ∧ (x.c3 > (0 : ℝ)) ∧ (x.c5 > (0 : ℝ)) ∧ (x.c2 = (x.c4 * x.c3)) ∧ (((p.c0 ^ (3 : ℕ)) * x.c5) = (p.c1 * x.c2))
def map_0 (p : O0) (x : O1) : O2 := ⟨x.c0, x.c1, x.c2, x.c3, x.c4, (x.c1 - x.c0), (x.c2 - x.c1), (x.c2 - x.c0), (x.c4 - x.c3), ((((x.c2 - x.c1) * x.c3) + ((x.c1 - x.c0) * x.c4)) / (x.c2 - x.c0)), ((x.c4 - x.c3) / ((x.c1 - x.c0) * (x.c2 - x.c0))), ((x.c4 - x.c3) / ((x.c2 - x.c1) * (x.c2 - x.c0))), (x.c3 / (2 : ℝ)), ((x.c4 - x.c3) / (((2 : ℝ) * (x.c1 - x.c0)) * (x.c2 - x.c0))), (x.c4 / (2 : ℝ)), ((x.c4 - x.c3) / (((2 : ℝ) * (x.c2 - x.c1)) * (x.c2 - x.c0)))⟩
def map_1 (p : O0) (x : O2) : O3 := ⟨x.c0, x.c1, x.c2, x.c3, x.c4, x.c5, x.c6, x.c7, x.c8, x.c9, x.c10, x.c11, x.c12, x.c13, x.c14, x.c15, ((x.c3 * ((x.c0 * x.c5) + ((x.c5 ^ (2 : ℕ)) / (2 : ℝ)))) + (x.c10 * (((x.c0 * (x.c5 ^ (3 : ℕ))) / (3 : ℝ)) + ((x.c5 ^ (4 : ℕ)) / (4 : ℝ))))), ((x.c9 * ((x.c1 * x.c6) + ((x.c6 ^ (2 : ℕ)) / (2 : ℝ)))) + (x.c11 * (((((2 : ℝ) * x.c1) * (x.c6 ^ (3 : ℕ))) / (3 : ℝ)) + (((5 : ℝ) * (x.c6 ^ (4 : ℕ))) / (12 : ℝ))))), ((x.c3 * (((((x.c0 ^ (3 : ℕ)) * x.c5) + ((((3 : ℝ) * (x.c0 ^ (2 : ℕ))) * (x.c5 ^ (2 : ℕ))) / (2 : ℝ))) + (x.c0 * (x.c5 ^ (3 : ℕ)))) + ((x.c5 ^ (4 : ℕ)) / (4 : ℝ)))) + (x.c10 * ((((((x.c0 ^ (3 : ℕ)) * (x.c5 ^ (3 : ℕ))) / (3 : ℝ)) + ((((3 : ℝ) * (x.c0 ^ (2 : ℕ))) * (x.c5 ^ (4 : ℕ))) / (4 : ℝ))) + ((((3 : ℝ) * x.c0) * (x.c5 ^ (5 : ℕ))) / (5 : ℝ))) + ((x.c5 ^ (6 : ℕ)) / (6 : ℝ))))), ((x.c9 * (((((x.c1 ^ (3 : ℕ)) * x.c6) + ((((3 : ℝ) * (x.c1 ^ (2 : ℕ))) * (x.c6 ^ (2 : ℕ))) / (2 : ℝ))) + (x.c1 * (x.c6 ^ (3 : ℕ)))) + ((x.c6 ^ (4 : ℕ)) / (4 : ℝ)))) + (x.c11 * (((((((2 : ℝ) * (x.c1 ^ (3 : ℕ))) * (x.c6 ^ (3 : ℕ))) / (3 : ℝ)) + ((((5 : ℝ) * (x.c1 ^ (2 : ℕ))) * (x.c6 ^ (4 : ℕ))) / (4 : ℝ))) + ((((9 : ℝ) * x.c1) * (x.c6 ^ (5 : ℕ))) / (10 : ℝ))) + (((7 : ℝ) * (x.c6 ^ (6 : ℕ))) / (30 : ℝ))))), ((x.c12 * (((((x.c0 ^ (3 : ℕ)) * x.c5) + ((((3 : ℝ) * (x.c0 ^ (2 : ℕ))) * (x.c5 ^ (2 : ℕ))) / (2 : ℝ))) + (x.c0 * (x.c5 ^ (3 : ℕ)))) + ((x.c5 ^ (4 : ℕ)) / (4 : ℝ)))) + (x.c13 * ((((((x.c0 ^ (3 : ℕ)) * (x.c5 ^ (3 : ℕ))) / (3 : ℝ)) + ((((3 : ℝ) * (x.c0 ^ (2 : ℕ))) * (x.c5 ^ (4 : ℕ))) / (4 : ℝ))) + ((((3 : ℝ) * x.c0) * (x.c5 ^ (5 : ℕ))) / (5 : ℝ))) + ((x.c5 ^ (6 : ℕ)) / (6 : ℝ))))), (((x.c14 - (x.c15 * (x.c6 ^ (2 : ℕ)))) * (((((x.c1 ^ (3 : ℕ)) * x.c6) + ((((3 : ℝ) * (x.c1 ^ (2 : ℕ))) * (x.c6 ^ (2 : ℕ))) / (2 : ℝ))) + (x.c1 * (x.c6 ^ (3 : ℕ)))) + ((x.c6 ^ (4 : ℕ)) / (4 : ℝ)))) + (x.c15 * (((((((2 : ℝ) * (x.c1 ^ (3 : ℕ))) * (x.c6 ^ (3 : ℕ))) / (3 : ℝ)) + ((((5 : ℝ) * (x.c1 ^ (2 : ℕ))) * (x.c6 ^ (4 : ℕ))) / (4 : ℝ))) + ((((9 : ℝ) * x.c1) * (x.c6 ^ (5 : ℕ))) / (10 : ℝ))) + (((7 : ℝ) * (x.c6 ^ (6 : ℕ))) / (30 : ℝ)))))⟩
def map_2 (p : O0) (x : O3) : O4 := ⟨x.c0, x.c1, x.c2, x.c3, x.c4, x.c5, x.c6, x.c7, x.c8, (((((x.c0 * (x.c5 ^ (2 : ℕ))) / (3 : ℝ)) + ((x.c5 ^ (3 : ℕ)) / (4 : ℝ))) - ((x.c2 * (x.c6 ^ (2 : ℕ))) / (3 : ℝ))) + ((x.c6 ^ (3 : ℕ)) / (4 : ℝ))), ((((((((((x.c0 ^ (3 : ℕ)) * (x.c5 ^ (2 : ℕ))) / (3 : ℝ)) + ((((3 : ℝ) * (x.c0 ^ (2 : ℕ))) * (x.c5 ^ (3 : ℕ))) / (4 : ℝ))) + ((((3 : ℝ) * x.c0) * (x.c5 ^ (4 : ℕ))) / (5 : ℝ))) + ((x.c5 ^ (5 : ℕ)) / (6 : ℝ))) - (((x.c2 ^ (3 : ℕ)) * (x.c6 ^ (2 : ℕ))) / (3 : ℝ))) + ((((3 : ℝ) * (x.c2 ^ (2 : ℕ))) * (x.c6 ^ (3 : ℕ))) / (4 : ℝ))) - ((((3 : ℝ) * x.c2) * (x.c6 ^ (4 : ℕ))) / (5 : ℝ))) + ((x.c6 ^ (5 : ℕ)) / (6 : ℝ))), (x.c16 + x.c17), (x.c18 + x.c19), (x.c20 + x.c21), ((((((((((20 : ℝ) * (x.c0 ^ (2 : ℕ))) * ((((x.c5 ^ (3 : ℕ)) + (((4 : ℝ) * (x.c5 ^ (2 : ℕ))) * x.c6)) + (((4 : ℝ) * x.c5) * (x.c6 ^ (2 : ℕ)))) + (x.c6 ^ (3 : ℕ)))) + (x.c0 * ((((((22 : ℝ) * (x.c5 ^ (4 : ℕ))) + (((110 : ℝ) * (x.c5 ^ (3 : ℕ))) * x.c6)) + (((160 : ℝ) * (x.c5 ^ (2 : ℕ))) * (x.c6 ^ (2 : ℕ)))) + (((90 : ℝ) * x.c5) * (x.c6 ^ (3 : ℕ)))) + ((18 : ℝ) * (x.c6 ^ (4 : ℕ)))))) + ((5 : ℝ) * (x.c5 ^ (5 : ℕ)))) + (((30 : ℝ) * (x.c5 ^ (4 : ℕ))) * x.c6)) + (((55 : ℝ) * (x.c5 ^ (3 : ℕ))) * (x.c6 ^ (2 : ℕ)))) + (((45 : ℝ) * (x.c5 ^ (2 : ℕ))) * (x.c6 ^ (3 : ℕ)))) + (((18 : ℝ) * x.c5) * (x.c6 ^ (4 : ℕ)))) + ((3 : ℝ) * (x.c6 ^ (5 : ℕ))))⟩
def map_3 (p : O0) (x : O4) : O5 := ⟨x.c0, x.c1, x.c2, x.c3, x.c4, x.c5, x.c6, x.c7, x.c8, x.c9, x.c10, x.c11, x.c12, x.c13, x.c14, (x.c7 * (x.c2 + x.c0)), ((x.c7 * (x.c2 + x.c0)) * ((x.c2 ^ (2 : ℕ)) + (x.c0 ^ (2 : ℕ)))), ((x.c2 ^ (2 : ℕ)) + (x.c0 ^ (2 : ℕ))), (((2 : ℝ) * x.c11) / (x.c7 * (x.c2 + x.c0))), (((x.c7 * (x.c2 + x.c0)) * ((x.c2 ^ (2 : ℕ)) + (x.c0 ^ (2 : ℕ)))) / (4 : ℝ)), ((2 : ℝ) * x.c11), (((0 : ℝ) * x.c2) * x.c11), ((((x.c2 ^ (2 : ℕ)) + (x.c0 ^ (2 : ℕ))) * x.c11) / (2 : ℝ)), ((((x.c2 ^ (2 : ℕ)) + (x.c0 ^ (2 : ℕ))) * x.c11) / (4 : ℝ))⟩
def map_4 (p : O0) (x : O5) : O6 := ⟨x.c0, x.c1, x.c2, x.c3, x.c4, x.c5, x.c6, x.c7, x.c8, x.c9, x.c10, x.c11, x.c12, x.c13, x.c14, x.c15, x.c16, x.c17, x.c18, x.c19, x.c20, x.c21, x.c22, x.c23, ((1 : ℝ) / p.c1), ((p.c0 ^ (3 : ℕ)) / (p.c1 * x.c12)), ((p.c0 ^ (3 : ℕ)) / (p.c1 * x.c22)), ((p.c0 ^ (3 : ℕ)) / (((2 : ℝ) * p.c1) * x.c12)), ((p.c0 ^ (3 : ℕ)) / (((2 : ℝ) * p.c1) * x.c22)), ((p.c1 * x.c12) / (p.c0 ^ (3 : ℕ))), ((p.c1 * x.c22) / (p.c0 ^ (3 : ℕ))), ((1 : ℝ) + ((x.c8 * x.c14) / ((((60 : ℝ) * x.c7) * x.c17) * x.c11)))⟩
def map_5 (p : O0) (x : O6) : O7 := ⟨x.c18, x.c12, (Real.pi * x.c12), (Real.pi * x.c22), x.c31, (Real.pi * x.c29)⟩
def Candidate (p : O0) (x : O1) : O7 := (map_5 p (map_4 p (map_3 p (map_2 p (map_1 p (map_0 p x))))))
def FrozenReference (p : O0) (x : O1) : O7 := ⟨(((2 : ℝ) * ((((x.c3 * ((x.c1 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ)))) / (2 : ℝ)) + ((x.c4 * ((x.c2 ^ (2 : ℕ)) - (x.c1 ^ (2 : ℕ)))) / (2 : ℝ))) + (((x.c4 - x.c3) / (x.c2 - x.c0)) * (((((x.c0 * ((x.c1 - x.c0) ^ (2 : ℕ))) / (3 : ℝ)) + (((x.c1 - x.c0) ^ (3 : ℕ)) / (4 : ℝ))) - ((x.c2 * ((x.c2 - x.c1) ^ (2 : ℕ))) / (3 : ℝ))) + (((x.c2 - x.c1) ^ (3 : ℕ)) / (4 : ℝ)))))) / ((x.c2 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ)))), ((((x.c3 * ((x.c1 ^ (4 : ℕ)) - (x.c0 ^ (4 : ℕ)))) / (4 : ℝ)) + ((x.c4 * ((x.c2 ^ (4 : ℕ)) - (x.c1 ^ (4 : ℕ)))) / (4 : ℝ))) + (((x.c4 - x.c3) / (x.c2 - x.c0)) * ((((((((((x.c0 ^ (3 : ℕ)) * ((x.c1 - x.c0) ^ (2 : ℕ))) / (3 : ℝ)) + ((((3 : ℝ) * (x.c0 ^ (2 : ℕ))) * ((x.c1 - x.c0) ^ (3 : ℕ))) / (4 : ℝ))) + ((((3 : ℝ) * x.c0) * ((x.c1 - x.c0) ^ (4 : ℕ))) / (5 : ℝ))) + (((x.c1 - x.c0) ^ (5 : ℕ)) / (6 : ℝ))) - (((x.c2 ^ (3 : ℕ)) * ((x.c2 - x.c1) ^ (2 : ℕ))) / (3 : ℝ))) + ((((3 : ℝ) * (x.c2 ^ (2 : ℕ))) * ((x.c2 - x.c1) ^ (3 : ℕ))) / (4 : ℝ))) - ((((3 : ℝ) * x.c2) * ((x.c2 - x.c1) ^ (4 : ℕ))) / (5 : ℝ))) + (((x.c2 - x.c1) ^ (5 : ℕ)) / (6 : ℝ))))), (Real.pi * ((((x.c3 * ((x.c1 ^ (4 : ℕ)) - (x.c0 ^ (4 : ℕ)))) / (4 : ℝ)) + ((x.c4 * ((x.c2 ^ (4 : ℕ)) - (x.c1 ^ (4 : ℕ)))) / (4 : ℝ))) + (((x.c4 - x.c3) / (x.c2 - x.c0)) * ((((((((((x.c0 ^ (3 : ℕ)) * ((x.c1 - x.c0) ^ (2 : ℕ))) / (3 : ℝ)) + ((((3 : ℝ) * (x.c0 ^ (2 : ℕ))) * ((x.c1 - x.c0) ^ (3 : ℕ))) / (4 : ℝ))) + ((((3 : ℝ) * x.c0) * ((x.c1 - x.c0) ^ (4 : ℕ))) / (5 : ℝ))) + (((x.c1 - x.c0) ^ (5 : ℕ)) / (6 : ℝ))) - (((x.c2 ^ (3 : ℕ)) * ((x.c2 - x.c1) ^ (2 : ℕ))) / (3 : ℝ))) + ((((3 : ℝ) * (x.c2 ^ (2 : ℕ))) * ((x.c2 - x.c1) ^ (3 : ℕ))) / (4 : ℝ))) - ((((3 : ℝ) * x.c2) * ((x.c2 - x.c1) ^ (4 : ℕ))) / (5 : ℝ))) + (((x.c2 - x.c1) ^ (5 : ℕ)) / (6 : ℝ)))))), (((Real.pi * ((x.c2 ^ (2 : ℕ)) + (x.c0 ^ (2 : ℕ)))) * ((((x.c3 * ((x.c1 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ)))) / (2 : ℝ)) + ((x.c4 * ((x.c2 ^ (2 : ℕ)) - (x.c1 ^ (2 : ℕ)))) / (2 : ℝ))) + (((x.c4 - x.c3) / (x.c2 - x.c0)) * (((((x.c0 * ((x.c1 - x.c0) ^ (2 : ℕ))) / (3 : ℝ)) + (((x.c1 - x.c0) ^ (3 : ℕ)) / (4 : ℝ))) - ((x.c2 * ((x.c2 - x.c1) ^ (2 : ℕ))) / (3 : ℝ))) + (((x.c2 - x.c1) ^ (3 : ℕ)) / (4 : ℝ)))))) / (2 : ℝ)), (((2 : ℝ) * ((((x.c3 * ((x.c1 ^ (4 : ℕ)) - (x.c0 ^ (4 : ℕ)))) / (4 : ℝ)) + ((x.c4 * ((x.c2 ^ (4 : ℕ)) - (x.c1 ^ (4 : ℕ)))) / (4 : ℝ))) + (((x.c4 - x.c3) / (x.c2 - x.c0)) * ((((((((((x.c0 ^ (3 : ℕ)) * ((x.c1 - x.c0) ^ (2 : ℕ))) / (3 : ℝ)) + ((((3 : ℝ) * (x.c0 ^ (2 : ℕ))) * ((x.c1 - x.c0) ^ (3 : ℕ))) / (4 : ℝ))) + ((((3 : ℝ) * x.c0) * ((x.c1 - x.c0) ^ (4 : ℕ))) / (5 : ℝ))) + (((x.c1 - x.c0) ^ (5 : ℕ)) / (6 : ℝ))) - (((x.c2 ^ (3 : ℕ)) * ((x.c2 - x.c1) ^ (2 : ℕ))) / (3 : ℝ))) + ((((3 : ℝ) * (x.c2 ^ (2 : ℕ))) * ((x.c2 - x.c1) ^ (3 : ℕ))) / (4 : ℝ))) - ((((3 : ℝ) * x.c2) * ((x.c2 - x.c1) ^ (4 : ℕ))) / (5 : ℝ))) + (((x.c2 - x.c1) ^ (5 : ℕ)) / (6 : ℝ)))))) / (((x.c2 ^ (2 : ℕ)) + (x.c0 ^ (2 : ℕ))) * ((((x.c3 * ((x.c1 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ)))) / (2 : ℝ)) + ((x.c4 * ((x.c2 ^ (2 : ℕ)) - (x.c1 ^ (2 : ℕ)))) / (2 : ℝ))) + (((x.c4 - x.c3) / (x.c2 - x.c0)) * (((((x.c0 * ((x.c1 - x.c0) ^ (2 : ℕ))) / (3 : ℝ)) + (((x.c1 - x.c0) ^ (3 : ℕ)) / (4 : ℝ))) - ((x.c2 * ((x.c2 - x.c1) ^ (2 : ℕ))) / (3 : ℝ))) + (((x.c2 - x.c1) ^ (3 : ℕ)) / (4 : ℝ))))))), (((p.c1 * Real.pi) * ((((x.c3 * ((x.c1 ^ (4 : ℕ)) - (x.c0 ^ (4 : ℕ)))) / (4 : ℝ)) + ((x.c4 * ((x.c2 ^ (4 : ℕ)) - (x.c1 ^ (4 : ℕ)))) / (4 : ℝ))) + (((x.c4 - x.c3) / (x.c2 - x.c0)) * ((((((((((x.c0 ^ (3 : ℕ)) * ((x.c1 - x.c0) ^ (2 : ℕ))) / (3 : ℝ)) + ((((3 : ℝ) * (x.c0 ^ (2 : ℕ))) * ((x.c1 - x.c0) ^ (3 : ℕ))) / (4 : ℝ))) + ((((3 : ℝ) * x.c0) * ((x.c1 - x.c0) ^ (4 : ℕ))) / (5 : ℝ))) + (((x.c1 - x.c0) ^ (5 : ℕ)) / (6 : ℝ))) - (((x.c2 ^ (3 : ℕ)) * ((x.c2 - x.c1) ^ (2 : ℕ))) / (3 : ℝ))) + ((((3 : ℝ) * (x.c2 ^ (2 : ℕ))) * ((x.c2 - x.c1) ^ (3 : ℕ))) / (4 : ℝ))) - ((((3 : ℝ) * x.c2) * ((x.c2 - x.c1) ^ (4 : ℕ))) / (5 : ℝ))) + (((x.c2 - x.c1) ^ (5 : ℕ)) / (6 : ℝ)))))) / (p.c0 ^ (3 : ℕ)))⟩
theorem repair_power_gaps
  (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) : 0 < b ^ 2 - a ^ 2 ∧ 0 < b ^ 4 - a ^ 4 ∧ 0 < b ^ 2 + a ^ 2 := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have hd : 0 < b - a := sub_pos.mpr hab
  have hs : 0 < b + a := add_pos_of_pos_of_nonneg hb ha
  have h2 : 0 < b ^ 2 - a ^ 2 := by
    have h := mul_pos hd hs
    nlinarith only [h]
  have hS : 0 < b ^ 2 + a ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hb 2) (sq_nonneg a)
  have h4 : 0 < b ^ 4 - a ^ 4 := by
    have h := mul_pos h2 hS
    nlinarith only [h]
  exact ⟨h2, h4, hS⟩

theorem repair_coordinates_O4
  (p : O0) (x : O4) (hx : ValidO4 p x) : 0 < x.c7 ∧ 0 < x.c11 ∧ 0 < x.c12 ∧ 0 < x.c2 ^ 2 + x.c0 ^ 2 ∧ x.c7 * (x.c2 + x.c0) = x.c2 ^ 2 - x.c0 ^ 2 ∧ x.c11 = x.c3 * (x.c1 ^ 2 - x.c0 ^ 2) / 2 + x.c4 * (x.c2 ^ 2 - x.c1 ^ 2) / 2 + (x.c8 / x.c7) * x.c9 ∧ x.c12 = x.c3 * (x.c1 ^ 4 - x.c0 ^ 4) / 4 + x.c4 * (x.c2 ^ 4 - x.c1 ^ 4) / 4 + (x.c8 / x.c7) * x.c10 ∧ 1 + (x.c8 * x.c14) / (60 * x.c7 * (x.c2 ^ 2 + x.c0 ^ 2) * x.c11) = 2 * x.c12 / ((x.c2 ^ 2 + x.c0 ^ 2) * x.c11) := by
  rcases hx with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36⟩
  obtain ⟨hD2, hD4, hS⟩ := repair_power_gaps x.c0 x.c2 h0 (lt_trans h13 h14)
  have hsgeom : x.c7 = x.c2 - x.c0 := by linarith only [h17, h18, h19]
  have eD : x.c7 * (x.c2 + x.c0) = x.c2 ^ 2 - x.c0 ^ 2 := by
    rw [hsgeom]
    ring
  have ns : x.c7 ≠ 0 := ne_of_gt h22
  have n2s : (2 : ℝ) * x.c7 ≠ 0 := mul_ne_zero (by norm_num) ns
  have n4s : (4 : ℝ) * x.c7 ≠ 0 := mul_ne_zero (by norm_num) ns
  have nS : x.c2 ^ 2 + x.c0 ^ 2 ≠ 0 := ne_of_gt hS
  have nJ : x.c11 ≠ 0 := ne_of_gt h32
  have eJ : x.c11 = x.c3 * (x.c1 ^ 2 - x.c0 ^ 2) / 2 + x.c4 * (x.c2 ^ 2 - x.c1 ^ 2) / 2 + (x.c8 / x.c7) * x.c9 := by
    calc
      x.c11 = (x.c7 * (x.c3 * (x.c1 ^ 2 - x.c0 ^ 2) + x.c4 * (x.c2 ^ 2 - x.c1 ^ 2)) + 2 * x.c8 * x.c9) / (2 * x.c7) := by
        apply (eq_div_iff n2s).2
        nlinarith only [h26]
      _ = x.c3 * (x.c1 ^ 2 - x.c0 ^ 2) / 2 + x.c4 * (x.c2 ^ 2 - x.c1 ^ 2) / 2 + (x.c8 / x.c7) * x.c9 := by
        field_simp [ns] <;> ring
  have eI : x.c12 = x.c3 * (x.c1 ^ 4 - x.c0 ^ 4) / 4 + x.c4 * (x.c2 ^ 4 - x.c1 ^ 4) / 4 + (x.c8 / x.c7) * x.c10 := by
    calc
      x.c12 = (x.c7 * (x.c3 * (x.c1 ^ 4 - x.c0 ^ 4) + x.c4 * (x.c2 ^ 4 - x.c1 ^ 4)) + 4 * x.c8 * x.c10) / (4 * x.c7) := by
        apply (eq_div_iff n4s).2
        nlinarith only [h27]
      _ = x.c3 * (x.c1 ^ 4 - x.c0 ^ 4) / 4 + x.c4 * (x.c2 ^ 4 - x.c1 ^ 4) / 4 + (x.c8 / x.c7) * x.c10 := by
        field_simp [ns] <;> ring
  have eR : 1 + (x.c8 * x.c14) / (60 * x.c7 * (x.c2 ^ 2 + x.c0 ^ 2) * x.c11) = 2 * x.c12 / ((x.c2 ^ 2 + x.c0 ^ 2) * x.c11) := by
    rw [← h30]
    field_simp [ns, nS, nJ] <;> ring
  exact ⟨h22, h32, h33, hS, eD, eJ, eI, eR⟩

theorem repair_reference_form
  (p : O0) (x : O1) (hy : ValidO4 p (map_2 p (map_1 p (map_0 p x)))) : let y := map_2 p (map_1 p (map_0 p x)); FrozenReference p x = (⟨2 * y.c11 / (x.c2 ^ 2 - x.c0 ^ 2), y.c12, Real.pi * y.c12, Real.pi * (x.c2 ^ 2 + x.c0 ^ 2) * y.c11 / 2, 2 * y.c12 / ((x.c2 ^ 2 + x.c0 ^ 2) * y.c11), p.c1 * Real.pi * y.c12 / (p.c0 ^ 3)⟩ : O7) := by
  let y : O4 := map_2 p (map_1 p (map_0 p x))
  let J : ℝ := x.c3 * (x.c1 ^ 2 - x.c0 ^ 2) / 2 + x.c4 * (x.c2 ^ 2 - x.c1 ^ 2) / 2 + ((x.c4 - x.c3) / (x.c2 - x.c0)) * (x.c0 * (x.c1 - x.c0) ^ 2 / 3 + (x.c1 - x.c0) ^ 3 / 4 - x.c2 * (x.c2 - x.c1) ^ 2 / 3 + (x.c2 - x.c1) ^ 3 / 4)
  let I : ℝ := x.c3 * (x.c1 ^ 4 - x.c0 ^ 4) / 4 + x.c4 * (x.c2 ^ 4 - x.c1 ^ 4) / 4 + ((x.c4 - x.c3) / (x.c2 - x.c0)) * (x.c0 ^ 3 * (x.c1 - x.c0) ^ 2 / 3 + 3 * x.c0 ^ 2 * (x.c1 - x.c0) ^ 3 / 4 + 3 * x.c0 * (x.c1 - x.c0) ^ 4 / 5 + (x.c1 - x.c0) ^ 5 / 6 - x.c2 ^ 3 * (x.c2 - x.c1) ^ 2 / 3 + 3 * x.c2 ^ 2 * (x.c2 - x.c1) ^ 3 / 4 - 3 * x.c2 * (x.c2 - x.c1) ^ 4 / 5 + (x.c2 - x.c1) ^ 5 / 6)
  obtain ⟨hs, hJp, hIp, hS, hD, hJ, hI, hR⟩ := repair_coordinates_O4 p y hy
  change y.c11 = J at hJ
  change y.c12 = I at hI
  change (⟨2 * J / (x.c2 ^ 2 - x.c0 ^ 2), I, Real.pi * I, Real.pi * (x.c2 ^ 2 + x.c0 ^ 2) * J / 2, 2 * I / ((x.c2 ^ 2 + x.c0 ^ 2) * J), p.c1 * Real.pi * I / (p.c0 ^ 3)⟩ : O7) = ⟨2 * y.c11 / (x.c2 ^ 2 - x.c0 ^ 2), y.c12, Real.pi * y.c12, Real.pi * (x.c2 ^ 2 + x.c0 ^ 2) * y.c11 / 2, 2 * y.c12 / ((x.c2 ^ 2 + x.c0 ^ 2) * y.c11), p.c1 * Real.pi * y.c12 / (p.c0 ^ 3)⟩
  rw [← hJ, ← hI]

theorem defined_map_0 (p : O0) (x : O1) (hp : ValidParameters p) (hx : ValidO1 p x) : ((x.c2 - x.c0) ≠ (0 : ℝ)) ∧ (((x.c1 - x.c0) * (x.c2 - x.c0)) ≠ (0 : ℝ)) ∧ (((x.c2 - x.c1) * (x.c2 - x.c0)) ≠ (0 : ℝ)) ∧ ((2 : ℝ) ≠ (0 : ℝ)) ∧ ((((2 : ℝ) * (x.c1 - x.c0)) * (x.c2 - x.c0)) ≠ (0 : ℝ)) ∧ ((((2 : ℝ) * (x.c2 - x.c1)) * (x.c2 - x.c0)) ≠ (0 : ℝ)) := by
  rcases hx with ⟨h0, h1, h2, h3, h4, h01, h12, hE, hEF⟩
  have hl : 0 < x.c1 - x.c0 := sub_pos.mpr h01
  have hr : 0 < x.c2 - x.c1 := sub_pos.mpr h12
  have hs : 0 < x.c2 - x.c0 := sub_pos.mpr (lt_trans h01 h12)
  have ht : (0 : ℝ) < 2 := by norm_num
  exact ⟨ne_of_gt hs, ne_of_gt (mul_pos hl hs), ne_of_gt (mul_pos hr hs), ne_of_gt ht, ne_of_gt (mul_pos (mul_pos ht hl) hs), ne_of_gt (mul_pos (mul_pos ht hr) hs)⟩
theorem preserves_map_0 (p : O0) (x : O1) (hp : ValidParameters p) (hx : ValidO1 p x) : ValidO2 p (map_0 p x) := by
  rcases hx with ⟨h0, h1, h2, h3, h4, h01, h12, hE, hEF⟩
  have hl : 0 < x.c1 - x.c0 := sub_pos.mpr h01
  have hr : 0 < x.c2 - x.c1 := sub_pos.mpr h12
  have hs : 0 < x.c2 - x.c0 := sub_pos.mpr (lt_trans h01 h12)
  have hd : 0 ≤ x.c4 - x.c3 := sub_nonneg.mpr hEF
  have hln : x.c1 - x.c0 ≠ 0 := ne_of_gt hl
  have hrn : x.c2 - x.c1 ≠ 0 := ne_of_gt hr
  have hsn : x.c2 - x.c0 ≠ 0 := ne_of_gt hs
  have hA : ((x.c2 - x.c1) * x.c3 + (x.c1 - x.c0) * x.c4) / (x.c2 - x.c0) = x.c3 + ((x.c4 - x.c3) / ((x.c1 - x.c0) * (x.c2 - x.c0))) * (x.c1 - x.c0) ^ 2 := by
    field_simp [hln, hrn, hsn] <;> ring
  have hB : ((x.c2 - x.c1) * x.c3 + (x.c1 - x.c0) * x.c4) / (x.c2 - x.c0) = x.c4 - ((x.c4 - x.c3) / ((x.c2 - x.c1) * (x.c2 - x.c0))) * (x.c2 - x.c1) ^ 2 := by
    field_simp [hln, hrn, hsn] <;> ring
  have hAn : 0 ≤ ((x.c4 - x.c3) / ((x.c1 - x.c0) * (x.c2 - x.c0))) * (x.c1 - x.c0) ^ 2 := by positivity
  have hBn : 0 ≤ ((x.c4 - x.c3) / ((x.c2 - x.c1) * (x.c2 - x.c0))) * (x.c2 - x.c1) ^ 2 := by positivity
  have hlo : x.c3 ≤ ((x.c2 - x.c1) * x.c3 + (x.c1 - x.c0) * x.c4) / (x.c2 - x.c0) := by
    rw [hA]
    linarith only [hAn]
  have hhi : ((x.c2 - x.c1) * x.c3 + (x.c1 - x.c0) * x.c4) / (x.c2 - x.c0) ≤ x.c4 := by
    rw [hB]
    linarith only [hBn]
  dsimp [ValidO2, map_0]
  repeat' apply And.intro
  all_goals first
    | assumption
    | rfl
    | positivity
    | (field_simp [hln, hrn, hsn] <;> ring)
theorem defined_map_1 (p : O0) (x : O2) (hp : ValidParameters p) (hx : ValidO2 p x) : ((2 : ℝ) ≠ (0 : ℝ)) ∧ ((3 : ℝ) ≠ (0 : ℝ)) ∧ ((4 : ℝ) ≠ (0 : ℝ)) ∧ ((12 : ℝ) ≠ (0 : ℝ)) ∧ ((6 : ℝ) ≠ (0 : ℝ)) ∧ ((5 : ℝ) ≠ (0 : ℝ)) ∧ ((30 : ℝ) ≠ (0 : ℝ)) ∧ ((10 : ℝ) ≠ (0 : ℝ)) := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, map_0, map_1, map_2, map_3, map_4, map_5] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6⟩
    rcases hx with ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hx30, hx31, hx32, hx33, hx34, hx35, hx36, hx37, hx38⟩
    try simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, map_0, map_1, map_2, map_3, map_4, map_5]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
theorem preserves_map_1 (p : O0) (x : O2) (hp : ValidParameters p) (hx : ValidO2 p x) : ValidO3 p (map_1 p x) := by
  rcases hx with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38⟩
  have hb : x.c1 = x.c0 + x.c5 := by linarith only [h20]
  have hc : x.c2 = x.c1 + x.c6 := by linarith only [h21]
  have h9p : 0 < x.c9 := lt_of_lt_of_le h18 h33
  have e12 : x.c12 = x.c3 / 2 := by linarith only [h35]
  have e13 : x.c13 = x.c10 / 2 := by linarith only [h36]
  have e14 : x.c14 = x.c4 / 2 := by linarith only [h37]
  have e15 : x.c15 = x.c11 / 2 := by linarith only [h38]
  have hhalf : 2 * (x.c14 - x.c15 * x.c6 ^ 2) = x.c9 := by
    linear_combination h37 - (x.c6 ^ 2) * h38 - h31
  have hhalfp : 0 < x.c14 - x.c15 * x.c6 ^ 2 := by
    linarith only [hhalf, h9p]
  dsimp [ValidO3, map_1]
  repeat' apply And.intro
  all_goals first
    | assumption
    | rfl
    | positivity
    | (simp only [hc, hb, h31, e12, e13, e14, e15]; ring)
theorem defined_map_2 (p : O0) (x : O3) (hp : ValidParameters p) (hx : ValidO3 p x) : ((4 : ℝ) ≠ (0 : ℝ)) ∧ ((3 : ℝ) ≠ (0 : ℝ)) ∧ ((6 : ℝ) ≠ (0 : ℝ)) ∧ ((5 : ℝ) ≠ (0 : ℝ)) := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, map_0, map_1, map_2, map_3, map_4, map_5] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6⟩
    rcases hx with ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hx30, hx31, hx32, hx33, hx34, hx35, hx36, hx37, hx38, hx39, hx40, hx41, hx42, hx43, hx44, hx45, hx46, hx47, hx48, hx49, hx50, hx51, hx52, hx53, hx54⟩
    try simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, map_0, map_1, map_2, map_3, map_4, map_5]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
theorem preserves_map_2 (p : O0) (x : O3) (hp : ValidParameters p) (hx : ValidO3 p x) : ValidO4 p (map_2 p x) := by
  rcases hx with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54⟩
  have hb : x.c1 = x.c0 + x.c5 := by linarith only [h26]
  have hc : x.c2 = x.c1 + x.c6 := by linarith only [h27]
  have e2 : (2 * x.c7) * (x.c16 + x.c17) = x.c7 * (x.c3 * (x.c1 ^ 2 - x.c0 ^ 2) + x.c4 * (x.c2 ^ 2 - x.c1 ^ 2)) + 2 * x.c8 * (map_2 p x).c9 := by
    dsimp only [map_2]
    linear_combination (x.c7 / 6) * h45 + (x.c7 / 6) * h46 + ((4 * x.c0 * x.c5 ^ 2 + 3 * x.c5 ^ 3) / 6) * h34 - ((4 * x.c2 * x.c6 ^ 2 - 3 * x.c6 ^ 3) / 6) * h35
  have e4 : (4 * x.c7) * (x.c18 + x.c19) = x.c7 * (x.c3 * (x.c1 ^ 4 - x.c0 ^ 4) + x.c4 * (x.c2 ^ 4 - x.c1 ^ 4)) + 4 * x.c8 * (map_2 p x).c10 := by
    dsimp only [map_2]
    linear_combination (x.c7 / 15) * h47 + (x.c7 / 15) * h48 + ((20 * x.c0 ^ 3 * x.c5 ^ 2 + 45 * x.c0 ^ 2 * x.c5 ^ 3 + 36 * x.c0 * x.c5 ^ 4 + 10 * x.c5 ^ 5) / 15) * h34 - ((20 * x.c2 ^ 3 * x.c6 ^ 2 - 45 * x.c2 ^ 2 * x.c6 ^ 3 + 36 * x.c2 * x.c6 ^ 4 - 10 * x.c6 ^ 5) / 15) * h35
  have egap : (60 * x.c7) * (2 * (x.c18 + x.c19) - (x.c2 ^ 2 + x.c0 ^ 2) * (x.c16 + x.c17)) = x.c8 * (map_2 p x).c14 := by
    have q2 := e2
    have q4 := e4
    dsimp only [map_2] at q2 q4 ⊢
    simp only [hc, hb, h28, h32] at q2 q4 ⊢
    linear_combination 30 * q4 - 30 * ((x.c0 + x.c5 + x.c6) ^ 2 + x.c0 ^ 2) * q2
  have hPp : 0 < (map_2 p x).c14 := by
    dsimp only [map_2]
    positivity
  have hJp : 0 < x.c16 + x.c17 := add_pos h51 h52
  have hIp : 0 < x.c18 + x.c19 := add_pos h53 h54
  have eout2 : 12 * x.c17 = 6 * x.c9 * (x.c2 ^ 2 - x.c1 ^ 2) + x.c11 * (8 * x.c1 * x.c6 ^ 3 + 5 * x.c6 ^ 4) := by
    have q := h46
    simp only [hc] at q ⊢
    rw [h37]
    linear_combination q
  have eout4 : 60 * x.c19 = 15 * x.c9 * (x.c2 ^ 4 - x.c1 ^ 4) + x.c11 * (40 * x.c1 ^ 3 * x.c6 ^ 3 + 75 * x.c1 ^ 2 * x.c6 ^ 4 + 54 * x.c1 * x.c6 ^ 5 + 14 * x.c6 ^ 6) := by
    have q := h48
    simp only [hc] at q ⊢
    rw [h37]
    linear_combination q
  obtain ⟨hD2, hD4, hS⟩ := repair_power_gaps x.c1 x.c2 h1 h23
  have hm : 0 ≤ x.c9 - x.c3 := sub_nonneg.mpr h39
  have hin2 : x.c3 * (x.c1 ^ 2 - x.c0 ^ 2) ≤ 2 * x.c16 := by
    have hn : 0 ≤ x.c10 * (4 * x.c0 * x.c5 ^ 3 + 3 * x.c5 ^ 4) := by positivity
    nlinarith only [h45, hn]
  have hout2 : x.c3 * (x.c2 ^ 2 - x.c1 ^ 2) ≤ 2 * x.c17 := by
    have hn : 0 ≤ 6 * (x.c9 - x.c3) * (x.c2 ^ 2 - x.c1 ^ 2) + x.c11 * (8 * x.c1 * x.c6 ^ 3 + 5 * x.c6 ^ 4) := by positivity
    nlinarith only [eout2, hn]
  have hin4 : x.c3 * (x.c1 ^ 4 - x.c0 ^ 4) ≤ 4 * x.c18 := by
    have hn : 0 ≤ x.c10 * (20 * x.c0 ^ 3 * x.c5 ^ 3 + 45 * x.c0 ^ 2 * x.c5 ^ 4 + 36 * x.c0 * x.c5 ^ 5 + 10 * x.c5 ^ 6) := by positivity
    nlinarith only [h47, hn]
  have hout4 : x.c3 * (x.c2 ^ 4 - x.c1 ^ 4) ≤ 4 * x.c19 := by
    have hn : 0 ≤ 15 * (x.c9 - x.c3) * (x.c2 ^ 4 - x.c1 ^ 4) + x.c11 * (40 * x.c1 ^ 3 * x.c6 ^ 3 + 75 * x.c1 ^ 2 * x.c6 ^ 4 + 54 * x.c1 * x.c6 ^ 5 + 14 * x.c6 ^ 6) := by positivity
    nlinarith only [eout4, hn]
  have hlo2 : 2 * (x.c16 + x.c17) ≥ x.c3 * (x.c2 ^ 2 - x.c0 ^ 2) := by
    nlinarith only [hin2, hout2]
  have hlo4 : 4 * (x.c18 + x.c19) ≥ x.c3 * (x.c2 ^ 4 - x.c0 ^ 4) := by
    nlinarith only [hin4, hout4]
  have hden : 0 < 60 * x.c7 := by positivity
  have hgn : 0 ≤ (60 * x.c7) * (2 * (x.c18 + x.c19) - (x.c2 ^ 2 + x.c0 ^ 2) * (x.c16 + x.c17)) := by
    rw [egap]
    exact mul_nonneg h8 (le_of_lt hPp)
  have hnon : 0 ≤ 2 * (x.c18 + x.c19) - (x.c2 ^ 2 + x.c0 ^ 2) * (x.c16 + x.c17) := by
    apply (mul_le_mul_left hden).mp
    simpa only [mul_zero] using hgn
  have hgaple : 2 * (x.c18 + x.c19) ≥ (x.c2 ^ 2 + x.c0 ^ 2) * (x.c16 + x.c17) := sub_nonneg.mp hnon
  have hhalf : 2 * (x.c20 + x.c21) = x.c18 + x.c19 := by
    linarith only [h49, h50]
  dsimp [ValidO4, map_2]
  repeat' apply And.intro
  all_goals first
    | assumption
    | rfl
    | positivity
    | ring
theorem defined_map_3 (p : O0) (x : O4) (hp : ValidParameters p) (hx : ValidO4 p x) : ((x.c7 * (x.c2 + x.c0)) ≠ (0 : ℝ)) ∧ ((4 : ℝ) ≠ (0 : ℝ)) ∧ ((2 : ℝ) ≠ (0 : ℝ)) := by
  rcases hx with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36⟩
  have hc : 0 < x.c2 := lt_of_le_of_lt h1 h14
  have hsum : 0 < x.c2 + x.c0 := add_pos_of_pos_of_nonneg hc h0
  exact ⟨ne_of_gt (mul_pos h22 hsum), by norm_num, by norm_num⟩
theorem preserves_map_3 (p : O0) (x : O4) (hp : ValidParameters p) (hx : ValidO4 p x) : ValidO5 p (map_3 p x) := by
  rcases hx with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36⟩
  have hb : x.c1 = x.c0 + x.c5 := by linarith only [h17]
  have hc : x.c2 = x.c1 + x.c6 := by linarith only [h18]
  have hs : x.c7 = x.c2 - x.c0 := by linarith only [h17, h18, h19]
  have hcp : 0 < x.c2 := lt_of_le_of_lt h1 h14
  have hsum : 0 < x.c2 + x.c0 := add_pos_of_pos_of_nonneg hcp h0
  have hDp : 0 < x.c7 * (x.c2 + x.c0) := mul_pos h22 hsum
  have hSp : 0 < x.c2 ^ 2 + x.c0 ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hcp 2) (sq_nonneg x.c0)
  have hD : x.c7 * (x.c2 + x.c0) = x.c2 ^ 2 - x.c0 ^ 2 := by
    rw [hs]
    ring
  have hD4 : (x.c7 * (x.c2 + x.c0)) * (x.c2 ^ 2 + x.c0 ^ 2) = x.c2 ^ 4 - x.c0 ^ 4 := by
    rw [hD]
    ring
  let W : ℝ := 8 * x.c0 * x.c5 ^ 2 + 12 * x.c0 * x.c5 * x.c6 + 4 * x.c0 * x.c6 ^ 2 + 3 * x.c5 ^ 3 + 6 * x.c5 ^ 2 * x.c6 + 4 * x.c5 * x.c6 ^ 2 + x.c6 ^ 3
  have hW : 0 ≤ W := by
    dsimp only [W]
    positivity
  have hupperid : (6 * x.c7) * (x.c4 * (x.c2 ^ 2 - x.c0 ^ 2) - 2 * x.c11) = x.c8 * W := by
    have q := h26
    have m := h24
    dsimp only [W]
    simp only [hc, hb, h19, h23] at q m ⊢
    linear_combination -6 * q - (x.c4 - x.c3) * m
  have h6p : 0 < 6 * x.c7 := by positivity
  have huppernn : 0 ≤ (6 * x.c7) * (x.c4 * (x.c2 ^ 2 - x.c0 ^ 2) - 2 * x.c11) := by
    rw [hupperid]
    exact mul_nonneg h8 hW
  have hupperdiff : 0 ≤ x.c4 * (x.c2 ^ 2 - x.c0 ^ 2) - 2 * x.c11 := by
    apply (mul_le_mul_left h6p).mp
    simpa only [mul_zero] using huppernn
  have hupper : 2 * x.c11 ≤ x.c4 * (x.c2 ^ 2 - x.c0 ^ 2) := sub_nonneg.mp hupperdiff
  have havglo : x.c3 ≤ (2 * x.c11) / (x.c7 * (x.c2 + x.c0)) := by
    apply (le_div_iff hDp).2
    rw [hD]
    exact h34
  have havghi : (2 * x.c11) / (x.c7 * (x.c2 + x.c0)) ≤ x.c4 := by
    apply (div_le_iff hDp).2
    rw [hD]
    exact hupper
  have hIlo : (x.c2 ^ 2 + x.c0 ^ 2) * x.c11 / 2 ≤ x.c12 := by
    linarith only [h36]
  have hHlo : (x.c2 ^ 2 + x.c0 ^ 2) * x.c11 / 4 ≤ x.c13 := by
    linarith only [h28, h36]
  have ns : x.c7 ≠ 0 := ne_of_gt h22
  have na : x.c2 + x.c0 ≠ 0 := ne_of_gt hsum
  dsimp [ValidO5, map_3]
  repeat' apply And.intro
  all_goals first
    | assumption
    | rfl
    | positivity
    | (solve | norm_num)
    | (field_simp [ns, na] <;> ring)
theorem defined_map_4 (p : O0) (x : O5) (hp : ValidParameters p) (hx : ValidO5 p x) : (p.c1 ≠ (0 : ℝ)) ∧ ((p.c1 * x.c12) ≠ (0 : ℝ)) ∧ ((p.c1 * x.c22) ≠ (0 : ℝ)) ∧ ((((2 : ℝ) * p.c1) * x.c12) ≠ (0 : ℝ)) ∧ ((((2 : ℝ) * p.c1) * x.c22) ≠ (0 : ℝ)) ∧ ((p.c0 ^ (3 : ℕ)) ≠ (0 : ℝ)) ∧ (((((60 : ℝ) * x.c7) * x.c17) * x.c11) ≠ (0 : ℝ)) := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, map_0, map_1, map_2, map_3, map_4, map_5] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6⟩
    rcases hx with ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hx30, hx31, hx32, hx33, hx34, hx35, hx36, hx37, hx38, hx39, hx40, hx41, hx42, hx43, hx44, hx45, hx46, hx47, hx48, hx49, hx50, hx51, hx52, hx53, hx54, hx55, hx56, hx57, hx58, hx59, hx60, hx61, hx62, hx63, hx64, hx65, hx66⟩
    try simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, map_0, map_1, map_2, map_3, map_4, map_5]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
theorem preserves_map_4 (p : O0) (x : O5) (hp : ValidParameters p) (hx : ValidO5 p x) : ValidO6 p (map_4 p x) := by
  rcases hp with ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6⟩
  rcases hx with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66⟩
  have np0 : p.c0 ≠ 0 := ne_of_gt hp4
  have np1 : p.c1 ≠ 0 := ne_of_gt hp5
  have nI : x.c12 ≠ 0 := ne_of_gt h43
  have nH : x.c22 ≠ 0 := ne_of_gt h63
  have ns : x.c7 ≠ 0 := ne_of_gt h32
  have hden : 0 < 60 * x.c7 * x.c17 * x.c11 := by positivity
  have hfrac : 0 ≤ (x.c8 * x.c14) / (60 * x.c7 * x.c17 * x.c11) := div_nonneg (mul_nonneg h8 h12) (le_of_lt hden)
  have hrge : 1 ≤ 1 + (x.c8 * x.c14) / (60 * x.c7 * x.c17 * x.c11) := by
    linarith only [hfrac]
  have hg : x.c8 * x.c14 = (60 * x.c7) * (2 * x.c12 - 2 * x.c22) := by
    calc
      x.c8 * x.c14 = (60 * x.c7) * (2 * x.c12 - (x.c2 ^ 2 + x.c0 ^ 2) * x.c11) := h40.symm
      _ = (60 * x.c7) * (2 * x.c12 - 2 * x.c22) := by rw [← h48, ← h62]
  have hd : 60 * x.c7 * x.c17 * x.c11 = (60 * x.c7) * (2 * x.c22) := by
    calc
      60 * x.c7 * x.c17 * x.c11 = (60 * x.c7) * (x.c17 * x.c11) := by ring
      _ = (60 * x.c7) * (2 * x.c22) := by rw [← h62]
  have hratio : 1 + (x.c8 * x.c14) / (60 * x.c7 * x.c17 * x.c11) = x.c12 / x.c22 := by
    rw [hg, hd]
    field_simp [ns, nH] <;> ring
  have hrH : (1 + (x.c8 * x.c14) / (60 * x.c7 * x.c17 * x.c11)) * x.c22 = x.c12 := by
    rw [hratio]
    field_simp [nH] <;> ring
  have hrK : (1 + (x.c8 * x.c14) / (60 * x.c7 * x.c17 * x.c11)) * ((p.c1 * x.c22) / (p.c0 ^ 3)) = (p.c1 * x.c12) / (p.c0 ^ 3) := by
    rw [hratio]
    field_simp [np0, nH] <;> ring
  have hcoef : 0 ≤ p.c1 / (p.c0 ^ 3) := by positivity
  have horder : (p.c1 * x.c12) / (p.c0 ^ 3) ≥ (p.c1 * x.c22) / (p.c0 ^ 3) := by
    change (p.c1 * x.c22) / (p.c0 ^ 3) ≤ (p.c1 * x.c12) / (p.c0 ^ 3)
    calc
      (p.c1 * x.c22) / (p.c0 ^ 3) = (p.c1 / (p.c0 ^ 3)) * x.c22 := by ring
      _ ≤ (p.c1 / (p.c0 ^ 3)) * x.c12 := mul_le_mul_of_nonneg_left h65 hcoef
      _ = (p.c1 * x.c12) / (p.c0 ^ 3) := by ring
  dsimp [ValidO6, map_4]
  repeat' apply And.intro
  all_goals first
    | assumption
    | rfl
    | positivity
    | (field_simp [np0, np1, nI, nH] <;> ring)
theorem defined_map_5 (p : O0) (x : O6) (hp : ValidParameters p) (hx : ValidO6 p x) : True := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, map_0, map_1, map_2, map_3, map_4, map_5] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6⟩
    rcases hx with ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hx30, hx31, hx32, hx33, hx34, hx35, hx36, hx37, hx38, hx39, hx40, hx41, hx42, hx43, hx44, hx45, hx46, hx47, hx48, hx49, hx50, hx51, hx52, hx53, hx54, hx55, hx56, hx57, hx58, hx59, hx60, hx61, hx62, hx63, hx64, hx65, hx66, hx67, hx68, hx69, hx70, hx71, hx72, hx73, hx74, hx75, hx76, hx77, hx78, hx79, hx80, hx81, hx82, hx83, hx84, hx85, hx86, hx87, hx88, hx89, hx90, hx91⟩
    try simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, map_0, map_1, map_2, map_3, map_4, map_5]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
theorem preserves_map_5 (p : O0) (x : O6) (hp : ValidParameters p) (hx : ValidO6 p x) : ValidO7 p (map_5 p x) := by
  rcases hx with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have h18p : 0 < x.c18 := lt_of_lt_of_le h33 h62
  have e1 : Real.pi * x.c12 = x.c31 * (Real.pi * x.c22) := by
    linear_combination (-Real.pi) * h89
  have e2 : (p.c0 ^ 3) * (Real.pi * x.c29) = p.c1 * (Real.pi * x.c12) := by
    linear_combination Real.pi * h83
  dsimp [ValidO7, map_5]
  repeat' apply And.intro
  all_goals first
    | assumption
    | positivity
theorem defined_reference (p : O0) (x : O1) (hp : ValidParameters p) (hx : ValidO1 p x) : (((x.c2 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ))) ≠ (0 : ℝ)) ∧ ((2 : ℝ) ≠ (0 : ℝ)) ∧ ((x.c2 - x.c0) ≠ (0 : ℝ)) ∧ ((4 : ℝ) ≠ (0 : ℝ)) ∧ ((3 : ℝ) ≠ (0 : ℝ)) ∧ ((6 : ℝ) ≠ (0 : ℝ)) ∧ ((5 : ℝ) ≠ (0 : ℝ)) ∧ ((((x.c2 ^ (2 : ℕ)) + (x.c0 ^ (2 : ℕ))) * ((((x.c3 * ((x.c1 ^ (2 : ℕ)) - (x.c0 ^ (2 : ℕ)))) / (2 : ℝ)) + ((x.c4 * ((x.c2 ^ (2 : ℕ)) - (x.c1 ^ (2 : ℕ)))) / (2 : ℝ))) + (((x.c4 - x.c3) / (x.c2 - x.c0)) * (((((x.c0 * ((x.c1 - x.c0) ^ (2 : ℕ))) / (3 : ℝ)) + (((x.c1 - x.c0) ^ (3 : ℕ)) / (4 : ℝ))) - ((x.c2 * ((x.c2 - x.c1) ^ (2 : ℕ))) / (3 : ℝ))) + (((x.c2 - x.c1) ^ (3 : ℕ)) / (4 : ℝ)))))) ≠ (0 : ℝ)) ∧ ((p.c0 ^ (3 : ℕ)) ≠ (0 : ℝ)) := by
  let u : O2 := map_0 p x
  let v : O3 := map_1 p u
  let y : O4 := map_2 p v
  have hu : ValidO2 p u := preserves_map_0 p x hp hx
  have hv : ValidO3 p v := preserves_map_1 p u hp hu
  have hy : ValidO4 p y := preserves_map_2 p v hp hv
  obtain ⟨hsy, hJy, hIy, hSy, hDy, hJ, hI, hR⟩ := repair_coordinates_O4 p y hy
  let J : ℝ := x.c3 * (x.c1 ^ 2 - x.c0 ^ 2) / 2 + x.c4 * (x.c2 ^ 2 - x.c1 ^ 2) / 2 + ((x.c4 - x.c3) / (x.c2 - x.c0)) * (x.c0 * (x.c1 - x.c0) ^ 2 / 3 + (x.c1 - x.c0) ^ 3 / 4 - x.c2 * (x.c2 - x.c1) ^ 2 / 3 + (x.c2 - x.c1) ^ 3 / 4)
  change y.c11 = J at hJ
  have hJp : 0 < J := by
    rw [← hJ]
    exact hJy
  rcases hx with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  rcases hp with ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6⟩
  obtain ⟨hD2, hD4, hS⟩ := repair_power_gaps x.c0 x.c2 h0 (lt_trans h5 h6)
  have hs : 0 < x.c2 - x.c0 := sub_pos.mpr (lt_trans h5 h6)
  refine ⟨ne_of_gt hD2, by norm_num, ne_of_gt hs, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · exact ne_of_gt (mul_pos hS hJp)
  · exact pow_ne_zero 3 (ne_of_gt hp4)
theorem nonempty_O1 : ∃ p : O0, ∃ x : O1, ValidParameters p ∧ ValidO1 p x := by
  refine ⟨⟨1, 1, 2⟩, ⟨0, 1, 2, 1, 1⟩, ?_⟩
  norm_num [ValidParameters, ValidO1]
theorem nonempty_O2 : ∃ p : O0, ∃ x : O2, ValidParameters p ∧ ValidO2 p x := by
  obtain ⟨p, x, hp, hx⟩ := nonempty_O1
  exact ⟨p, map_0 p x, hp, preserves_map_0 p x hp hx⟩
theorem nonempty_O3 : ∃ p : O0, ∃ x : O3, ValidParameters p ∧ ValidO3 p x := by
  obtain ⟨p, x, hp, hx⟩ := nonempty_O2
  exact ⟨p, map_1 p x, hp, preserves_map_1 p x hp hx⟩
theorem nonempty_O4 : ∃ p : O0, ∃ x : O4, ValidParameters p ∧ ValidO4 p x := by
  obtain ⟨p, x, hp, hx⟩ := nonempty_O3
  exact ⟨p, map_2 p x, hp, preserves_map_2 p x hp hx⟩
theorem nonempty_O5 : ∃ p : O0, ∃ x : O5, ValidParameters p ∧ ValidO5 p x := by
  obtain ⟨p, x, hp, hx⟩ := nonempty_O4
  exact ⟨p, map_3 p x, hp, preserves_map_3 p x hp hx⟩
theorem nonempty_O6 : ∃ p : O0, ∃ x : O6, ValidParameters p ∧ ValidO6 p x := by
  obtain ⟨p, x, hp, hx⟩ := nonempty_O5
  exact ⟨p, map_4 p x, hp, preserves_map_4 p x hp hx⟩
theorem nonempty_O7 : ∃ p : O0, ∃ x : O7, ValidParameters p ∧ ValidO7 p x := by
  obtain ⟨p, x, hp, hx⟩ := nonempty_O6
  exact ⟨p, map_5 p x, hp, preserves_map_5 p x hp hx⟩
theorem units_0 : ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) = ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_1 : (((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))))) = (((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_2 : (((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))))) = (((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_3 : ((((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))))) - (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) = (((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_4 : ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) - ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_5 : ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) - (0 : Fin 6 → ℚ))) = (((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_6 : ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) - (((0 : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) - ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_7 : ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) - ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) - ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_8 : (((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) = ((((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - (0 : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_9 : ((((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) = ((((4 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - (0 : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_10 : ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) + ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) - ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + (((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_11 : ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) + ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_12 : (((((0 : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) = ((((0 : Fin 6 → ℚ) + ((4 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_13 : ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) + ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) - ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + ((((0 : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_14 : ((((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) = (((((0 : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_15 : ((((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) = (((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_16 : ((((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) = ((((4 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - (0 : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_17 : (((((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) = (((((0 : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + ((4 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_18 : (((((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) = (((((0 : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + ((5 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_19 : (((((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) = ((((6 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - (0 : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_20 : ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) + (((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) - ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + ((((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_21 : ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) + (((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_22 : (((((0 : Fin 6 → ℚ) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) = (((((0 : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + ((4 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_23 : (((((0 : Fin 6 → ℚ) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) = (((((0 : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + ((5 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_24 : (((((0 : Fin 6 → ℚ) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) = ((((0 : Fin 6 → ℚ) + ((6 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_25 : ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) + (((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) - ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + ((((0 : Fin 6 → ℚ) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_26 : (((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))))) = (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) - ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_27 : ((((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) = ((((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - (0 : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_28 : ((((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) = ((((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_29 : ((((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) = (((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_30 : (((((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) = (((((0 : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_31 : (((((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) = (((((0 : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + ((4 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_32 : (((((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) = ((((5 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - (0 : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_33 : (((((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) = (((((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_34 : (((((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) = (((5 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_35 : ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) = ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_36 : (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_37 : (((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) = ((((0 : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_38 : (((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) = ((((0 : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_39 : (((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) = (((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_40 : (((0 : Fin 6 → ℚ) + ((4 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = ((((0 : Fin 6 → ℚ) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_41 : (((0 : Fin 6 → ℚ) + ((4 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = ((((0 : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_42 : (((0 : Fin 6 → ℚ) + ((4 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = ((((0 : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_43 : (((0 : Fin 6 → ℚ) + ((4 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = (((0 : Fin 6 → ℚ) + ((4 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_44 : ((((0 : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = (((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((0 : Fin 6 → ℚ) + ((4 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_45 : ((((0 : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = (((0 : Fin 6 → ℚ) + ((5 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_46 : ((((0 : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = ((((0 : Fin 6 → ℚ) + ((4 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_47 : ((((0 : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = ((((0 : Fin 6 → ℚ) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_48 : ((((0 : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = ((((0 : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_49 : ((((0 : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = ((((0 : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + ((4 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_50 : ((((0 : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = (((5 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_51 : (((5 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) = (((5 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_52 : (((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) = (((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_53 : (((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) = (((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_54 : ((((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = (((4 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_55 : ((((0 : Fin 6 → ℚ) + (((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = (((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_56 : (((((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) = (((4 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_57 : (((0 : Fin 6 → ℚ) + (((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))))) = ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_58 : (((((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + (((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) - (0 : Fin 6 → ℚ))) = (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_59 : (((4 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) = (((4 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_60 : (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) = (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_61 : (((0 : Fin 6 → ℚ) - (0 : Fin 6 → ℚ))) = ((0 : Fin 6 → ℚ)) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_62 : ((((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((0 : Fin 6 → ℚ) + ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))))) = (((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) - (((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_63 : ((((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - (((0 : Fin 6 → ℚ) + (0 : Fin 6 → ℚ)) + ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))))) = (((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) - (((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_64 : ((((0 : Fin 6 → ℚ) + ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) - ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) - (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_65 : ((0 : Fin 6 → ℚ)) = (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) + ((5 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - ((((0 : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + (((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_66 : ((0 : Fin 6 → ℚ)) = ((0 : Fin 6 → ℚ)) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_67 : (((0 : Fin 6 → ℚ) + ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))))) = (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_68 : (((0 : Fin 6 → ℚ) + ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) - (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) - (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_69 : (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) = (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_70 : (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) = (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) - (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + (((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_71 : ((((0 : Fin 6 → ℚ) + ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) - ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = (((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_72 : (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) + ((4 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) = (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) + ((4 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_73 : (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) + ((4 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) = (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) - (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + ((((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_74 : (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) + ((4 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) = (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_75 : (((0 : Fin 6 → ℚ) + ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) + ((4 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ)))) = (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_76 : (((((0 : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) = (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_77 : ((((0 : Fin 6 → ℚ) + ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) + ((4 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) - (((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))))) = ((0 : Fin 6 → ℚ)) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_78 : (((((0 : Fin 6 → ℚ) + (0 : Fin 6 → ℚ)) + ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) - ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) + ((4 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - (0 : Fin 6 → ℚ))) - ((3 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) - (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem candidate_equals_reference (p : O0) (x : O1) (hp : ValidParameters p) (hx : ValidO1 p x) : Candidate p x = FrozenReference p x := by
  let u : O2 := map_0 p x
  let v : O3 := map_1 p u
  let y : O4 := map_2 p v
  have hu : ValidO2 p u := preserves_map_0 p x hp hx
  have hv : ValidO3 p v := preserves_map_1 p u hp hu
  have hy : ValidO4 p y := preserves_map_2 p v hp hv
  obtain ⟨hs, hJp, hIp, hS, hD, hJ, hI, hR⟩ := repair_coordinates_O4 p y hy
  have href := repair_reference_form p x hy
  rw [href]
  change (⟨2 * y.c11 / (y.c7 * (y.c2 + y.c0)), y.c12, Real.pi * y.c12, Real.pi * ((y.c2 ^ 2 + y.c0 ^ 2) * y.c11 / 2), 1 + (y.c8 * y.c14) / (60 * y.c7 * (y.c2 ^ 2 + y.c0 ^ 2) * y.c11), Real.pi * ((p.c1 * y.c12) / (p.c0 ^ 3))⟩ : O7) = ⟨2 * y.c11 / (y.c2 ^ 2 - y.c0 ^ 2), y.c12, Real.pi * y.c12, Real.pi * (y.c2 ^ 2 + y.c0 ^ 2) * y.c11 / 2, 2 * y.c12 / ((y.c2 ^ 2 + y.c0 ^ 2) * y.c11), p.c1 * Real.pi * y.c12 / (p.c0 ^ 3)⟩
  apply O7.ext
  · change 2 * y.c11 / (y.c7 * (y.c2 + y.c0)) = 2 * y.c11 / (y.c2 ^ 2 - y.c0 ^ 2)
    rw [hD]
  · rfl
  · rfl
  · change Real.pi * ((y.c2 ^ 2 + y.c0 ^ 2) * y.c11 / 2) = Real.pi * (y.c2 ^ 2 + y.c0 ^ 2) * y.c11 / 2
    ring
  · exact hR
  · change Real.pi * ((p.c1 * y.c12) / (p.c0 ^ 3)) = p.c1 * Real.pi * y.c12 / (p.c0 ^ 3)
    ring
end LeanStaticComposition

namespace LeanStaticComposition
theorem identity_O1 (p : O0) (x : O1) (hx : ValidO1 p x) : ValidO1 p (id x) := hx
theorem identity_O2 (p : O0) (x : O2) (hx : ValidO2 p x) : ValidO2 p (id x) := hx
theorem identity_O3 (p : O0) (x : O3) (hx : ValidO3 p x) : ValidO3 p (id x) := hx
theorem identity_O4 (p : O0) (x : O4) (hx : ValidO4 p x) : ValidO4 p (id x) := hx
theorem identity_O5 (p : O0) (x : O5) (hx : ValidO5 p x) : ValidO5 p (id x) := hx
theorem identity_O6 (p : O0) (x : O6) (hx : ValidO6 p x) : ValidO6 p (id x) := hx
theorem identity_O7 (p : O0) (x : O7) (hx : ValidO7 p x) : ValidO7 p (id x) := hx
def admissible_map_0 (p : O0) (hp : ValidParameters p) : {x : O1 // ValidO1 p x} → {y : O2 // ValidO2 p y} := fun x => ⟨map_0 p x.val, preserves_map_0 p x.val hp x.property⟩
theorem left_identity_map_0 (p : O0) (hp : ValidParameters p) : (admissible_map_0 p hp) ∘ id = admissible_map_0 p hp := rfl
theorem right_identity_map_0 (p : O0) (hp : ValidParameters p) : id ∘ (admissible_map_0 p hp) = admissible_map_0 p hp := rfl
def admissible_map_1 (p : O0) (hp : ValidParameters p) : {x : O2 // ValidO2 p x} → {y : O3 // ValidO3 p y} := fun x => ⟨map_1 p x.val, preserves_map_1 p x.val hp x.property⟩
theorem left_identity_map_1 (p : O0) (hp : ValidParameters p) : (admissible_map_1 p hp) ∘ id = admissible_map_1 p hp := rfl
theorem right_identity_map_1 (p : O0) (hp : ValidParameters p) : id ∘ (admissible_map_1 p hp) = admissible_map_1 p hp := rfl
def admissible_map_2 (p : O0) (hp : ValidParameters p) : {x : O3 // ValidO3 p x} → {y : O4 // ValidO4 p y} := fun x => ⟨map_2 p x.val, preserves_map_2 p x.val hp x.property⟩
theorem left_identity_map_2 (p : O0) (hp : ValidParameters p) : (admissible_map_2 p hp) ∘ id = admissible_map_2 p hp := rfl
theorem right_identity_map_2 (p : O0) (hp : ValidParameters p) : id ∘ (admissible_map_2 p hp) = admissible_map_2 p hp := rfl
def admissible_map_3 (p : O0) (hp : ValidParameters p) : {x : O4 // ValidO4 p x} → {y : O5 // ValidO5 p y} := fun x => ⟨map_3 p x.val, preserves_map_3 p x.val hp x.property⟩
theorem left_identity_map_3 (p : O0) (hp : ValidParameters p) : (admissible_map_3 p hp) ∘ id = admissible_map_3 p hp := rfl
theorem right_identity_map_3 (p : O0) (hp : ValidParameters p) : id ∘ (admissible_map_3 p hp) = admissible_map_3 p hp := rfl
def admissible_map_4 (p : O0) (hp : ValidParameters p) : {x : O5 // ValidO5 p x} → {y : O6 // ValidO6 p y} := fun x => ⟨map_4 p x.val, preserves_map_4 p x.val hp x.property⟩
theorem left_identity_map_4 (p : O0) (hp : ValidParameters p) : (admissible_map_4 p hp) ∘ id = admissible_map_4 p hp := rfl
theorem right_identity_map_4 (p : O0) (hp : ValidParameters p) : id ∘ (admissible_map_4 p hp) = admissible_map_4 p hp := rfl
def admissible_map_5 (p : O0) (hp : ValidParameters p) : {x : O6 // ValidO6 p x} → {y : O7 // ValidO7 p y} := fun x => ⟨map_5 p x.val, preserves_map_5 p x.val hp x.property⟩
theorem left_identity_map_5 (p : O0) (hp : ValidParameters p) : (admissible_map_5 p hp) ∘ id = admissible_map_5 p hp := rfl
theorem right_identity_map_5 (p : O0) (hp : ValidParameters p) : id ∘ (admissible_map_5 p hp) = admissible_map_5 p hp := rfl
theorem composition_associative {A B C D : Type} (f : A → B) (g : B → C) (h : C → D) : (h ∘ g) ∘ f = h ∘ (g ∘ f) := rfl
end LeanStaticComposition



#print axioms LeanStaticComposition.ValidParameters
#print axioms LeanStaticComposition.ValidO1
#print axioms LeanStaticComposition.ValidO2
#print axioms LeanStaticComposition.ValidO3
#print axioms LeanStaticComposition.ValidO4
#print axioms LeanStaticComposition.ValidO5
#print axioms LeanStaticComposition.ValidO6
#print axioms LeanStaticComposition.ValidO7
#print axioms LeanStaticComposition.map_0
#print axioms LeanStaticComposition.map_1
#print axioms LeanStaticComposition.map_2
#print axioms LeanStaticComposition.map_3
#print axioms LeanStaticComposition.map_4
#print axioms LeanStaticComposition.map_5
#print axioms LeanStaticComposition.Candidate
#print axioms LeanStaticComposition.FrozenReference
#print axioms LeanStaticComposition.repair_power_gaps
#print axioms LeanStaticComposition.repair_coordinates_O4
#print axioms LeanStaticComposition.repair_reference_form
#print axioms LeanStaticComposition.defined_map_0
#print axioms LeanStaticComposition.preserves_map_0
#print axioms LeanStaticComposition.defined_map_1
#print axioms LeanStaticComposition.preserves_map_1
#print axioms LeanStaticComposition.defined_map_2
#print axioms LeanStaticComposition.preserves_map_2
#print axioms LeanStaticComposition.defined_map_3
#print axioms LeanStaticComposition.preserves_map_3
#print axioms LeanStaticComposition.defined_map_4
#print axioms LeanStaticComposition.preserves_map_4
#print axioms LeanStaticComposition.defined_map_5
#print axioms LeanStaticComposition.preserves_map_5
#print axioms LeanStaticComposition.defined_reference
#print axioms LeanStaticComposition.nonempty_O1
#print axioms LeanStaticComposition.nonempty_O2
#print axioms LeanStaticComposition.nonempty_O3
#print axioms LeanStaticComposition.nonempty_O4
#print axioms LeanStaticComposition.nonempty_O5
#print axioms LeanStaticComposition.nonempty_O6
#print axioms LeanStaticComposition.nonempty_O7
#print axioms LeanStaticComposition.units_0
#print axioms LeanStaticComposition.units_1
#print axioms LeanStaticComposition.units_2
#print axioms LeanStaticComposition.units_3
#print axioms LeanStaticComposition.units_4
#print axioms LeanStaticComposition.units_5
#print axioms LeanStaticComposition.units_6
#print axioms LeanStaticComposition.units_7
#print axioms LeanStaticComposition.units_8
#print axioms LeanStaticComposition.units_9
#print axioms LeanStaticComposition.units_10
#print axioms LeanStaticComposition.units_11
#print axioms LeanStaticComposition.units_12
#print axioms LeanStaticComposition.units_13
#print axioms LeanStaticComposition.units_14
#print axioms LeanStaticComposition.units_15
#print axioms LeanStaticComposition.units_16
#print axioms LeanStaticComposition.units_17
#print axioms LeanStaticComposition.units_18
#print axioms LeanStaticComposition.units_19
#print axioms LeanStaticComposition.units_20
#print axioms LeanStaticComposition.units_21
#print axioms LeanStaticComposition.units_22
#print axioms LeanStaticComposition.units_23
#print axioms LeanStaticComposition.units_24
#print axioms LeanStaticComposition.units_25
#print axioms LeanStaticComposition.units_26
#print axioms LeanStaticComposition.units_27
#print axioms LeanStaticComposition.units_28
#print axioms LeanStaticComposition.units_29
#print axioms LeanStaticComposition.units_30
#print axioms LeanStaticComposition.units_31
#print axioms LeanStaticComposition.units_32
#print axioms LeanStaticComposition.units_33
#print axioms LeanStaticComposition.units_34
#print axioms LeanStaticComposition.units_35
#print axioms LeanStaticComposition.units_36
#print axioms LeanStaticComposition.units_37
#print axioms LeanStaticComposition.units_38
#print axioms LeanStaticComposition.units_39
#print axioms LeanStaticComposition.units_40
#print axioms LeanStaticComposition.units_41
#print axioms LeanStaticComposition.units_42
#print axioms LeanStaticComposition.units_43
#print axioms LeanStaticComposition.units_44
#print axioms LeanStaticComposition.units_45
#print axioms LeanStaticComposition.units_46
#print axioms LeanStaticComposition.units_47
#print axioms LeanStaticComposition.units_48
#print axioms LeanStaticComposition.units_49
#print axioms LeanStaticComposition.units_50
#print axioms LeanStaticComposition.units_51
#print axioms LeanStaticComposition.units_52
#print axioms LeanStaticComposition.units_53
#print axioms LeanStaticComposition.units_54
#print axioms LeanStaticComposition.units_55
#print axioms LeanStaticComposition.units_56
#print axioms LeanStaticComposition.units_57
#print axioms LeanStaticComposition.units_58
#print axioms LeanStaticComposition.units_59
#print axioms LeanStaticComposition.units_60
#print axioms LeanStaticComposition.units_61
#print axioms LeanStaticComposition.units_62
#print axioms LeanStaticComposition.units_63
#print axioms LeanStaticComposition.units_64
#print axioms LeanStaticComposition.units_65
#print axioms LeanStaticComposition.units_66
#print axioms LeanStaticComposition.units_67
#print axioms LeanStaticComposition.units_68
#print axioms LeanStaticComposition.units_69
#print axioms LeanStaticComposition.units_70
#print axioms LeanStaticComposition.units_71
#print axioms LeanStaticComposition.units_72
#print axioms LeanStaticComposition.units_73
#print axioms LeanStaticComposition.units_74
#print axioms LeanStaticComposition.units_75
#print axioms LeanStaticComposition.units_76
#print axioms LeanStaticComposition.units_77
#print axioms LeanStaticComposition.units_78
#print axioms LeanStaticComposition.candidate_equals_reference
#print axioms LeanStaticComposition.identity_O1
#print axioms LeanStaticComposition.identity_O2
#print axioms LeanStaticComposition.identity_O3
#print axioms LeanStaticComposition.identity_O4
#print axioms LeanStaticComposition.identity_O5
#print axioms LeanStaticComposition.identity_O6
#print axioms LeanStaticComposition.identity_O7
#print axioms LeanStaticComposition.admissible_map_0
#print axioms LeanStaticComposition.left_identity_map_0
#print axioms LeanStaticComposition.right_identity_map_0
#print axioms LeanStaticComposition.admissible_map_1
#print axioms LeanStaticComposition.left_identity_map_1
#print axioms LeanStaticComposition.right_identity_map_1
#print axioms LeanStaticComposition.admissible_map_2
#print axioms LeanStaticComposition.left_identity_map_2
#print axioms LeanStaticComposition.right_identity_map_2
#print axioms LeanStaticComposition.admissible_map_3
#print axioms LeanStaticComposition.left_identity_map_3
#print axioms LeanStaticComposition.right_identity_map_3
#print axioms LeanStaticComposition.admissible_map_4
#print axioms LeanStaticComposition.left_identity_map_4
#print axioms LeanStaticComposition.right_identity_map_4
#print axioms LeanStaticComposition.admissible_map_5
#print axioms LeanStaticComposition.left_identity_map_5
#print axioms LeanStaticComposition.right_identity_map_5
#print axioms LeanStaticComposition.composition_associative
