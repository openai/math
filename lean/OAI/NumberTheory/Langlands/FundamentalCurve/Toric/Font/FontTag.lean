module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Font.RowPress
public import OAI.NumberTheory.Langlands.EN.EntropyWorld
public import OAI.NumberTheory.Langlands.EN.FinitePiece
public import OAI.NumberTheory.Langlands.EN.ReadLine
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.FairOps
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Tags of balanced readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link
open scoped Ac Reg

namespace Font
variable {A B C D : Type}
variable [Finite A] [Finite B] [Finite C] [Finite D]
variable [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]

open EN Real
variable (N : Geo finiteKit)

def piece (g : A → B) (h : Fair g) : Piece (letter A) (letter B) :=
  Piece.ofUnif g h

open Classical in
def line (g : A → B) (s : ℝ) : State N (letter A) :=
  if h : Fair g then readLine N (piece g h) s else 0

def stain (g : A → B) := line N g 1

lemma stain_yes {g : A → B} (h : Fair g) : stain N g = tag N (piece g h) := dite_eq_left h
lemma stain_no {g : A → B} (h : ¬ Fair g) : stain N g = 0 := dite_eq_right h

lemma stain_push (g : A → C) (e : A ≃ B) :
    EN.push (gate e) (stain N g) = stain N (fun b => g (e.symm b)) := by
  by_cases h : Fair g
  · rw [stain_yes N h, stain_yes N (h.comp (Fair.equiv e.symm))]
    apply push_tag
    intro a b
    change g a = g b ↔ g (e.symm (e a)) = g (e.symm (e b))
    simp
  · rw [stain_no N h, stain_no N (mt ((Fair.equiv e.symm).comp_iff g).mp h)]
    exact EN.push_zero ..

lemma stain_tensor (g : A → C) (h : B → D) (hg : Fair g) (hh : Fair h) :
    stain N g ⊗ₑ stain N h = stain N (Prod.map g h) := by
  rw [stain_yes N hg, stain_yes N hh, stain_yes N (hg.prod hh), ← tag_prod]
  exact tag_congr _ _ _ fun _ => rfl

lemma stain_after (g : A → C) :
    stain N g ⊗ₑ (0 : State N (letter B)) = stain N (fun z : A × B => g z.1) := by
  by_cases h : Fair g
  · rw [stain_yes N h, stain_yes N (h.comp Fair.fst), ← tag_empty N (letter B), ← tag_prod]
    apply tag_eq
    intro a b
    exact Prod.ext_iff.trans (and_iff_left (by rfl))
  · rw [stain_no N h, stain_no N (mt ((Fair.fst (B := B)).comp_iff g).mp h)]
    simp
    rfl

lemma stain_add (g : A → B) :
    interp (stain N g) (line N g (-1)) (1/2) = 0 := by
  rw [stain, line, line]
  split
  · rw [interp_readLine _ _ _ _ (by norm_num) (by norm_num)]
    norm_num
  · simp

lemma dist_stain [ReadingComparisonResults] [IsCone N] (rate : HasRate N 1)
    (g : A → B) (h : A → C) (hg : Fair g) (hh : Fair h) :
    dist (stain N g) (stain N h) ≤ fuzz 1 g h := by
  rw [stain_yes _ hg, stain_yes _ hh]
  exact ReadingComparisonResults.dist_tag_le rate (piece _ hg) (piece _ hh)

lemma dist_stain_zero (rate : HasRate N 1) (g : A → B) (hg : Fair g) :
    dist (stain N g) 0 ^ 2 = Real.log (Nat.card B) := by
  rw [stain_yes _ hg, dist_tag_zero_sq, rate, one_mul]

open EN.WorldLaw in
lemma height_line {V : Type} (W : World finiteKit V) [WorldLaw W] (g : A → B) (s : ℝ) :
    W.height (line W.gen g s) = 0 := by
  rw [line]
  split
  · rw [readLine, height_push, height_tens, anchor, height_warm, height_zero, height_zero, add_zero]
  · rw [height_zero]
end Font
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
