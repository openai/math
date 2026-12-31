module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Umbra
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Escape
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Slope

/-!
# Book of bids on the product lattice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.Ambient] {T : Tower B} {A : T.Atlas}
  (r : Reed A) {X : B.R.N}

def pullback (X) (D : Degree (r.M.bundle X).Cut) :
    Degree ((duo T).pred X) where
  toFun x := D (r.e.cut x)
  bot := by rw [r.e.cut_bot, D.bot]
  top_ne_bot := by rw [r.e.cut_top]; exact D.top_ne_bot
  bounded := let ⟨C,h⟩ := D.bounded; ⟨C, fun _ => h _⟩
  supermod := by
    intro x y
    beta_reduce
    rw [r.e.cut_sup, r.e.cut_inf]
    exact D.supermod _ _
  usc := by
    have h : Continuous (r.e.cut (X := X)) :=
      (Isometry.of_dist_eq fun _ _ => r.e.dist_cut _ _).continuous
    exact D.upperSemicontinuous.comp h

variable [r.M.R.Coherent]

def book (X) := r.pullback X (r.M.bundle X).degree

variable [(duo T).Complete]

theorem reward_cut (p : (duo T).pred X) (t : ℝ) :
    (r.book X).reward t p = (r.M.bundle X).degree.reward t (r.M.cut p) := by
  rw [Degree.reward, Degree.reward, r.rk_pred]
  rfl

/-- Positive cloud (primal orientation), optimized inside p. -/
def veil (p : (duo T).pred X) := cloud (r.book X) p

theorem map_veil {Y} (f : Mor X Y) {p} {q} (h : (duo T).map f p ≤ q) (t : ℝ) :
    (duo T).map f (r.veil p t) ≤ r.veil q t := by
  refine Cloud.map_le (r.book X) p (r.book Y) t (g := (duo T).pre f) ?_ ?_ h
  · exact (duo T).gc _
  intro x y
  have plus : r.M.cut ((duo T).map f x ⊔ y) = r.M.cut ((duo T).map f x) ⊔ r.M.cut y :=
    r.e.cut_sup _ _
  have min : r.M.cut (x ⊓ (duo T).pre f y) = r.M.cut x ⊓ r.M.cut ((duo T).pre f y) :=
    r.e.cut_inf _ _
  rw [reward_cut, reward_cut, reward_cut, reward_cut,
    plus, min, r.M.cut_map, r.M.cut_pre]
  simp_rw [Degree.reward_eq_net]
  exact ((r.M.bundle X).integral_map _ _).net_exchange _ _ _

variable [r.e.Valid] [ActiveAPI] [B.Valid] [T.Valid]

omit [(duo T).Complete] in
theorem book_apply (p : (duo T).pred X) :
    (r.book X) p = T.d r.y p := r.e.d_cut _

theorem book_reward (p : (duo T).pred X) (t : ℝ) :
    (r.book X).reward t p = bid r.y t p := by
  rw [r.reward_cut, r.bid_e]

theorem veil_strong (p : (duo T).pred X) (t : ℝ) :
    Strong r.y t (r.veil p t) := by
  intro q le
  rw [← r.book_reward, ← r.book_reward]
  exact Cloud.inner _ p t _ (le.trans (Cloud.le ..))

variable [T.ProductLaws]

omit [(duo T).Complete] in
theorem book_nonpos (p : (duo T).pred X) : (r.book X) p ≤ 0 := by
  rw [r.book_apply]
  exact T.d_nonpos _ _

theorem veil_const {i} (ne : r.y ≠ i) {p : (duo T).pred X}
    (hp : (T.const i).mem p) (t : ℝ) :
    (T.const i).mem (r.veil p t) := by
  rw [T.mem_const] at *
  intro z
  have m := (T.actAt i z).rk_app (r.veil p t)
  refine (eq_of_le_of_rk_ge ?_ m.le).symm
  apply Cloud.minimal
  · conv_rhs => rw [← hp z]
    exact (T.actAt i z).mono (Cloud.le ..)
  · change (r.book X).reward t (r.veil p t) ≤ _
    have e : T.actAt i z = T.act (T.here i z) := rfl
    rw [Degree.reward, Degree.reward, book_apply, book_apply, m, e, T.d_act]
    simp [ne]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
