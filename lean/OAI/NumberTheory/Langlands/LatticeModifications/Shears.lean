module

public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
import OAI.NumberTheory.Langlands.WireSys.Estimates
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.RankPP.RankLip
import OAI.NumberTheory.Langlands.TensorPP.TripleLaws

/-!
# Tracking a projection between two wires

Loss = how far the smaller answer is from the projected bigger
answer (measured with spectator of weight one). Thus subadditive
for joins, Lipschitz with scaling controlled by the enlargement fee,
and if the bigger answer is from an embedded horizontal wire system,
the loss controls horizontal miss for the smaller answer,
by replica descent in the horizontal system.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {N : Ac} [Tensor N]

structure Shears (A W : N) where
  fee : ℝ
  fuel : N
  shadow : N
  cut : Mor (W ⊗ₒ fuel) (A ⊗ₒ shadow)

namespace Shears

variable {A W : N} (s : Shears A W) (T : WireSys N)

def loss (x : T.pred A) (y : T.pred W) : ℝ :=
  dist (T.ten.cyl s.shadow x) (T.map s.cut (T.ten.cyl s.fuel y))

structure Sharp : Prop where
  pos : 0 < s.fee
  thin : T.mass s.shadow = 1
  paid : s.fee * T.mass s.fuel = 1

lemma loss_nonneg (x y) : 0 ≤ s.loss T x y := dist_nonneg

instance : Inhabited (Shears A W) := ⟨⟨0,A,W,0⟩⟩

lemma loss_bot : s.loss T ⊥ ⊥ = 0 := by
  rw [loss,T.ten.cyl_bot,T.ten.cyl_bot,T.map_bot,dist_self]

lemma loss_sup (x y x' y') :
    s.loss T (x ⊔ x') (y ⊔ y') ≤ s.loss T x y + s.loss T x' y' := by
  rw [loss,T.ten.cyl_sup,T.ten.cyl_sup,T.map_sup]
  simp only [loss,RankPP.dist_eq]
  exact T.strict.mono.dist_sup ..

lemma loss_finset_sup {ι : Type*} (t : Finset ι) (x y) :
    s.loss T (t.sup x) (t.sup y) ≤ ∑ i ∈ t, s.loss T (x i) (y i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [loss_bot]
  | insert _ _ h ih =>
    rw [Finset.sum_insert h, Finset.sup_insert, Finset.sup_insert]
    exact (loss_sup ..).trans (add_le_add le_rfl ih)

variable {s T}

lemma Sharp.change (h : s.Sharp T) (x y x' y') :
    s.loss T x' y' ≤ s.loss T x y + (dist x x' + dist y y' / s.fee) := by
  unfold loss
  refine (dist_triangle4_left ..).trans (add_le_add le_rfl (add_le_add ?_ ?_))
  · rw [T.dist_cyl,h.thin,mul_one]
  · refine (T.dist_map ..).trans ?_
    have e : T.mass s.fuel = 1 / s.fee := (eq_div_iff h.pos.ne').mpr ((mul_comm ..).trans h.paid)
    rw [T.dist_cyl,e,← mul_div_assoc,mul_one]

variable {S : WireSys N} {B : N} [S.Attained]

lemma close (j : S.Emb T) (p : S.pred (A ⊗ₒ B)) (thin : T.mass B = 1)
    (x : T.pred A) :
    ∃ k : S.pred A, dist x (j k) ≤ 3 * dist (T.ten.cyl B x) (j p) := by
  have e := (j.mass_eq _).trans thin
  obtain ⟨k,hk⟩ := S.descend (e.symm ▸ zero_lt_one) p
  have rep : S.replicaDist p p ≤ 2 * dist (T.ten.cyl B x) (j p) := by
    rw [WireSys.replicaDist, ← j.dist_app]
    simp only [TensorPP.cyl13, TensorPP.cyl12, j.app_map, j.app_cyl]
    change dist (T.ten.cyl12 _ _) (T.ten.cyl13 _ _) ≤ _
    apply (dist_triangle _ (T.ten.cyl12 B (T.ten.cyl B x)) _).trans
    rw [T.dist_cyl12, T.ten.cyl12_cyl, ← T.ten.cyl13_cyl, T.dist_cyl13,
      dist_comm (j p), thin, mul_one,two_mul]
  use k
  have g : dist (j p) (T.ten.cyl B (j k)) ≤ 2 * dist (T.ten.cyl B x) (j p) := by
    rw [← j.app_cyl, j.dist_app, dist_comm]
    rw [e,mul_one] at hk
    exact hk.trans rep
  have d := dist_triangle (T.ten.cyl B x) (j p) (T.ten.cyl B (j k))
  rw [T.dist_cyl, thin,mul_one] at d
  linarith only [d,g]

structure Sized (s : Shears A W) (T : WireSys N) (u v : ℝ) : Prop extends s.Sharp T where
  small : 0 < u
  scale : v = u * s.fee

namespace Sized

variable {u v : ℝ} (h : s.Sized T u v)

include h

lemma big : 0 < v := h.scale.symm ▸ mul_pos h.small h.pos

lemma change (x y x' y') :
    s.loss T x' y' / u ≤ s.loss T x y / u + (dist x x' / u + dist y y' / v) := by
  rw [h.scale,mul_comm u,← div_div,← add_div,← add_div]
  exact div_le_div_of_nonneg_right (h.toSharp.change ..) h.small.le

lemma lift (j : S.Emb T) (x y) (z : S.pred W) :
    ∃ k : S.pred A,
      dist x (j k) / u ≤ 3 * (s.loss T x y / u + dist y (j z) / v) := by
  obtain ⟨k,e⟩ := close j (S.map s.cut (S.ten.cyl s.fuel z)) h.thin x
  use k
  rw [j.app_map, j.app_cyl] at e
  refine (div_le_div_of_nonneg_right e h.small.le).trans ?_
  rw [mul_div_assoc]
  simpa only [loss,dist_self,zero_div,zero_add] using
    mul_le_mul_of_nonneg_left (h.change x y x (j z)) (show (0 : ℝ) ≤ 3 by norm_num)

end Sized

end OAI.NumberTheory.Langlands.LatticeModifications.Shears
