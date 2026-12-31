module

public import OAI.NumberTheory.Langlands.Port.Tail
public import OAI.NumberTheory.Langlands.NFlag.Cube.Correlation
public import OAI.NumberTheory.Langlands.Law.Blocks.Bessel
public import OAI.NumberTheory.Langlands.NFlag.Balanced
import Mathlib.Algebra.Order.Chebyshev

/-! # Balance a cloud of slots by moves and reset -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Branch

open CategoryTheory.Langlands

open scoped Ac
open Port NFlag Finset

variable {A : Ac} [Tensor A] {H X K Y : A} {I : Type} [Fintype I]

/-- Isolated slots, supporting permutations. -/
structure Flock (s : I → Port H X) : Prop where
  isolate : ∀ i, ∃ (R : A) (q : Port R X), Apart (s i) q ∧ ∀ j, j ≠ i → Through (s j) q
  move : ∀ u : Equiv.Perm I, ∃ e : IsoA X X, ∀ i, (s i).trans (ofIso e) = s (u i)

variable [Abel A] {l n : ℕ}

def Tracks (b : Blocks I l) (s : I → Port H X) (F : NFlag n (Sb X)) (D : ℕ) : Prop :=
  ∀ j : ℕ, j < l → ∃ e : IsoA X X,
    (∀ i, (s i).trans (ofIso e) = s (b.step j i)) ∧
    Close F (F.along e) (D * (j+1))

section
variable [TensorExact A]

structure CloudPair (b : Blocks I l) (s : I → Port H X) (F G : NFlag n (Sb X)) (D r : ℕ) : Prop where
  isolate : ∀ i, ∃ (R : A) (q : Port R X), Apart (s i) q ∧
    (∀ j, j ≠ i → Through (s j) q) ∧
    (i = b.start → ∃ M : NFlag n (Sb R), Close G (M.inflate q) D)
  original : Tracks b s F D
  other : Tracks b s G D
  close : Close F G (D * r)

variable {b : Blocks I l} {s : I → Port H X} {F G : NFlag n (Sb X)}
  {t : I → Port K Y} {D r : ℕ}

theorem Tracks.tensor (h : Tracks b s F D) (g : Flock t) :
    Tracks b (fun i => (s i).tensor (t i)) (F.inflate (inl X Y)) D := by
  intro j hj
  obtain ⟨e,he,c⟩ := h j hj
  obtain ⟨d,hd⟩ := g.move (b.step j)
  refine ⟨e.tensor d, fun i => ?_, ?_⟩
  · rw [ofIso_tensor, tensor_trans_tensor, he, hd]
  · rw [← inflate_iso, ← inflate_trans, ofIso_tensor, inl_trans_tensor, inflate_trans, inflate_iso]
    exact c.inflate _

theorem CloudPair.tensor (h : CloudPair b s F G D r) (g : Flock t) :
    CloudPair b (fun i => (s i).tensor (t i))
      (F.inflate (inl X Y)) (G.inflate (inl X Y)) D r where
  isolate i := by
    obtain ⟨R,q,a,e,c⟩ := h.isolate i
    obtain ⟨R',q',a',e'⟩ := g.isolate i
    refine ⟨_,_,a.tensor a', fun j h => (e j h).tensor (e' j h), fun hi => ?_⟩
    obtain ⟨M,hM⟩ := c hi
    refine ⟨M.inflate (inl R R'), ?_⟩
    rw [← inflate_trans, inl_trans_tensor, inflate_trans]
    exact hM.inflate _
  original := h.original.tensor g
  other := h.other.tensor g
  close := h.close.inflate _

end

private theorem norm_estimate {b : Blocks I l} {r : ℕ}
    (card : Fintype.card I = r^2)
    (f g : I → ℝ) {d : ℝ} (dp : 0 ≤ d)
    (mf : ∀ j : ℕ, j < l → ∑ i, (f i - f (b.step j i))^2 ≤ (d * (j+1))^2)
    (mg : ∀ j : ℕ, j < l → ∑ i, (g i - g (b.step j i))^2 ≤ (d * (j+1))^2)
    (close : ∑ i, (f i - g i)^2 ≤ (d*r)^2)
    (reset : g b.start ≤ d) :
    f b.start ≤ 18 * d := by
  have npos : (0:ℝ) < Fintype.card I := by rw [b.card]; positivity
  have s : ∑ i, (f i - g i) ≤ d * Fintype.card I := by
    apply le_of_sq_le_sq _ (by positivity)
    refine le_trans sq_sum_le_card_mul_sum_sq ?_
    rw [card_univ]
    refine (mul_le_mul_of_nonneg_left close npos.le).trans_eq ?_
    rw [card, Nat.cast_pow]
    ring
  replace s := (div_le_iff₀ npos).mpr s
  rw [sum_sub_distrib, sub_div] at s
  have u := b.start_le f dp mf
  have v := b.start_le (fun i => -g i) dp (by intro j hj; simpa only [show ∀ x y : ℝ, (-x - -y)^2 = (x - y)^2 by intros; ring] using mg j hj)
  rw [sum_neg_distrib, neg_div] at v
  linarith

variable [Measured A] [TensorMeasured A]
  {b : Blocks I l} {s : I → Port H X} {F G : NFlag n (Sb X)} {D r : ℕ}

open Cube

theorem CloudPair.slice (h : CloudPair b s F G D r) (card : Fintype.card I = r^2)
    (hp : 0 < len A H) (U : Sb H) :
    F.slice ((s b.start).sub U) ≤ mass U / len A H * F.tr + 18 * D * len A X := by
  classical
  let v (i) := (s i).sub U
  let p := mass U / len A H
  have p0 : 0 ≤ p := div_nonneg (mass_nonneg _) hp.le
  have p1 : p ≤ 1 := (div_le_one hp).mpr (by simpa using mass_mono (le_top (a := U)))
  have xp := (len A).nonneg X
  choose R q a e c using h.isolate
  let T (i) : Axis v p i := Port.axis s i (a i) (e i) hp U

  let f (M : NFlag n (Sb X)) := profile v p M
  have mf {M} (m : Tracks b s M D) (j) (hj : j < l) :
      ∑ i, (f M i - f M (b.step j i))^2 ≤ (D * len A X * (j+1))^2 := by
    obtain ⟨u,hu,cl⟩ := m j hj
    have act (i) : f (M.along u) (b.step j i) = f M i :=
      profile_action u.sub (fun y => by
        change mass (u.hom.push y) = _
        rw [mass_sb, (len A).sb_push_monic u.hom_monic, mass_sb]) (b.step j)
          (by intro i; unfold v; rw [← hu, sub_trans, sub_ofIso]; rfl) (fun _ => rfl) p i
    have k := profile_change p0 p1 T cl.symm
    rw [← Equiv.sum_comp (b.step j)] at k
    change ∑ i, (f (M.along u) (b.step j i) - _)^2 ≤ _ at k
    simp only [act, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mass_sb_top] at k
    exact k.trans_eq (by ring)

  rw [add_comm, ← sub_le_iff_le_add, mul_assoc 18]
  refine le_trans ((T _).profile_lower F) ?_
  refine norm_estimate card (f F) (f G) (by positivity) (mf h.original) (mf h.other) ?_ ?_
  · exact (profile_change p0 p1 T h.close).trans_eq (by rw [mass_sb_top, Nat.cast_mul]; ring)
  · obtain ⟨M,k⟩ := c b.start rfl
    have bd := profile_change p0 p1 T k
    rw [mass_sb_top] at bd
    have z := (T b.start).profile_zero (F := M.inflate (q b.start))
      (fun j => ⟨_, rfl⟩)
    have d := (single_le_sum (f := fun i =>
      (profile v p G i - profile v p (M.inflate (q b.start)) i)^2)
      (fun _ _ => sq_nonneg _) (mem_univ b.start)).trans bd
    rw [z, sub_zero] at d
    exact le_of_sq_le_sq d (by positivity)

/-- Pull a slice estimate down through a port. -/
private theorem desc (a : Port X Y) (yp : 0 < len A Y) (U : Sb X) (p c : ℝ)
    (h : (F.inflate a).slice (a.sub U) ≤ p * (F.inflate a).tr + c * len A Y) :
    F.slice U ≤ p * F.tr + c * len A X := by
  obtain ⟨d,dp,e,z⟩ := a.mass_scale_pos yp
  simp only [slice, tr, ge_inflate, ← a.sub_inf, z, ← mul_sum, e] at h
  apply le_of_mul_le_mul_left _ dp
  unfold slice tr
  exact h.trans_eq (by ring)

theorem CloudPair.balanced (h : CloudPair b s F G D r)
    (card : Fintype.card I = r^2) (hp : 0 < len A H) (xp : 0 < len A X)
    (flock : ∀ K : A, 0 < len A K → ∃ Y, 0 < len A Y ∧ ∃ t : I → Port K Y, Flock t) :
    F.Balanced (s b.start) (18 * D) := by
  intro K kp U
  obtain ⟨Y,yp,t,g⟩ := flock K kp
  rw [← inflate_inl]
  apply desc ((refl X).tensor (t b.start)) (by rw [len_tObj]; exact mul_pos xp yp)
  rw [← inflate_trans, inl_trans_tensor, refl_trans, ← sub_trans,
    tensor_trans_tensor, trans_refl, refl_trans]
  exact (h.tensor g).slice card (by rw [len_tObj]; exact mul_pos hp kp) U

end OAI.NumberTheory.Langlands.Law.Branch
