module
public import OAI.NumberTheory.ShaFiniteness.Jets.PShift

/-!
# The p-adic re-expansion bridge

Mount `p_path` (the finite path comparison) on workshop probes.
Compose the resulting masked divisibilities, using triangularity
to keep high series degrees from influencing low ones.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Jets.Workshop
open OAI.NumberTheory.RankCircuits NSA Pas Growth

open EC
variable {E : EC.Geo} {u : Param} {M : Type} {D : ActData E u} {s : ℝ}
    (W : Workshop D s) (l : Layout u M) (S : Switch D.arena M) (i : u.Index)

private lemma low_mem (x : D.S) :
    x ∈ lowRows W.probe (band D.n s) ↔ band D.n s ≤ hval (W.probe x) := by
  standardize; rfl

private abbrev bottom : D.script.R := Op.mask (lowRows W.probe (band D.n s))

private lemma bottom_absorb {X} (h : Tri W X) :
    W.bottom * X * W.bottom = W.bottom * X := by
  apply Op.ext
  intro x y g
  rw [bottom, Op.coeff_mul_mask, Op.coeff_mask_mul]
  simp only [low_mem]
  split
  · rfl
  next hy =>
    split
    next hx => exact (of_not_not (fun h' => hy (hx.trans (h _ _ _ h')))).symm
    rfl

variable (v : FinEmb D.K D.arena.p)

private structure Aligned (Y Z : D.script.R) : Prop where
  left : Robust v Y
  right : Robust v Z
  tri : Tri W Z
  error : (W.bottom * (W.shift * Y - Z * W.shift)).DivAt D.n v (10*s*u.P)

private lemma aligned_fixed {X} (h : Robust v X) (t : Tri W X)
    (c : Commute W.shift X) : W.Aligned v X X :=
  ⟨h, h, t, by rw [c.eq, sub_self, mul_zero]; exact Op.divAt_zero⟩

private lemma expand {R : Type} [Ring R] (b V Y Y' Z Z' : R) (h : b*Z*b = b*Z) :
    b * (V * (Y*Y') - Z*Z' * V) =
      b * (V*Y - Z*V) * Y' + b * Z * (b * (V*Y' - Z'*V)) := by
  rw [← mul_assoc (b*Z), h]
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

private lemma Aligned.mul {W : Workshop D s} {v : FinEmb D.K D.arena.p} {Y Z Y' Z'}
    (h : W.Aligned v Y Z) (k : W.Aligned v Y' Z') :
    W.Aligned v (Y * Y') (Z * Z') := by
  refine ⟨h.left.mul k.left, h.right.mul k.right, h.tri.mul k.tri, ?_⟩
  rw [expand W.bottom W.shift Y Y' Z Z' (W.bottom_absorb h.tri)]
  exact (h.error.mul_right k.left.2.1.integral).add (k.error.mul_left
    (((Op.integral_mask _).integralAt v).mul h.right.2.1.integral))

private lemma aligned_raw {e : ℂ ≃+* Cp D.arena.p}
    (he : ∀ x : D.K, e x = v x) {P Q : Pt}
    (hp : (S.fixture i).Site P) (hq : (S.fixture i).Site Q)
    (h : E.delta (.fin e) (P-Q) < 1) :
    ∃ a b, W.Aligned v (W.raw S i P a) (W.raw S i Q b) := by
  obtain ⟨a,b,ha,hb,h⟩ := (S.fixture i).p_path he hp hq h
  refine ⟨a,b,W.raw_robust hp ha,W.raw_robust hq hb,W.raw_tri _ _ _ hq, ?_⟩
  rw [shift, W.probe_both i, raw_mount, raw_mount, ← map_mul, ← map_mul, ← map_sub]
  refine W.divAt_decay v (fun x y g hne => ?_)
  rw [bottom, Op.coeff_mask_mul] at hne ⊢
  split at hne
  case isFalse => exact (hne rfl).elim
  next hx =>
    rw [ite_eq_left hx, mount_coeff hne, both_apply, both_apply]
    refine ⟨_, (W.low_mem x).mp hx, ?_⟩
    have hj := (u.j_sized D.large W.pos i).dyadic
    standardize with hj
    rw [snd_separate]
    exact h _ hj _ _ _

private lemma aligned_ride (σ : D.script.Br)
    {P Q : u.Index → Pt} {a b : u.Index → Option (Arc E D.K)}
    (h : ∀ i, W.Aligned v (W.raw S i (P i) (a i)) (W.raw S i (Q i) (b i))) :
    W.Aligned v (W.ride l S σ P a) (W.ride l S σ Q b) := by
  unfold ride
  induction wheel u with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_mul]
    exact W.aligned_fixed v (robust_gate ..) (Tri.gate _) (mount_comm_gate _)
  | cons i _ ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_assoc,
      mul_assoc (W.term l S i (Q i) _)]
    refine Aligned.mul ?_ ih
    unfold term
    refine Aligned.mul (Aligned.mul ?_ (h i)) ?_
    · exact W.aligned_fixed v (W.bend_robust l S i v).inverse (W.bend_inv_tri l S i)
        (W.probe_bend_inv ..)
    · exact W.aligned_fixed v (W.bend_robust l S i v) (W.bend_tri l S i) (W.probe_bend ..)

variable {W l S} {J : ArchKit D.arena}

lemma Routes.bridge (h : W.Routes J l S) (σ : D.script.Br) (t) (ht : S.Hit v σ t) :
    PBridge W J l S (W.hub l S σ) (D.script.emb v σ) σ t := by
  obtain ⟨e,he,hz⟩ := ht
  choose a b hab using fun i => W.aligned_raw S i (D.script.emb v σ) he
    (S.site_z i σ) (S.site_t i (t i)) (hz i)
  have r := W.aligned_ride l S (D.script.emb v σ) σ hab
  exact ⟨_, _, _, _, h.endpoint σ t, W.center_at l σ _ (fun i => S.site_t i (t i)) _,
    h.close σ _ a (fun i => S.site_z i σ), r.left.2,
    h.close σ _ b (fun i => S.site_t i (t i)), r.right.2, W.shift_translate _, r.error⟩

end OAI.NumberTheory.ShaFiniteness.Jets.Workshop
