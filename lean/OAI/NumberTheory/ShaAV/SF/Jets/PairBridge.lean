module

public import OAI.NumberTheory.ShaAV.SF.Jets.PShift
public import OAI.NumberTheory.ShaAV.SF.Jets.Finish
public import OAI.NumberTheory.ShaAV.SF.Jets.Walk

/- Modified from ShaFiniteness.Jets.PairBridge; see also credits in ShaFiniteness. -/

/-!
# The p-adic re-expansion bridge

Mount `pair_path` (the finite path comparison) on workshop probes.
Compose the resulting masked divisibilities, using triangularity
to keep high series degrees from influencing low ones.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV
open OAI.NumberTheory.RankCircuits NSA Pas Growth

open EC
variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}
    (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M) (i : u.Index)

private lemma low_mem (x : D.S) :
    x ∈ lowRows W.probe (band D.n s) ↔ band D.n s ≤ hval (W.probe x) := by
  standardize; rfl

private abbrev bottom : D.script.R := Op.mask (lowRows W.probe (band D.n s))

private lemma bottom_absorb {X} (h : TriV W X) :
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
  tri : TriV W Z
  error : (W.bottom * (W.shift * Y - Z * W.shift)).DivAt D.n v (10*s*u.P)

private lemma aligned_fixed {X} (h : Robust v X) (t : TriV W X)
    (c : Commute W.shift X) : W.Aligned v X X :=
  ⟨h, h, t, by rw [c.eq, sub_self, mul_zero]; exact Op.divAt_zero⟩

private lemma expand {R : Type} [Ring R] (b V Y Y' Z Z' : R) (h : b*Z*b = b*Z) :
    b * (V * (Y*Y') - Z*Z' * V) =
      b * (V*Y - Z*V) * Y' + b * Z * (b * (V*Y' - Z'*V)) := by
  rw [← mul_assoc (b*Z), h]
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

private lemma Aligned.mul {W : WorkshopV D s} {v : FinEmb D.K D.arena.p} {Y Z Y' Z'}
    (h : W.Aligned v Y Z) (k : W.Aligned v Y' Z') :
    W.Aligned v (Y * Y') (Z * Z') := by
  refine ⟨h.left.mul k.left, h.right.mul k.right, h.tri.mul k.tri, ?_⟩
  rw [expand W.bottom W.shift Y Y' Z Z' (W.bottom_absorb h.tri)]
  exact (h.error.mul_right k.left.2.1.integral).add (k.error.mul_left
    (((Op.integral_mask _).integralAt v).mul h.right.2.1.integral))

private lemma aligned_raw (σ : D.script.Br) (t) (ht : S.Hit v σ t) :
    ∃ a b, W.Aligned (D.script.emb v σ)
      (W.raw F i (S.z i σ) a) (W.raw F i (F.tor i (t i)) b) := by
  have hp := F.site_z S i σ
  have hq := F.site_t i (t i)
  obtain ⟨a,b,ha,hb,h⟩ := (F.table i).pair_path S i rfl ht
  refine ⟨a,b,W.raw_robust F hp ha,W.raw_robust F hq hb,W.raw_tri _ _ _ hq, ?_⟩
  rw [shift, W.probe_both i, raw_mount, raw_mount, ← map_mul, ← map_mul, ← map_sub]
  refine W.divAt_decay _ (fun x y g hne => ?_)
  rw [bottom, Op.coeff_mask_mul] at hne ⊢
  split at hne
  case isFalse => exact (hne rfl).elim
  next hx =>
    rw [if_pos hx, mount_coeff hne, both_apply, both_apply]
    refine ⟨_, (W.low_mem x).mp hx, ?_⟩
    have hj := W.late i h
    standardize with hj
    rw [snd_separate]
    exact hj _ _ _

private lemma aligned_ride (σ : D.script.Br)
    {P Q : u.Index → D.arena.Zone} {a b : F.Paths}
    (h : ∀ i, W.Aligned v (W.raw F i (P i) (a i)) (W.raw F i (Q i) (b i))) :
    W.Aligned v (W.ride F l S σ P a) (W.ride F l S σ Q b) := by
  unfold ride
  induction wheelV u with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_mul]
    exact W.aligned_fixed v (robust_gate ..) (TriV.gate _) (mount_comm_gate _)
  | cons i _ ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_assoc,
      mul_assoc (W.term F l S i (Q i) _)]
    refine Aligned.mul ?_ ih
    unfold term
    refine Aligned.mul (Aligned.mul ?_ (h i)) ?_
    · exact W.aligned_fixed v (W.bend_robust l S i v).inverse (W.bend_inv_tri l S i)
        (W.probe_bend_inv ..)
    · exact W.aligned_fixed v (W.bend_robust l S i v) (W.bend_tri l S i) (W.probe_bend ..)

lemma bridge (σ : D.script.Br) (t) (ht : S.Hit v σ t) :
    PBridgeV W F.arch l S (W.hub F l S σ) (D.script.emb v σ) σ t := by
  choose a b hab using fun i => W.aligned_raw F S i v σ t ht
  have r := W.aligned_ride F l S (D.script.emb v σ) σ hab
  have hp i := F.site_z S i σ
  have hq i := F.site_t i (t i)
  exact ⟨_, _, _, _, W.endpoint F l S σ t, W.center_at F l S σ _ hq _,
    W.close F l S σ _ hp a, r.left.2,
    W.close F l S σ _ hq b, r.right.2, W.shift_translate _, r.error⟩

end OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV
