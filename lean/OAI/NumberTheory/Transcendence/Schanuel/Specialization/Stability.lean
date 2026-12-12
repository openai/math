module

public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.ShrinkingDisc
public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Blocks
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Stability of profiles near the center

At rapidly decaying parameters, identity maps in both directions identify the varying profile
with its central value. If both frames come from one holomorphic family preserving weights,
the dormant frame may be fixed at the center on discs of radius `exp (-c * S)` for `c > 0`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization.Variation

open Filter Topology MovingFlags Matrix
open scoped Matrix.Norms.Operator

variable {ι I D : Type} [Fintype I] [DecidableEq I]
variable {N : ℕ} {u : Ultrafilter ι} {K S : LogScale u}

/-- Ready for still. -/
structure SetUp (N : ℕ) (G F : Frame I ℂ) : Prop where
  weighs : G.SplitsWeights
  boundG : ∀ i, G.degree i ≤ N
  boundF : ∀ i, F.degree i ≤ N

/-- Ready for alongArc. -/
structure Ready (N : ℕ) (G : Frame I ℂ) (A : Arc I) : Prop
    extends SetUp N G (A.atPt 0) where
  hol : A.Hol

variable {G F : Frame I ℂ} {A : Arc I}

omit [DecidableEq I] in
private lemma bounds (f : I → ℕ) : ∀ᶠ N in atTop, ∀ i, f i ≤ N :=
  eventually_all.mpr fun _ => eventually_ge_atTop _

lemma eventually_setUp (F : Frame I ℂ) (h : G.SplitsWeights) :
    ∀ᶠ N in atTop, SetUp N G F :=
  ((bounds G.degree).and (bounds F.degree)).mono fun _ h' => ⟨h, h'.1, h'.2⟩

lemma eventually_ready (hg : G.SplitsWeights) (ha : A.Hol) :
    ∀ᶠ N in atTop, Ready N G A :=
  (eventually_setUp (A.atPt 0) hg).mono fun _ hs => ⟨hs, ha⟩

lemma SetUp.tame (h : SetUp N G F) :
    (still u G F).Tame K S N :=
  tame_still h.weighs h.boundG h.boundF

variable {z : ι → ℂ}

lemma Ready.tame (h : Ready N G A) (hz : Tendsto z u (𝓝 0)) :
    (alongArc u G A z).Tame K S N :=
  tame_alongArc h.weighs h.hol h.boundG h.boundF hz

section Stability

structure Stable (K S : LogScale u) (N : ℕ) (X Y : Profile u I) : Prop where
  tame : X.Tame K S N
  tame' : Y.Tame K S N
  arrow : X.Arrow K S Y 1
  arrow' : Y.Arrow K S X 1

private lemma stable_near {X Y : Profile u I} (hs : IntermediateScale K S)
    (hX : X.Tame K S N) (hY : Y.Tame K S N)
    (hw : X.wt = Y.wt) (ha : X.act.degree = Y.act.degree) (hd : X.dorm.degree = Y.dorm.degree)
    (ha' : K.All .tiny (X.act.mat - Y.act.mat))
    (hd' : S.All .low (X.dorm.mat - Y.dorm.mat)) :
    Stable K S N X Y where
  tame := hX
  tame' := hY
  arrow := .of_near hs hY hw ha hd ha' hd'
  arrow' := .of_near hs hX hw.symm ha.symm hd.symm
    (by simpa only [neg_sub] using ha'.neg)
    (by simpa only [neg_sub] using hd'.neg)

lemma Ready.still (h : Ready N G A) (hs : IntermediateScale K S)
    (hz : Tendsto z u (𝓝 0)) (ht : K.Tiny (seqGerm u z)) :
    Stable K S N (alongArc u G A z) (Variation.still u G (A.atPt 0)) := by
  refine stable_near hs (h.tame hz) h.toSetUp.tame rfl rfl rfl (trail_near h.hol hz ht) ?_
  erw [sub_self]
  exact LogScale.All.zero

lemma Ready.freeze (h : Ready N (A.atPt 0) A) (hw : ∀ x, (A.atPt x).SplitsWeights)
    (hs : IntermediateScale K S) (hz : Tendsto z u (𝓝 0)) (ht : S.Low (seqGerm u z)) :
    Stable K S N (paired A.degree (trail u A z).basis) (alongArc u (A.atPt 0) A z) := by
  have hz' := h.tame (K := K) (S := S) hz
  refine stable_near hs ?_ hz' rfl rfl rfl ?_ (trail_near h.hol hz ht)
  · refine ⟨h.boundF, h.boundF, h.boundF, hz'.act_mat, hz'.act_coor,
      sub_matrixGerm_of_tendsto (h.hol.continuousAt.tendsto.comp hz),
      sub_matrixGerm_of_tendsto (h.hol.coor.continuousAt.tendsto.comp hz), ?_⟩
    intro i j hij
    exact Germ.coe_eq.mpr (.of_forall fun _ => hw _ hij)
  · erw [sub_self]
    exact LogScale.All.zero

end Stability

section Slice

open Slices

variable [Fintype D] [DecidableEq D]
variable {H : Frame (I × D) ℂ} {F : D → Frame I ℂ}
variable {B : Arc (I × D)} {A : D → Arc I}

lemma Ready.slice (h : Ready N H B)
    (hg : Pieces H F) (ha : ∀ z, Pieces (B.atPt z) (fun d => (A d).atPt z)) (d : D) :
    Ready N (F d) (A d) where
  weighs := by
    intro i j hij
    have hz : H.mat (i, d) (j, d) = 0 :=
      h.weighs (by beta_reduce; rwa [hg.degree, hg.degree])
    simpa only [hg.mat, blockDiagonal_apply_eq] using hz
  boundG i := hg.degree i d ▸ h.boundG (i, d)
  boundF i := (ha 0).degree i d ▸ h.boundF (i, d)
  hol := by
    let L : Matrix (I × D) (I × D) ℂ →ₗ[ℂ] Matrix I I ℂ :=
      { toFun := fun M => of fun i j => M (i, d) (j, d), map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have he : (A d).mat = L ∘ B.mat := by
      ext x i j
      change _ = (B.atPt x).mat _ _
      rw [(ha x).mat, blockDiagonal_apply_eq]
    unfold Arc.Hol
    rw [he]
    exact (L.toContinuousLinearMap.analyticAt _).comp h.hol

end Slice

end OAI.NumberTheory.Transcendence.Schanuel.Specialization.Variation
