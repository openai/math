module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.MixedConvergence
public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSDefs
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Tens
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Sum
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Dual
import OAI.NumberTheory.Transcendence.IteratedPeriods.OpposedFiltrationDegree
import Mathlib.Algebra.FiniteSupport.Basic
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Slide
import OAI.NumberTheory.Transcendence.MumfordTate.H.FiltrationTrivialization
import Mathlib.Analysis.Matrix.Normed
import OAI.NumberTheory.Transcendence.Groups.Representation.Weight

/-!
# Families of mixed Hodge structures

Rational weight filtration locally constant in Betti coordinates.
For flag convergence, even lower-semicontinuous, we prove there
are near-identity matrices transporting Deligne splittings. Applies
in particular to variations.

Horizontal pure or mixed families stay horizontal after taking a
flat subquotient. In particular all graded numbers are locally
constant. For use around *Arithmetic estimates* seed realization (L18808), as well
as through the arithmetic comparison and generation theorem.

Credit especially to earlier `Groups.Hodge.Continuity` (convergence
of Deligne pieces), `MumfordTate.Spec.Slide` (horizontal lifting
and tensor/linear image; cf. `IteratedPeriods.PolarizedLiftTensorProof`),
`MumfordTate.H.FiltrationTrivialization`, `IteratedPeriods.OpposedFiltrationDegree` and
`OAI.NumberTheory.PadicHodge.HodgeNumber` (symmetry identities), and
`Groups.Hodge`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds

open Groups OAI.NumberTheory.Transcendence.IteratedPeriods Matrix Filter Topology Module
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {I : Type*} {l : Filter I} {X : I → MHS n} {M : MHS n}

namespace HodgeConvergence

lemma fixed (h : HodgeConvergence l X M) (w) : ∀ᶠ i in l, (X i).W w = M.W w :=
  h.wt.mono fun _ hi => congrFun hi w

lemma action (h : HodgeConvergence l X M) (z : HT) :
    Tendsto (fun i => (X i).action z) l (𝓝 (M.action z)) :=
  OAI.NumberTheory.Transcendence.Groups.Subspace.Approaches.tendsto_hodgeAction h.fixed h.beam z

open scoped Matrix.Norms.Operator in
lemma exists_grading_transport (h : HodgeConvergence l X M) :
    ∃ g : I → GL n ℂ, Tendsto g l (𝓝 1) ∧
      ∀ᶠ i in l, ∀ p, (DirectSum.part M.piece p).map (g i).val.mulVecLin =
        DirectSum.part (X i).piece p := by
  classical
  obtain ⟨b, d, hb⟩ := exists_basis_of_iSup _ M.iSup_piece (Pi.basisFun ℂ n)
  choose u lim mem using fun j => OAI.NumberTheory.Transcendence.Groups.Subspace.Approaches.delignePiece_approaches h.fixed h.beam (d j) (b j) (hb j)
  let L : (n → n → ℂ) ≃ₗ[ℂ] Matrix n n ℂ :=
    (b.constr ℂ).trans LinearMap.toMatrix'
  have Lb : L b = 1 := by
    rw [show L b = _ from congrArg LinearMap.toMatrix' (b.constr_self ℂ LinearMap.id)]
    simp
  let A (i : I) := L (fun j => u j i)
  have Al : Tendsto A l (𝓝 1) := by
    rw [← Lb]
    exact (L.toLinearMap.continuous_of_finiteDimensional.tendsto _).comp
      (tendsto_pi_nhds.mpr lim)
  let g (i : I) : GL n ℂ := if p : IsUnit (A i) then p.unit else 1
  have e : A =ᶠ[l] fun i => (g i).val := by
    have t : ∀ᶠ i in l, IsUnit (A i) := Al (Units.isOpen.mem_nhds isUnit_one)
    filter_upwards [t] with i hi
    simp [g, hi]
  refine ⟨g, Units.isOpenEmbedding_val.isInducing.tendsto_nhds_iff.mpr (Al.congr' e), ?_⟩
  filter_upwards [eventually_all.mpr mem, e] with i hi he
  have map : ∀ j, (M.piece j).map (g i).val.mulVecLin ≤ (X i).piece j := by
    rw [M.map_piece_iff]
    intro z
    apply Matrix.toLin'.injective
    apply b.ext
    intro j
    have act : (g i).val *ᵥ b j = u j i := by
      rw [← he]
      exact (LinearMap.toMatrix'_mulVec _ _).trans (b.constr_basis ℂ (fun k => u k i) j)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec,
      M.action_mulVec _ (hb j), mulVec_smul, act, (X i).action_mulVec _ (hi j)]
  intro p
  have r : (g i).val.mulVecLin.range = ⊤ :=
    LinearMap.range_eq_top.mpr (mulVec_surjective_iff_isUnit.mpr (g i).isUnit)
  rw [M.internal.strict_part (X i).internal map, r, top_inf_eq]

lemma numbers (h : HodgeConvergence l X M) :
    ∀ᶠ i in l, ∀ p,
      finrank ℂ (DirectSum.part (X i).piece p) = finrank ℂ (DirectSum.part M.piece p) := by
  obtain ⟨g, _, hg⟩ := h.exists_grading_transport
  filter_upwards [hg] with i hi p
  rw [← hi]
  exact (Submodule.equivMapOfInjective (g i).val.mulVecLin
    (mulVec_injective_of_isUnit (g i).isUnit) _).finrank_eq.symm

lemma numbersF (h : HodgeConvergence l X M) :
    ∀ᶠ i in l, ∀ p, finrank ℂ ((X i).F p) = finrank ℂ (M.F p) := by
  filter_upwards [h.numbers] with i hi p
  rw [(X i).F_eq, M.F_eq]
  apply hi

lemma numbersWF (h : HodgeConvergence l X M) :
    ∀ᶠ i in l, ∀ w p,
      finrank ℂ ↥((X i).W w ⊓ (X i).F p) = finrank ℂ ↥(M.W w ⊓ M.F p) := by
  filter_upwards [h.numbers] with i hi w p
  rw [(X i).W_eq, (X i).F_eq, (X i).internal.part_inf, M.W_eq, M.F_eq, M.internal.part_inf]
  apply hi

end HodgeConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E}
  {X : E → MHS n} {Y : E → MHS m}

structure Motion (X : E → MHS n) (z : E) : Prop where
  wt : ∀ᶠ x in 𝓝 z, (X x).W = (X z).W
  horizontal : Horizontal (fun x => (X x).F) z

namespace Motion

open OAI.NumberTheory.Transcendence.MumfordTate.Spec.View (Slide risers)

private lemma hodgeConvergence_of_slide (hw : ∀ᶠ x in 𝓝 z, (X x).W = (X z).W)
    (hs : Slide (fun x => (X x).F) z) :
    HodgeConvergence (𝓝 z) X (X z) where
  wt := hw
  beam p v hv := by
    obtain ⟨s,hs,rfl,-⟩ := hs p hv
    exact ⟨s, hs.hol.continuousAt, hs.mem⟩

private lemma of_slide (hw : ∀ᶠ x in 𝓝 z, (X x).W = (X z).W)
    (hs : Slide (fun x => (X x).F) z) : Motion X z where
  wt := hw
  horizontal := {
    rank := fun p => (hodgeConvergence_of_slide hw hs).numbersF.mono fun _ h => (h p).le
    lift := hs
  }

private lemma slides (h : Motion X z) : Slide (fun x => (X x).F) z := h.horizontal.lift

lemma hodgeConvergence (h : Motion X z) : HodgeConvergence (𝓝 z) X (X z) :=
  hodgeConvergence_of_slide h.wt h.slides

lemma tens (h : Motion X z) (h' : Motion Y z) :
    Motion (fun x => (X x).tens (Y x)) z := by
  refine of_slide ?_ (h.slides.bilin h'.slides vecTensor)
  filter_upwards [h.wt, h'.wt] with x ex ey
  unfold MHS.tens
  dsimp only
  rw [ex, ey]

private lemma riser_map (h : Motion X z) {f : Matrix m n ℂ}
    (hf : ∀ᶠ x in 𝓝 z, ∀ p, ((X x).F p).map f.mulVecLin ≤ (Y x).F p) (p : ℤ) :
    ((X z).F p).map f.mulVecLin ≤ risers (fun x => (Y x).F) z p := by
  have lift := h.slides.shift f.mulVecLin 0
  simp only [add_zero] at lift
  intro v hv
  obtain ⟨s, hs, rfl, dh⟩ := lift p hv
  exact ⟨s, ⟨hs.hol, (hs.mem.and hf).mono fun _ a => a.2 p a.1⟩, rfl,
    fun a => hf.self_of_nhds _ (dh a)⟩

lemma quotient (h : Motion X z) {f : Matrix m n ℂ}
    (hf : ∀ᶠ x in 𝓝 z, (X x).IsHom (Y x) f)
    (hsurj : Function.Surjective f.mulVec) : Motion Y z := by
  have hr : f.mulVecLin.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hom := hf.self_of_nhds
  apply of_slide
  · filter_upwards [hf, h.wt] with x hx w
    funext i
    simpa only [hr, top_inf_eq] using
      ((hx.strictW i).symm.trans (by rw [w, hom.strictW, hr, top_inf_eq]))
  · intro p
    have := h.riser_map (hf.mono fun _ a => a.map_F) p
    rwa [hom.strictF, hr, top_inf_eq] at this

lemma sum (h : Motion X z) (h' : Motion Y z) :
    Motion (fun x => (X x).sum (Y x)) z := by
  refine of_slide ?_ ?_
  · filter_upwards [h.wt, h'.wt] with x ex ey
    funext p
    rw [MHS.sum_W, MHS.sum_W, ex, ey]
  · intro p
    beta_reduce
    rw [MHS.sum_F, sumSub_sup]
    refine sup_le (h.riser_map ?_ _) (h'.riser_map ?_ _)
    · exact .of_forall fun x q => by rw [MHS.sum_F, sumSub_sup]; exact le_sup_left
    · exact .of_forall fun x q => by rw [MHS.sum_F, sumSub_sup]; exact le_sup_right

private lemma liftFunctional (h : Motion X z) (p : ℤ) (a : (n → ℂ) →L[ℂ] ℂ)
    (ha : ∀ v ∈ (X z).F p, a v = 0) :
    ∃ s, AnalyticAt ℂ s z ∧ s z = a ∧
      (∀ᶠ x in 𝓝 z, ∀ v ∈ (X x).F p, s x v = 0) ∧
      ∀ u, ∀ v ∈ (X z).F (p + 1), (fderiv ℂ s z u) v = 0 := by
  obtain ⟨g, -, gz, gi, he⟩ := OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Horizontal.hasAnalyticTrivialization h.horizontal p
  let s x := a.comp (Ring.inverse (g x))
  have an : AnalyticAt ℂ s z :=
    ((ContinuousLinearMap.compL ℂ (n → ℂ) (n → ℂ) ℂ a).analyticAt _).comp gi
  have sz : s z = a := by unfold s; rw [gz, Ring.inverse_one]; rfl
  have kill : ∀ᶠ x in 𝓝 z, ∀ v ∈ (X x).F p, s x v = 0 := by
    filter_upwards [he] with x hx v hv
    rw [← hx.2] at hv
    obtain ⟨w,hw,rfl⟩ := hv
    change a ((Ring.inverse (g x) * (g x)) w) = 0
    rw [Ring.inverse_mul_cancel _ hx.1]
    exact ha _ hw
  refine ⟨s, an, sz, kill, ?_⟩
  intro u v hv
  obtain ⟨t, ht, rfl, dh⟩ := h.horizontal.lift _ _ hv
  have e : (fun x => s x (t x)) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [kill, ht.mem] with x hx hx'
    exact hx _ ((X x).opposed.antiF (by omega) hx')
  have hd := DFunLike.congr_fun (e.fderiv_eq (𝕜 := ℂ)) u
  rw [fderiv_clm_apply an.differentiableAt ht.hol.differentiableAt, fderiv_fun_const] at hd
  change s z (fderiv ℂ t z u) + _ = 0 at hd
  rw [sz, ha _ (by simpa using dh u), zero_add] at hd
  exact hd

lemma dual (h : Motion X z) : Motion (fun x => (X x).dual) z := by
  refine of_slide ?_ ?_
  · filter_upwards [h.wt] with x hx
    funext i
    rw [MHS.dual_W, MHS.dual_W, hx]
  intro p v hv
  let e := (dotProductEquiv ℂ n).trans LinearMap.toContinuousLinearMap
  let L := e.symm.toLinearMap.toContinuousLinearMap
  have inv (a) : e (L a) = a := e.apply_symm_apply a
  obtain ⟨s, an, sz, mem, dm⟩ := h.liftFunctional (1 - p) (e v) (mem_dotPerp.mp hv)
  refine ⟨L ∘ s, ⟨(L.analyticAt _).comp an, ?_⟩, ?_, ?_⟩
  · filter_upwards [mem] with x hx
    apply mem_dotPerp.mpr
    intro w hw
    change e (L (s x)) w = _
    exact inv _ ▸ hx _ hw
  · rw [Function.comp_apply, sz]
    exact e.symm_apply_apply v
  intro u
  rw [fderiv_comp _ L.differentiableAt an.differentiableAt, L.fderiv]
  apply mem_dotPerp.mpr
  rw [show 1 - (p - 1) = 1 - p + 1 by omega]
  intro w hw
  change e (L (fderiv ℂ s z u)) w = _
  rw [inv]
  exact dm _ _ hw

lemma dual_hom {M : MHS n} {N : MHS m} {f : Matrix m n ℂ}
    (hf : M.IsHom N f) : N.dual.IsHom M.dual fᵀ := by
  rw [MHS.isHom_iff]
  refine ⟨hf.rat.transpose, fun t => ?_⟩
  rw [N.dual_action, M.dual_action, glDual_val, glDual_val, ← map_inv, ← map_inv,
    ← transpose_mul, ← transpose_mul, hf.comm]

lemma sub (h : Motion Y z) {f : Matrix m n ℂ}
    (hf : ∀ᶠ x in 𝓝 z, (X x).IsHom (Y x) f)
    (hinj : Function.Injective f.mulVec) : Motion X z := by
  have d : Motion (fun x => (X x).dual) z :=
    h.dual.quotient (hf.mono fun _ => dual_hom) (msurj_transpose.mpr hinj)
  simpa only [MHS.dual_dual] using d.dual

end Motion

open OAI.NumberTheory.PadicHodge

lemma symmetry (M : MHS n) :
    2 * hodgeNumber M.F ⊤ =
      ∑ᶠ i : ℤ, i * (hdim (M.W i) - hdim (M.W (i - 1))) := by
  have e := (Monodromy.weaklyOpposed M.opposed).total'.eq_iff.mpr M.opposed
  simpa only [Monodromy.filtrationDegree, top_inf_eq, OAI.Algebra.DiscreteMoment.degree, OAI.Algebra.DiscreteMoment.moment, OAI.Algebra.DiscreteMoment.difference] using e

lemma sumFormula (M : MHS n) (a b : ℤ) (hab : a ≤ b)
    (ha : M.F a = ⊤) (hb : M.F b = ⊥) :
    2 * ∑ i ∈ Finset.Ico a b, hdim (M.F (i + 1)) =
      ∑ᶠ j : ℤ, (j - 2 * a) * (hdim (M.W j) - hdim (M.W (j - 1))) := by
  let V i := hdim (M.W i)
  have w := Monodromy.weaklyOpposed M.opposed
  have h : OAI.Algebra.DiscreteMoment.Profile V (hdim (⊤ : Submodule ℂ (n → ℂ))) := by
    simpa only [top_inf_eq] using w.w.profile ⊤
  have e := symmetry M
  rw [w.f.formula ha hb hab] at e
  simp only [top_inf_eq] at e
  change 2 * _ = ∑ᶠ j, j * OAI.Algebra.DiscreteMoment.difference V j at e
  change _ = ∑ᶠ j, (j - 2 * a) * OAI.Algebra.DiscreteMoment.difference V j
  simp_rw [sub_mul]
  have fin (f : ℤ → ℤ) : Function.HasFiniteSupport (fun j => f j * OAI.Algebra.DiscreteMoment.difference V j) :=
    h.hasFiniteSupport_difference.mul_right f
  rw [finsum_sub_distrib (fin fun j => j) (fin fun _ => _), ← e,
    ← mul_finsum, h.sum_difference]
  ring

end OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds
