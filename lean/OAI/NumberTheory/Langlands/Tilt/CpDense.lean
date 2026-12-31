module

public import OAI.NumberTheory.Langlands.TiltOfCp
public import OAI.NumberTheory.Langlands.Tilt.TiltClosed

import OAI.Analysis.Langlands.AlgClosedClosure
import OAI.NumberTheory.Langlands.Witt.Untilt.UntiltClosed
import OAI.NumberTheory.Langlands.UntiltLift
import OAI.NumberTheory.Langlands.Witt.PrimitiveResidue
import OAI.NumberTheory.Langlands.Witt.BracketTheory
import OAI.NumberTheory.Langlands.Ainf.Kernel
import OAI.ArithmeticGeometry.Langlands.CpUnram
import OAI.NumberTheory.Langlands.Tilt.Residue

/-!
# Algebraic density in the tilt of Cp

Criterion: a closed algebraically closed subfield of Cp♭ which "sees"
a primitive element in the theta kernel must be everything. Indeed its
untilt at that element is then an algebraically closed subfield of Cp,
necessarily everything.

For an element whose sharp is a uniformizer of a finite extension,
we construct such a primitive element by successive uniformizer expansion.
Also, for ε or p♭ we can use direct formulas.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Tilt

open Analysis.Langlands ArithmeticGeometry.Langlands
open Filter Topology

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)

private theorem onto_cp {T : Type} [NormedField T] [CompleteSpace T] [IsAlgClosed T]
    (f : T →+* Cp p) (hf : Isometry f) : Function.Surjective f := by
  let S := f.fieldRange
  have hs : IsClosed (S : Set (Cp p)) := hf.isClosedEmbedding.isClosed_range
  have he : T ≃+* S := RingEquiv.ofBijective f.rangeRestrictField
    ⟨f.rangeRestrictField.injective, fun x =>
      let ⟨y,hy⟩ := x.2; ⟨y, Subtype.ext hy⟩⟩
  have hac : IsAlgClosed S := IsAlgClosed.of_ringEquiv _ _ he
  let g := (algebraMap ℚ_[p] (Cp p)).codRestrict S (fun x => by
    induction x using (Padic.denseRange_ratCast p).induction_on with
    | hp => exact hs.preimage (continuous_algebraMap ℚ_[p] (Cp p))
    | ih x =>
      rw [map_ratCast, Rat.cast_def]
      exact S.div_mem (S.intCast_mem _) (natCast_mem S _))
  let : Algebra ℚ_[p] S := g.toAlgebra
  have : IsScalarTower ℚ_[p] S (Cp p) := .of_algebraMap_eq' rfl
  intro x
  change x ∈ S
  refine (Cp.denseRange p).induction_on x hs ?_
  intro y
  have hy : IsAlgebraic ℚ_[p] (algebraMap _ (Cp p) y) :=
    ((Algebra.IsIntegral.isIntegral y).map (IsScalarTower.toAlgHom ℚ_[p] _ (Cp p))).isAlgebraic
  exact (algClosedSubfield_iff S).mp hac _ (hy.extendScalars g.injective)

variable (D : Subfield (Tilt p (Cp p)))
local notation "A" => WittVector p (unitBall D)
open _root_.WittVector _root_.OAI.NumberTheory.Langlands.Witt

private def incl : unitBall D →+* unitBall K :=
  unitBall.map D.subtype (fun _ => le_rfl)

private def eval : A →+* unitBall (Cp p) :=
  (Ainf.theta p (Cp p)).comp (WittVector.map (incl D))

private lemma eval_teich (x : unitBall D) :
    eval D (teichmuller p x) = sharpInt (incl D x) := by
  rw [eval, RingHom.comp_apply, map_teichmuller, Ainf.theta_teichmuller]

private def Good : Prop := ∃ ξ : A, Primitive ξ ∧ eval D ξ = 0

variable [IsAlgClosed D]

private lemma eval_surjective [CompleteSpace D] (h : Good D) :
    Function.Surjective (eval D) := by
  obtain ⟨ξ,hξ,hξ0⟩ := h
  obtain ⟨g,hg,hi⟩ := Untilt.exists_lift hξ (eval D) hξ0 (by
    intro a; rw [eval_teich]; exact norm_sharp (incl D a).val)
  intro y
  obtain ⟨z,hz⟩ := onto_cp g hi y.val
  have hz' : ‖z‖ ≤ 1 := by
    rw [← dist_zero_right, ← hi.dist_eq, map_zero, hz, dist_zero_right]; exact y.2
  obtain ⟨x,hx⟩ := Untilt.eval_surjective hξ ⟨z,hz'⟩
  exact ⟨x, Subtype.ext (by rw [← hg, hx]; exact hz)⟩

private lemma mem_of_good (hd : IsClosed (D : Set K)) (h : Good D) (x : K) : x ∈ D := by
  have : CompleteSpace D := hd.completeSpace_coe
  have hm (x : K) (hx : ‖x‖ ≤ 1) : x ∈ D := by
    apply hd.closure_subset
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hp := (Fact.out : p.Prime).one_lt
    have ht : Tendsto (fun n : ℕ => (p : ℝ)⁻¹ ^ p ^ n) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp))).comp (tendsto_pow_atTop_atTop_of_one_lt hp)
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    have hx' : ‖x.val n‖ ≤ 1 := by
      rw [← pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one
        (pow_ne_zero n (Fact.out : p.Prime).ne_zero), norm_val_pow_eq_norm, one_pow]
      exact hx
    obtain ⟨a,ha⟩ := eval_surjective D h ⟨_,hx'⟩
    let b := incl D (a.coeff 0)
    refine ⟨b.val ^ p ^ n, D.pow_mem (a.coeff 0).val.2 _, lt_of_le_of_lt ?_ hn⟩
    have ht := Ainf.norm_theta_sub_le (WittVector.map (incl D) a)
    rw [eval, RingHom.comp_apply] at ha
    rw [ha, map_coeff] at ht
    have e : (b.val ^ p ^ n).val n = sharp b.val := by
      rw [val_pow]
      simpa using! b.val.val_pow_p_pow n 0
    rw [dist_comm, ← mul_one (p : ℝ)⁻¹, ← coord_close_iff _ _ _ hx',
      e, mul_one, norm_sub_rev]
    exact ht
  rcases le_total ‖x‖ 1 with hx|hx
  · exact hm x hx
  · rw [← inv_inv x]
    exact D.inv_mem (hm _ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hx))

private lemma criterion (x : K)
    (h : ∀ (D : Subfield K) [IsAlgClosed D] [CompleteSpace D], x ∈ D → Good D) :
    Dense {y : K | IsAlgebraic (Subfield.closure ({x} : Set K)) y} := by
  let E := Subfield.closure ({x} : Set K)
  let S := (algebraicClosure E K).toSubfield
  have : IsAlgClosed S := (show IsAlgClosed (algebraicClosure E K) from
    IsAlgClosure.isAlgClosed E)
  have := isAlgClosed_topologicalClosure S
  have hd := S.isClosed_topologicalClosure
  have := hd.completeSpace_coe
  have hx : x ∈ S := (algebraicClosure E K).algebraMap_mem (⟨x,Subfield.subset_closure rfl⟩ : E)
  have e : {y : K | IsAlgebraic E y} = (S : Set K) :=
    Set.ext fun _ => mem_algebraicClosure_iff.symm
  rw [e]
  exact mem_of_good _ hd (h _ (S.le_topologicalClosure hx))

variable (p) in
public theorem dense_algebraic_pFlat :
    Dense {y : K | IsAlgebraic (Subfield.closure ({(pFlat p).val} : Set K)) y} := by
  apply criterion
  intro D _ _ h
  let q : unitBall D := ⟨⟨_, h⟩, (pFlat p).2⟩
  have hq : ‖q‖ < 1 := by
    change ‖pFlat p‖ < _
    rw [norm_pFlat]
    exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)
  refine ⟨_, primitive_sub_teichmuller hq, ?_⟩
  rw [map_sub, map_natCast, eval_teich, sub_eq_zero]
  exact Subtype.ext (sharp_pFlat p).symm

variable (p) in
private lemma root_close : ‖epsRoot p - 1‖ < 1 := by
  rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) zero_le_one (Fact.out : p.Prime).ne_zero,
    ← norm_pow_eq, sub_pow_char, epsRoot_pow, one_pow, one_pow]
  have hp : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀
    (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)
  have h := (coord_close_iff (eps p).val 1 0 (r := 1) (by simp)).mp (by
    change ‖sharp (eps p).val - sharp 1‖ ≤ _; simp)
  simpa [dist_eq_norm] using! h.trans_lt (by simpa using hp)

variable (p) in
public theorem dense_algebraic_eps :
    Dense {y : K | IsAlgebraic (Subfield.closure ({(eps p).val} : Set K)) y} := by
  apply criterion
  intro D _ _ h
  have hr : (epsRoot p).val ∈ D := by
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (⟨_, h⟩ : D) (Fact.out : p.Prime).pos
    have e : a.val = (epsRoot p).val := by
      apply (frobeniusEquiv K p).injective
      exact (congrArg Subtype.val ha).trans (congrArg Subtype.val (epsRoot_pow p)).symm
    exact e ▸ a.2
  let q : unitBall D := ⟨⟨_, hr⟩, (epsRoot p).2⟩
  have hq : unitBall.residue D q = 1 := by
    rw [← sub_eq_zero, ← map_one (unitBall.residue D), ← map_sub, unitBall.residue_eq_zero]
    exact root_close p
  refine ⟨∑ i ∈ Finset.range p, teichmuller p q ^ i, primitive_of_residue_eq_p ?_, ?_⟩
  · simp [hq]
  · simp only [eval, RingHom.comp_apply]
    rw [map_sum]
    simp_rw [map_pow, map_teichmuller]
    exact Ainf.theta_xi p

variable [CompleteSpace D]

private lemma solve {s : ℝ} (hs : 0 < s) {t : A} (ht : t ∈ bracket p D s)
    {I : Type} (a : I → A) (u : I → I) :
    ∃ g : I → A, ∀ i, g i = a i + t * g (u i) := by
  let f : ℕ → I → A := Nat.rec (fun _ => 0) (fun _ y i => a i + t * y (u i))
  have hf (n i) : f (n+1) i = a i + t * f n (u i) := rfl
  have h (n m : ℕ) (hn : n ≤ m) (i : I) :
      f m i - f n i ∈ bracket p D (n*s) := by
    induction n generalizing m i with
    | zero =>
      rw [mem_bracket, Nat.cast_zero, zero_mul]
      exact fun _ => deep_zero_iff.mpr (unitBall.norm_le_one _)
    | succ n ih =>
      obtain _|m := m; · omega
      rw [hf, hf, add_sub_add_left_eq_sub, ← mul_sub, Nat.cast_succ, add_mul, one_mul, add_comm]
      exact mul_mem_bracket ht (ih m (by omega) _)
  let N (r : ℝ) := ⌈r/s⌉₊
  have hN (r) : r ≤ N r * s := (div_le_iff₀ hs).mp (Nat.le_ceil _)
  choose g hg using fun i => bracket_complete (fun r => f (N r) i)
    (fun {r r'} le => bracket_anti (hN r)
      (h _ _ (Nat.ceil_mono (by gcongr)) i))
  refine ⟨g, fun i => sub_eq_zero.mp (bracket_sep (fun r => ?_))⟩
  let J := bracket p D r
  have h' := J.sub_mem (hg i r)
    (bracket_anti (hN r) (h _ _ (Nat.le_succ _) i))
  rw [sub_sub_sub_cancel_right, hf] at h'
  have := J.sub_mem h' (J.mul_mem_left t (hg (u i) r))
  rwa [mul_sub, ← sub_sub, sub_sub_sub_cancel_right, sub_sub] at this


variable (L : IntermediateField ℚ_[p] (Cp p)) [FiniteDimensional ℚ_[p] L]

omit [CompleteSpace D] in
open Polynomial in
private lemma constant (z : unitBall (Cp p)) (hz : z.val ∈ L) :
    ∃ a : A, (eval D a).val ∈ L ∧ ‖z - eval D a‖ < 1 := by
  obtain ⟨y,hy⟩ := surjective_sharp (p := p) z.val
  let y' : unitBall K := ⟨y, by rw [mem_unitBall, ← norm_sharp, hy]; exact z.2⟩
  let b := CpUnram.resLift p (unitBall.residue K y')
  have hr : unitBall.residue K y' = unitBall.residue K b :=
    (CpUnram.residue_resLift ..).symm
  obtain ⟨n,hn,he⟩ := CpUnram.periodic p (unitBall.residue K y')
  have hb : b.val ^ p ^ n = b.val :=
    congrArg Subtype.val (show b ^ p ^ n = b by unfold b; rw [← map_pow, he])
  have hp := one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne'
  have hbd : b.val ∈ D := by
    apply (algClosedSubfield_iff D).mp inferInstance
    refine ⟨X^(p^n) - X, (monic_X_pow_sub ?_).ne_zero, ?_⟩
    · rw [degree_X]; exact_mod_cast hp
    · rw [map_sub, map_pow, aeval_X, hb, sub_self]
  refine ⟨teichmuller p ⟨⟨_,hbd⟩, b.2⟩, ?_⟩
  rw [eval_teich]
  change (sharpInt b).val ∈ L ∧ ‖z - sharpInt b‖ < 1
  constructor
  · have hc : ‖y - b.val‖ < 1 := by
      rw [← sub_eq_zero, ← map_sub, unitBall.residue_eq_zero] at hr
      exact hr
    have ht : Tendsto (fun m : ℕ => y^((p^n)^m)) atTop (𝓝 b.val) := by
      rw [tendsto_iff_dist_tendsto_zero]
      apply ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hc).comp
        (tendsto_pow_atTop_atTop_of_one_lt hp)).congr
      intro m
      have hm : b.val ^ ((p^n)^m) = b.val := by
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, pow_mul, ih, hb]
      change ‖y - b.val‖ ^ ((p^n)^m) = dist _ _
      rw [← norm_pow, ← pow_mul, sub_pow_char_pow, pow_mul, hm, dist_eq_norm]
    have hl : IsClosed (L : Set (Cp p)) := L.toSubmodule.closed_of_finiteDimensional
    apply hl.mem_of_tendsto ((continuous_sharp.tendsto _).comp ht)
    exact Eventually.of_forall fun m => by
      rw [Function.comp_apply, map_pow, hy]; exact pow_mem hz ((p^n)^m)
  · rw [← show sharpInt y' = z from Subtype.ext hy, ← unitBall.residue_eq_zero, map_sub,
      ← resSharp_residue, ← resSharp_residue, hr, sub_self]

private lemma good_uniformizer (x : unitBall D) (π : unitBall (Cp p))
    (he : sharpInt (incl D x) = π) (hm : π.val ∈ L) (hlt : ‖π‖ < 1)
    (hmax : ∀ z ∈ L, ‖z‖ < 1 → ‖z‖ ≤ ‖π‖) :
    Good D := by
  let t := teichmuller p x
  have et : eval D t = π := (eval_teich D _).trans he
  have hp : ‖(p : Cp p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (Cp p)), norm_algebraMap', Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)
  have hpos : π.val ≠ 0 := by
    rw [← norm_pos_iff]
    exact lt_of_lt_of_le (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
      (hmax _ (L.natCast_mem p) hp)
  have hxn : ‖x‖ = ‖π‖ := by
    rw [← he]; exact (norm_sharp (incl D x).val).symm
  obtain ⟨s,hs⟩ := exists_pRad_eq p (show 0 < ‖π.val‖ from norm_pos_iff.mpr hpos)
  change pRad p s = ‖π‖ at hs
  have ht : t ∈ bracket p D s :=
    teichmuller_mem_bracket.mpr (by rw [Deep, hs, hxn])
  have hs' : 0 < s := pRad_lt_pRad (p := p) |>.mp (by rw [hs, pRad_zero]; exact hlt)
  let I := {z : unitBall (Cp p) // z.val ∈ L}
  have div (z : unitBall (Cp p)) (hz : z.val ∈ L) (hz' : ‖z‖ < 1) :
      ∃ i : I, π * i.val = z := by
    have h : ‖z.val / π.val‖ ≤ 1 := by
      rw [norm_div, div_le_one (norm_pos_iff.mpr hpos)]
      exact hmax _ hz hz'
    exact ⟨⟨⟨_, h⟩, L.div_mem hz hm⟩, Subtype.ext (mul_div_cancel₀ _ hpos)⟩
  have hstep (i : I) : ∃ a j, i.val = eval D a + π * (j : I).val := by
    obtain ⟨a,ha,ha'⟩ := constant D L i.val i.2
    obtain ⟨j,hj⟩ := div (i.val - eval D a) (L.sub_mem i.2 ha) ha'
    exact ⟨a,j, by rw [hj, add_sub_cancel]⟩
  choose a u hu using hstep
  obtain ⟨g,hg⟩ := solve D hs' ht a u
  have hnorm (n : ℕ) (i : I) : ‖eval D (g i) - i.val‖ ≤ ‖π‖^n := by
    induction n generalizing i with
    | zero => simpa only [pow_zero] using unitBall.norm_le_one _
    | succ n ih =>
      rw [hg, map_add, map_mul, et, hu i, add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
      exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _))
  obtain ⟨i,hi⟩ := div p (by simp) (by simpa using hp)
  have hgi : eval D (g i) = i.val := by
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    exact ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt)
      (Eventually.of_forall fun n => hnorm n i)
  refine ⟨p - t * g i, primitive_of_residue_eq_p ?_, ?_⟩
  · unfold t
    rw [map_sub, map_natCast, map_mul, map_teichmuller,
      unitBall.residue_eq_zero.mpr (hxn.trans_lt hlt), teichmuller_zero, zero_mul, sub_zero]
  · rw [map_sub, map_natCast, map_mul, et, hgi, hi, sub_self]


variable (p) in
/-- Density for any flat uniformizer of a finite extension of ℚp. -/
public theorem dense_algebraic_of_uniformizer (x : K)
    (L : IntermediateField ℚ_[p] (Cp p)) [FiniteDimensional ℚ_[p] L]
    (hx : x.sharp ∈ L) (hlt : ‖x.sharp‖ < 1)
    (hmax : ∀ z ∈ L, ‖z‖ < 1 → ‖z‖ ≤ ‖x.sharp‖) :
    Dense {y : K | IsAlgebraic (Subfield.closure ({x} : Set K)) y} := by
  apply criterion
  intro D _ _ h
  have hn : ‖x‖ ≤ 1 := by rw [← norm_sharp]; exact hlt.le
  exact good_uniformizer D L ⟨⟨x,h⟩, hn⟩ ⟨_,hlt.le⟩ rfl hx hlt hmax

end OAI.NumberTheory.Langlands.Tilt
