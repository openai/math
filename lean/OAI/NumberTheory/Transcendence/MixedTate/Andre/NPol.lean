module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NCohom
import OAI.NumberTheory.Transcendence.Geo.Proj.Chart

/-! # Polarities -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back

open Betti Function

lemma emb_exists (X : SP) : Nonempty X.Emb := by
  obtain ⟨ι,_,f,hf⟩ := (PSpace.isProjective_iff_rel X.alg).mp X.projective
  obtain ⟨i,_⟩ := PSpace.exists_mem_chart ((f.hom ≫ PSpace.relSnd _ _) Classical.ofNonempty)
  have : Nonempty ι := ⟨i⟩
  exact ⟨⟨ι, f, hf⟩⟩

variable {X Y : SP} {i : ℤ}

lemma pol_smul {e : X.Emb} {L : X.H ℚ 2} (p : e.Polarity L) (a : ℚ) (ha : a ≠ 0) :
    e.Polarity (a • L) := by
  obtain ⟨h,hh,rfl⟩ := p
  refine ⟨a • h, fun y => ?_, (map_smul _ a h).symm⟩
  obtain ⟨b,rfl⟩ := hh y
  exact ⟨b/a, by rw [smul_smul, div_mul_cancel₀ _ ha]⟩

variable [Kit]

lemma pol_exists (e : X.Emb) : ∃ L, e.Polarity L := by
  have := Kit.ranks.finite e.ι 2
  obtain ⟨h,hh⟩ := finrank_le_one_iff.mp
    ((Kit.ranks.finrank e.ι 2).trans_le (by split <;> decide))
  exact ⟨_, h, hh, rfl⟩

/-- Hodge–Riemann positivity input. -/
def Positive (L : X.H ℚ 2) : Prop :=
  ∃ g : Op, g.chi = 1 ∧ Polarizing X.dim L (fun i => g.act X i)

omit [Kit] in
lemma Positive.hl {L : X.H ℚ 2} (p : Positive L) : HL L := p.choose_spec.2.hl

lemma pol_rescale_positive {e : X.Emb} {L : X.H ℚ 2} (p : e.Polarity L) :
    ∃ a : ℚ, a ≠ 0 ∧ Positive (a • L) := by
  obtain ⟨h,hh,rfl⟩ := p
  obtain ⟨k,hk⟩ := Kit.positive e
  obtain ⟨a,rfl⟩ := hh k
  rw [map_smul] at hk
  change Positive _ at hk
  by_cases ha : a = 0
  · subst a
    rw [zero_smul] at hk
    have := hk.hl.zero
    exact ⟨1, one_ne_zero, (congrArg Positive (Subsingleton.elim ..)).mp hk⟩
  · exact ⟨a, ha, hk⟩

lemma pol_hl {e : X.Emb} {L : X.H ℚ 2} (p : e.Polarity L) : HL L := by
  obtain ⟨a,ha,q⟩ := pol_rescale_positive p
  simpa [inv_smul_smul₀ ha] using q.hl.smul (isUnit_iff_ne_zero.mpr (inv_ne_zero ha))

lemma pol_positive (e : X.Emb) : ∃ L, e.Polarity L ∧ Positive L := by
  obtain ⟨L,p⟩ := pol_exists e
  obtain ⟨a,ha,q⟩ := pol_rescale_positive p
  exact ⟨_, pol_smul p a ha, q⟩

lemma positive_exists (X : SP) : ∃ L : X.H ℚ 2, Positive L := by
  obtain ⟨L,_,p⟩ := pol_positive (emb_exists X).some
  exact ⟨L,p⟩

lemma bc (X : SP) (i : ℤ) : IsBaseChange ℂ (cx (X := X) (i := i)) :=
  (positive_exists X).choose_spec.choose_spec.2.bc i

lemma HL.cx' {L : X.H ℚ 2} (h : HL L) : HL (cx L) :=
  ((cupOp_extend _ _).hardLefschetz_baseChange (bc X)).mpr h

lemma finiteQ (X : SP) (i : ℤ) : Module.Finite ℚ (X.H ℚ i) :=
  (positive_exists X).choose_spec.choose_spec.2.finite i

attribute [local instance] finiteQ

lemma finiteC (X : SP) (i : ℤ) : Module.Finite ℂ (X.H ℂ i) :=
  Module.Finite.equiv (bc X i).equiv

lemma trace_exists (X : SP) : Nonempty X.Trace :=
  ⟨LinearEquiv.ofFinrankEq _ _
    ((positive_exists X).choose_spec.hl.top_rank.trans (Module.finrank_self ℚ).symm)⟩

lemma highQ (X : SP) (hi : 2 * (X.dim : ℤ) < i) : Subsingleton (X.H ℚ i) :=
  (positive_exists X).choose_spec.hl.high hi

lemma highC (X : SP) (hi : 2 * (X.dim : ℤ) < i) : Subsingleton (X.H ℂ i) :=
  (positive_exists X).choose_spec.hl.cx'.high hi

open scoped ComplexOrder in
lemma pdC {j : ℤ} (e : i + j = 2 * X.dim) {x : X.H ℂ i}
    (h : ∀ y, cupH e x y = 0) : x = 0 := by
  obtain rfl : j = 2 * (X.dim : ℤ) - i := by omega
  obtain ⟨L,g,_,p⟩ := positive_exists X
  by_contra hx
  have hy : conjH _ _ x ≠ 0 := fun he =>
    hx <| by rw [← conjH_conjH x, he, map_zero]
  obtain ⟨_, ⟨l,w,_,rfl⟩, hw⟩ := p.positive i
  have hh := hw _ hy
  rw [conjH_conjH, l.form_apply, cupOp_cup, h, map_zero, smul_zero] at hh
  exact lt_irrefl _ hh

lemma pdC_rat {j : ℤ} (e : i + j = 2 * X.dim) {x : X.H ℂ i}
    (h : ∀ y, cupH e x (cx y) = 0) : x = 0 := by
  apply pdC e
  intro y
  induction y using (bc X j).inductionOn with
  | tmul y => exact h y
  | add _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul _ _ ha => rw [map_smul, ha, smul_zero]

lemma pdQ {j : ℤ} (e : i + j = 2 * X.dim) {x : X.H ℚ i}
    (h : ∀ y, cupH e x y = 0) : x = 0 := by
  apply cx_inj
  rw [map_zero]
  exact pdC_rat e fun y => by rw [← cx_cup, h, map_zero]

omit [Kit] in
open scoped ComplexOrder in
lemma Positive.anisotropic {L : X.H ℚ 2} (p : Positive L)
    {w : X.H ℚ i →ₗ[ℚ] X.H ℚ (2 * X.dim - i)}
    (hw : (op X ℚ).Weyl X.dim L i w)
    {x : X.H ℚ i}
    (hx : ∀ g : Op, g.chi = 1 → g.act X i (cx x) = cx x)
    (h : cupH (show _ = 2 * (X.dim : ℤ) by omega) x (w x) = 0) :
    x = 0 := by
  obtain ⟨g,hg,p⟩ := p
  have eq : p.form i = p.hl.form w :=
    (p.lefForm i).unique ⟨_, _, hw, rfl⟩ (low X ℚ)
  by_contra he
  have pos := p.pos ((map_ne_zero_iff _ (cx_inj X i)).mpr he)
  rw [hx g hg, show conjH _ _ (cx x) = cx x from conjH_extendH_rat x] at pos
  unfold cx at pos
  rw [p.formC_extend, eq, p.hl.form_apply, cupOp_cup, h, map_zero, smul_zero,
    Rat.cast_zero] at pos
  exact lt_irrefl _ pos

end OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back
