module

public import OAI.NumberTheory.Langlands.FRep.Continuous
public import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Langlands.FRep.Char

/-! Extending connected types. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks

open Filter Topology

namespace Album

abbrev IdComp := Subgroup.connectedComponentOfOne

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

def turn (g : K) : IdComp K →* IdComp K :=
  let f := (MulAut.conj g).toMonoidHom
  have hc : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
  (f.comp (IdComp K).subtype).codRestrict _ (fun x => by
    have : f x.val ∈ connectedComponent (f 1) :=
      hc.image_connectedComponent_subset 1 ⟨x.val, x.property, rfl⟩
    rw [map_one] at this
    exact this)

lemma turn_mul (a b : K) (x : IdComp K) : turn (a*b) x = turn a (turn b x) := by
  ext
  change a*b*x.val*(a*b)⁻¹ = a*(b*x.val*b⁻¹)*a⁻¹
  simp [mul_assoc]

lemma turn_one (x : IdComp K) : turn (1 : K) x = x := by
  ext; change 1*x.val*(1 : K)⁻¹ = _; simp

variable (X : FRep ℂ (IdComp K))

/-- Type stabilizer (iso condition by character for simple X). -/
def stab : Subgroup K where
  carrier := {g | ∀ x, X.char x = X.char (turn g x)}
  one_mem' x := by rw [turn_one]
  mul_mem' {a b} ha hb x := by rw [turn_mul, ←ha, ←hb]
  inv_mem' {a} ha x := by
    symm
    rw [ha, ←turn_mul, mul_inv_cancel, turn_one]

lemma mem_stab (g : K) (hx : X.Simple) :
    g ∈ stab X ↔ X.Iso (X.comp (turn g)) := by
  rw [hx.iso_iff_char_eq, funext_iff]
  rfl

lemma id_le_stab : IdComp K ≤ stab X := by
  intro x hx y
  exact (X.char_conj ⟨x, hx⟩ y).symm

variable (K) in
/-- Type extension property. Stabilizer subgroup upstairs;
contains identity component (so preimage of component stabilizer).
Extension means restriction isomorphic to original. -/
def TakesTypes : Prop :=
  ∀ X : FRep ℂ (IdComp K), X.Simple → X.IsContinuous →
    ∃ Y : FRep ℂ (stab X), Y.IsContinuous ∧
      X.Iso (Y.comp (Subgroup.inclusion (id_le_stab X)))

variable {K₀ A B : Type} [Group K₀] [TopologicalSpace K₀]
  [Group A] [Group B] [TopologicalSpace B]

def LiftAlong (π : K₀ →* A) (i : B →* A) : Prop :=
  ∀ {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
    (d : D →* K₀) (f : D →* B) (_ : Continuous d) (_ : Continuous f)
    (_ : ∀ z, π (d z) = i (f z))
    (j : π.ker →* D) (_ : ∀ x : π.ker, d (j x) = x) (_ : ∀ x, f (j x) = 1)
    (X : FRep ℂ π.ker) (_ : X.IsContinuous) (_ : X.Simple)
    (_ : ∀ (z : D) (x y : π.ker), d z * x * (d z)⁻¹ = y → X.char x = X.char y),
    ∃ Y : FRep ℂ D, Y.IsContinuous ∧ X.Iso (Y.comp j)

variable (d : K →* K₀) (f : K →* B)

variable [CompactSpace K] [T2Space K₀] [DiscreteTopology B]

lemma compact_stab (cf : Continuous f) (ker : ∀ x, f x = 1 ↔ x ∈ IdComp K) :
    CompactSpace (stab X) := by
  apply isCompact_iff_compactSpace.mp
  let S := (stab X : Set K)
  have e : S = f ⁻¹' (f '' S) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
    rintro x ⟨y, hy, h⟩
    have h' := id_le_stab X ((ker (y⁻¹*x)).mp (by simp [h]))
    change x ∈ stab X
    simpa using (stab X).mul_mem hy h'
  exact (show IsClosed S by rw [e]; exact (isClosed_discrete _).preimage cf).isCompact

theorem takesTypes_of_liftAlong {π : K₀ →* A} {i : B →* A}
    (cd : Continuous d) (cf : Continuous f)
    (bij : Set.BijOn d (IdComp K) π.ker)
    (ker : ∀ x, f x = 1 ↔ x ∈ IdComp K)
    (comm : ∀ z, π (d z) = i (f z))
    (h : LiftAlong π i) :
    TakesTypes K := by
  intro X hs hc
  have := compact_stab X f cf ker
  have : CompactSpace (IdComp K) :=
    isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  let d' : IdComp K →* π.ker :=
    (d.comp (IdComp K).subtype).codRestrict _ (fun x => bij.1 x.property)
  let a := MulEquiv.ofBijective d' bij.bijective
  have ca : Continuous a.toEquiv := (cd.comp continuous_subtype_val).subtype_mk _
  let inv := a.symm.toMonoidHom
  have ci : Continuous inv := ca.homeoOfEquivCompactToT2.symm.continuous
  have left (x : π.ker) : d' (inv x) = x := a.apply_symm_apply x
  have eqd (x : π.ker) : d (inv x) = x := congrArg Subtype.val (left x)
  let inc := Subgroup.inclusion (id_le_stab X)
  obtain ⟨Y, cy, e⟩ := h (d.comp (stab X).subtype) (f.comp (stab X).subtype)
    (cd.comp continuous_subtype_val) (cf.comp continuous_subtype_val) (fun _ => comm _)
    (inc.comp inv) eqd (fun x => (ker _).mpr (inv x).property)
    (X.comp inv) (hc.comp _ ci) (hs.comp_of_surjective a.symm.surjective)
    (fun z x y he => by
      have t : turn z.val (inv x) = inv y := by
        apply Subtype.ext
        refine bij.2.1 (turn z.val (inv x)).property (inv y).property ?_
        change d (z.val * (inv x).val * z.val⁻¹) = _
        rw [map_mul, map_mul, map_inv, eqd, eqd]
        exact he
      exact (z.property (inv x)).trans (congrArg X.char t))
  refine ⟨Y, cy, hs.iso_iff_char_eq.mpr (funext fun x => ?_)⟩
  have hx : inv (d' x) = x := a.symm_apply_apply x
  exact (show X.char x = (Y.comp inc).char x from
    hx ▸ congrFun e.char (d' x))
