module

public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve.BranchedMaps
public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve.HodgeDecomposition
public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.ProjectiveLine

/-!
# Curve geometry results

For Paper 5 (iterated integrals).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve

open Analytic

attribute [local irreducible] DiffSpace.sections

/-- Consequences of the theory of compact Riemann surfaces.
Assembly node. -/
class Geometry : Prop extends Points, Hodge, Disk where
  genus_P1 : P1.curve.genus = 0
  /-- Riemann–Hurwitz bound (positive target genus). -/
  genus_bound {X Y : Curve} (hg : 0 < Y.genus)
      {f : X.X ⟶ Y.X} (hf : Nonconstant f) :
    degree f.pt * (Y.genus - 1) + 1 ≤ X.genus
  isIso_iff_degree {X Y : Curve} (f : X.X ⟶ Y.X) :
    IsIso f ↔ degree f.pt = 1
  /-- Finiteness. -/
  finite_maps (X Y : Curve) (hg : 2 ≤ Y.genus) :
    Set.Finite {f : X.X ⟶ Y.X | Nonconstant f}
  /-- All nonconstant holomorphic maps descend (hyperbolic target). -/
  descend {X Y : Curve} (hg : 2 ≤ Y.genus)
      {f : X.C → Y.C} (hf : ∀ x, HolAt f x) (nc : ∃ x x', f x ≠ f x') :
    ∃ p : X.X ⟶ Y.X, p.pt = f
  /-- Canonical embedding/double-cover consequence. -/
  scalar_formPull {X Y : Curve} (hg : 2 ≤ Y.genus)
      {f g : X.X ⟶ Y.X} (hf : Nonconstant f) (hn : Nonconstant g) (c : qbar) :
    (∀ a, formPull g a = c • formPull f a) →
      (c = 1 ∧ g = f) ∨
      (c = -1 ∧ Y.Hyper ∧ g = f ≫ Y.iota.hom)
  /-- Push of the duality tensor scales by degree. -/
  sharp_hMap {X Y : Curve} (f : X.X ⟶ Y.X) {k : Type} [Field k]
      (t : Module.Dual k (Y.H k)) :
    hMap k f ((X.sf k).sharp (t.comp (hMap k f))) =
      (degree f.pt : k) • (Y.sf k).sharp t

  hyper_iff_degree_two (Y : Curve) (hg : 2 ≤ Y.genus) :
    Y.Hyper ↔ ∃ p : Y.X ⟶ P1.curve.X, degree p.pt = 2
  iota_deck (Y : Curve) (hg : 2 ≤ Y.genus) (p : Y.C → P1.curve.C)
      (hp : ∀ x, HolAt p x) (hd : degree p = 2) :
    Y.Hyper ∧
    (∀ x y, p x = p y ↔ y = x ∨ y = Y.iota.hom.pt x) ∧
    (∀ x, mult p x ≠ 1 ↔ Y.iota.hom.pt x = x)
  card_mate (Y : Curve) (hg : 2 ≤ Y.genus) (h : Y.Hyper) :
    {x | Y.mate x = x}.ncard = 2*Y.genus+2
  hyper_of_two (Y : Curve) (hg : Y.genus = 2) : Y.Hyper
  hMap_iota (Y : Curve) (h : Y.Hyper) {R : Type} [CommRing R] (x : Y.H R) :
    hMap R Y.iota.hom x = -x

export Geometry
  (genus_P1 genus_bound isIso_iff_degree finite_maps descend scalar_formPull sharp_hMap
   hyper_iff_degree_two iota_deck card_mate hyper_of_two hMap_iota)

/-- Existence with simple branching, for fiber applications.
Assembly node. -/
class SimpleCover : Prop where
  exists_simple (Y : Curve) (x : Y.P) (d : ℕ) (hd : 2*Y.genus + 3 ≤ d) :
    ∃ p : Y.X ⟶ P1.curve.X, Nonconstant p ∧ degree p.pt = d ∧
      (∀ z, p.pt z = P1.infty ↔ z = Y.atC x) ∧
      (∀ z, p.pt z ≠ P1.infty → mult p.pt z ≤ 2) ∧
      (∀ z w, p.pt z = p.pt w → mult p.pt z ≠ 1 → mult p.pt w ≠ 1 → z = w)

export SimpleCover (exists_simple)

/-! ## Derived API -/

section

variable [Geometry] {X Y : Curve} {f g : X.X ⟶ Y.X}

lemma Nonconstant.hMap_surjective (hf : Nonconstant f)
    (k : Type) [Field k] [CharZero k] :
    Function.Surjective (hMap k f) := by
  intro x
  refine ⟨(degree f.pt : k)⁻¹ • (X.sf k).sharp (((Y.sf k).flat x).comp (hMap k f)), ?_⟩
  rw [map_smul, sharp_hMap, SurfaceForm.sharp_flat, inv_smul_smul₀]
  exact_mod_cast hf.branched.degree_pos.ne'

lemma Nonconstant.formPull_injective (hf : Nonconstant f) :
    Function.Injective (formPull f) := by
  intro a b h
  apply Y.per_injective
  refine LinearMap.ext fun x => ?_
  obtain ⟨y,rfl⟩ := hf.hMap_surjective ℂ x
  rw [per_hMap, per_hMap, h]

lemma Nonconstant.genus_le (hf : Nonconstant f) : Y.genus ≤ X.genus :=
  LinearMap.finrank_le_finrank_of_injective hf.formPull_injective

lemma Nonconstant.isIso (hf : Nonconstant f) (hg : 2 ≤ Y.genus)
    (hle : X.genus ≤ Y.genus) :
    IsIso f := by
  rw [isIso_iff_degree]
  have h := genus_bound (by omega) hf
  have hp := hf.branched.degree_pos
  by_contra! hn
  have := Nat.mul_le_mul_right (Y.genus - 1) (show 2 ≤ degree f.pt by omega)
  omega

lemma genus_iso (e : X.X ≅ Y.X) : X.genus = Y.genus :=
  (nonconstant_of_iso e.symm).genus_le.antisymm (nonconstant_of_iso e).genus_le

lemma finite_aut (Y : Curve) (hg : 2 ≤ Y.genus) :
    Finite (Y.X ≅ Y.X) :=
  have := (finite_maps Y Y hg).to_subtype
  Finite.of_injective
    (fun (e : Y.X ≅ Y.X) => (⟨e.hom, nonconstant_of_iso e⟩ :
      {f : Y.X ⟶ Y.X | Nonconstant f}))
    (fun _ _ h => Iso.ext (congrArg Subtype.val h))

lemma eq_of_formPull (hg : 2 ≤ Y.genus) (hf : Nonconstant f) (hn : Nonconstant g)
    (h : ∀ a, formPull f a = formPull g a) : f = g := by
  rcases scalar_formPull hg hn hf 1 (by simpa only [one_smul] using h) with h|h
  · exact h.2
  · exfalso
    have e := h.1
    norm_num at e

lemma neg_of_formPull (hg : 2 ≤ Y.genus) (hf : Nonconstant f) (hn : Nonconstant g)
    (h : ∀ a, formPull f a = - formPull g a) : Y.Hyper ∧ f = g ≫ Y.iota.hom := by
  rcases scalar_formPull hg hn hf (-1) (by simpa only [neg_smul, one_smul] using h) with h|h
  · exfalso
    have e := h.1
    norm_num at e
  · exact h.2

lemma eq_of_hMap (hg : 2 ≤ Y.genus) (hf : Nonconstant f) (hn : Nonconstant g)
    (h : hMap ℂ f = hMap ℂ g) : f = g :=
  eq_of_formPull hg hf hn (fun _ =>
    X.per_injective (LinearMap.ext fun _ => by rw [← per_hMap, ← per_hMap, h]))

lemma neg_of_hMap (hg : 2 ≤ Y.genus) (hf : Nonconstant f) (hn : Nonconstant g)
    (h : hMap ℂ f = - hMap ℂ g) : Y.Hyper ∧ f = g ≫ Y.iota.hom :=
  neg_of_formPull hg hf hn (fun _ =>
    X.per_injective (LinearMap.ext fun _ => by
      rw [map_neg, LinearMap.neg_apply, ← per_hMap, ← per_hMap, h, LinearMap.neg_apply, map_neg]))

lemma scalar_aut (Y : Curve) (hg : 2 ≤ Y.genus) (e : Y.X ≅ Y.X) (c : qbar)
    (h : ∀ a, formPull e.hom a = c • a) :
    (c = 1 ∧ e = .refl _) ∨ (c = -1 ∧ Y.Hyper ∧ e = Y.iota) := by
  have he (a : Y.Form) : formPull e.hom a = c • formPull (𝟙 Y.X) a := by
    rw [formPull_id, h]
  rcases scalar_formPull hg (f := 𝟙 Y.X)
    (nonconstant_of_iso (.refl _)) (nonconstant_of_iso e) c he with
    ⟨hc,he⟩ | ⟨hc,hY,he⟩
  · exact .inl ⟨hc, Iso.ext he⟩
  · exact .inr ⟨hc, hY, Iso.ext (he.trans (Category.id_comp _))⟩

omit [Geometry] in
lemma hyper_iso (e : X.X ≅ Y.X) :
    X.Hyper ↔ Y.Hyper := by
  suffices h : ∀ {A B : Curve}, (A.X ≅ B.X) → A.Hyper → B.Hyper from
    ⟨h e, h e.symm⟩
  intro A B i hA
  refine ⟨(i.symm.trans A.iota).trans i, fun a => ?_⟩
  change formPull ((i.inv ≫ A.iota.hom) ≫ i.hom) a = _
  rw [formPull_comp, formPull_comp, formPull_iota A hA, map_neg, ← formPull_comp,
      i.inv_hom_id, formPull_id]

lemma iota_sq (Y : Curve) (hg : 2 ≤ Y.genus) :
    Y.iota.hom ≫ Y.iota.hom = 𝟙 _ := by
  by_cases h : Y.Hyper
  · apply eq_of_formPull hg (nonconstant_of_iso (Y.iota.trans Y.iota))
      (nonconstant_of_iso (.refl _))
    intro a
    change formPull (Y.iota.hom ≫ Y.iota.hom) a = formPull (𝟙 _) a
    rw [formPull_id, formPull_comp, formPull_iota Y h, formPull_iota Y h, neg_neg]
  · rw [Y.iota_of_not_hyper h]
    exact Category.id_comp _

lemma mate_involutive (Y : Curve) (hg : 2 ≤ Y.genus) :
    Function.Involutive Y.mate := by
  intro x
  unfold mate
  rw [← SFT.pt_comp, Y.iota_sq hg, SFT.pt_id]

lemma finite_fixed (Y : Curve) (hg : 2 ≤ Y.genus) (h : Y.Hyper) :
    Set.Finite {x | Y.mate x = x} :=
  Set.finite_of_ncard_pos (by rw [Y.card_mate hg h]; omega)

lemma exists_fixed (Y : Curve) (hg : 2 ≤ Y.genus) (h : Y.Hyper) :
    ∃ x, Y.mate x = x :=
  show {x | Y.mate x = x}.Nonempty from
  Set.nonempty_of_ncard_ne_zero (by rw [Y.card_mate hg h]; omega)

lemma iota_ne_id (Y : Curve) (hg : 2 ≤ Y.genus) (h : Y.Hyper) :
    Y.iota.hom ≠ 𝟙 _ := by
  intro e
  apply (Set.infinite_univ (α := Y.P))
  refine (Y.finite_fixed hg h).subset ?_
  intro x _
  change Y.iota.hom.pt x = x
  rw [e, SFT.pt_id]

lemma fixed_algebraic (Y : Curve) (hg : 2 ≤ Y.genus) (h : Y.Hyper)
    {x : Y.C} (hx : Y.iota.hom.pt x = x) :
    x ∈ Set.range Y.atC :=
  algebraic_of_equal (Y.iota_ne_id hg h) x (by rw [hx,SFT.pt_id])

end

end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve
