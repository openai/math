module

public import OAI.NumberTheory.ShaFiniteness.Spec.Lifts
public import OAI.NumberTheory.ShaAV.Twist.Basic
import OAI.NumberTheory.ShaFiniteness.Pad.Global

/-!
# Branches and inertia components

Adapted from `ShaFiniteness.Spec` (especially `Term`, `Follow`).
Use as active branches the automorphisms fixing F, in a Galois
field containing F. They have positive density depending only on F,
not the period. They are inertia-invariant outside a fixed finite
set. On inactive branches feed zero arguments into the switches.
-/

@[expose] public section
noncomputable section

namespace SAV.Bridge

open OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits
open Spec (above covers_above Covers)
open scoped Classical

attribute [local instance] pads

variable {F K L : Amb} [NumberField K] {q : Nat.Primes}
variable {σ τ : Gal(K/ℚ)}

def active (F K : Amb) [NumberField K] : Finset Gal(K/ℚ) :=
  (Set.toFinite {σ | Fixes (above σ) F}).toFinset

lemma active_iff : σ ∈ active F K ↔ Fixes (above σ) F :=
  Set.Finite.mem_toFinset _

def branch (F : Amb) (σ : Gal(K/ℚ)) : fixer F :=
  if h : Fixes (above σ) F then ⟨above σ, h⟩ else 1

lemma branch_off (h : σ ∉ active F K) : branch F σ = 1 :=
  dif_neg (mt active_iff.mpr h)

lemma branch_on (h : σ ∈ active F K) : (branch F σ).val = above σ := by
  rw [branch, dif_pos (active_iff.mp h)]

lemma covers_branch (h : σ ∈ active F K) : Covers (branch F σ).val σ :=
  branch_on h ▸ covers_above σ

lemma active_via (le : F ≤ K) {g : AutC} (hc : Covers g σ) :
    σ ∈ active F K ↔ Fixes g F := by
  rw [active_iff]
  refine forall₂_congr fun x hx => ?_
  have : above σ x = g x := (covers_above σ ⟨x, le hx⟩).trans (hc _).symm
  rw [this]

lemma active_many [NumberField F] (le : F ≤ K) :
    Nat.card Gal(K/ℚ) ≤ Module.finrank ℚ F * (active F K).card := by
  let f (σ : Gal(K/ℚ)) := embC F (above σ)
  let g := Function.invFun f
  suffices h : Nat.card Gal(K/ℚ) ≤ Nat.card ((F →ₐ[ℚ] ℂ) × active F K) by
    rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := F →ₐ[ℚ] ℂ), AlgHom.card,
      Nat.card_eq_fintype_card (α := ↥(active F K)), Fintype.card_coe] at h
  refine Nat.card_le_card_of_surjective (fun t => g t.1 * t.2.val) (fun σ => ?_)
  let τ := g (f σ)
  have ht : f τ = f σ := Function.invFun_eq ⟨σ, rfl⟩
  have ha : τ⁻¹ * σ ∈ active F K :=
    (active_via le ((covers_above τ).inv.mul (covers_above σ))).mpr (embC_eq.mp ht)
  exact ⟨(f σ, ⟨_, ha⟩), mul_inv_cancel_left τ σ⟩

lemma active_both [NumberField F] (le : F ≤ K) (hu : Unram F q)
    {w : FinEmb K q} (hi : IsInertia w (σ * τ⁻¹)) :
    σ ∈ active F K ↔ τ ∈ active F K := by
  obtain ⟨e, rfl⟩ := padRes_surjective K q w
  obtain ⟨g, hg, hc⟩ := Spec.lift_inertia hi
  have hf := Pads.unram_iff_inertia.mp hu e g hg
  have hc' := hc.mul (covers_above τ)
  rw [inv_mul_cancel_right] at hc'
  rw [active_via le hc', active_iff]
  exact ⟨fun h => by simpa using hf.inv.mul h, hf.mul⟩

variable {X : Type*}

omit [NumberField K] in
lemma act_cover {A : Action F X} {x : X} (h : A.Defined K x) {g g' : fixer F}
    (hg : Covers g.val σ) (hg' : Covers g'.val σ) :
    A.act g x = A.act g' x :=
  h.act_congr fun y hy => (hg ⟨y, hy⟩).trans (hg' _).symm

lemma branch_inertia {A : Action F X} {x : X}
    [NumberField F] (le : F ≤ K) (hu : Unram F q)
    (h : A.Defined K x)
    (hfix : ∀ (e : Pad q) (g i : fixer F), g.val ∈ inertia e →
      A.act g (A.act i x) = A.act i x)
    {w : FinEmb K q} (hi : IsInertia w (σ * τ⁻¹)) :
    A.act (branch F σ) x = A.act (branch F τ) x := by
  obtain ⟨e, rfl⟩ := padRes_surjective K q w
  have hb := active_both le hu hi
  by_cases ha : τ ∈ active F K
  · obtain ⟨g, hg, hc⟩ := Spec.lift_inertia hi
    let i : fixer F := ⟨g, Pads.unram_iff_inertia.mp hu e g hg⟩
    rw [← hfix e i (branch F τ) hg, ← A.act_mul]
    have hc' := hc.mul (covers_branch ha)
    rw [inv_mul_cancel_right] at hc'
    exact act_cover h (covers_branch (hb.mpr ha)) hc'
  · rw [branch_off (mt hb.mp ha), branch_off ha]

variable [AddCommGroup X] {A : GAction F X}

/-- One horizontal and one vertical point on a twist. -/
structure Term (A : GAction F X) where
  T : Twist A
  hor : X
  ver : X

namespace Term

variable (t : Term A)

/-- Argument indexed by an ambient lift of the branch. -/
def arg (g : fixer F) : X := t.ver - t.T.act g⁻¹ t.hor

def z (σ : Gal(K/ℚ)) : X :=
  if σ ∈ active F K then t.arg (branch F σ) else 0

lemma z_off (h : σ ∉ active F K) : t.z σ = 0 :=
  if_neg h

lemma z_on (h : σ ∈ active F K) : t.z σ = t.arg (branch F σ) :=
  if_pos h

omit [NumberField K] in
lemma conjugate [IsGalois ℚ K] (h : t.T.Defined K t.hor) (g) :
    t.T.Defined K (t.T.act g t.hor) :=
  Ram.map_of_normal (K := K) g.val ▸ h.act g

omit [NumberField K] in
lemma arg_defined [IsGalois ℚ K]
    (h : t.T.Defined K t.hor) (v : t.T.Defined K t.ver) (g) :
    A.Defined K (t.arg g) :=
  v.sub_twist (t.conjugate h _)

/-- Variation within an inertia component requires ramification of
the horizontal field for this term. -/
lemma movement [NumberField F] (le : F ≤ K) (hu : Unram F q) (leL : L ≤ K)
    (h : t.T.Defined L t.hor)
    {e : Pad q} (hi : IsInertia (padRes K e) (σ * τ⁻¹)) (hne : t.z σ ≠ t.z τ) :
    τ ∈ active F K ∧ ∃ g ∈ inertia e, ¬ Fixes g L := by
  have hb := active_both le hu hi
  have ha : τ ∈ active F K := by
    by_contra ha
    exact hne ((t.z_off (mt hb.mp ha)).trans (t.z_off ha).symm)
  obtain ⟨g, hg, hc⟩ := Spec.lift_inertia hi
  refine ⟨ha, g, hg, fun hf => hne ?_⟩
  let i : fixer F := ⟨g, Pads.unram_iff_inertia.mp hu e g hg⟩
  have hc' := hc.mul (covers_branch ha)
  rw [inv_mul_cancel_right] at hc'
  have eq : t.T.act (branch F σ)⁻¹ t.hor =
      t.T.act (i * branch F τ)⁻¹ t.hor :=
    act_cover (h.mono leL) (covers_branch (hb.mpr ha)).inv hc'.inv
  rw [t.z_on (hb.mpr ha), t.z_on ha, arg, arg, eq, mul_inv_rev,
    t.T.act_mul, h i⁻¹ hf.inv]

/-- Variation within an inertia component matches the *untwisted*
variation of a point defined over the vertical localization. -/
lemma difference (h : t.T.Defined K t.hor)
    (hs : σ ∈ active F K) (ht : τ ∈ active F K)
    (e : Pad q) {g : fixer F} (hg : g.val ∈ inertia e) (hc : Covers g.val (σ⁻¹ * τ)) :
    let x := t.T.ctr e - t.T.act (branch F τ)⁻¹ t.hor
    t.z σ - t.z τ = A.act g x - x := by
  dsimp only
  have hc' := hc.mul (covers_branch ht).inv
  rw [mul_inv_cancel_right] at hc'
  have eq : t.T.act (g * (branch F τ)⁻¹) t.hor =
      t.T.act (branch F σ)⁻¹ t.hor := act_cover h hc' (covers_branch hs).inv
  rw [← t.T.sub_act, t.T.defined_ctr e g (fixes_padQ_of_inertia hg), ← t.T.act_mul, eq,
    t.z_on hs, t.z_on ht, arg, arg]
  abel

end Term

end SAV.Bridge
