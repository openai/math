module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformVSpec

/-!
# Capturing finite subsets in charts

We build bounded nice subrings of Ω. The invariant `Capture`, for a
subset of Ω, says any finite subset can be captured in a subring
that's a nice chart, inside a given subfield. This file includes
`Capture.exists_local`: a capturable set is contained in a capturable
local ring (closed under inverting elements of absolute value 1).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.V

variable {R Ω Γ : Type} [CommRing R] [Field Ω] [LinearOrderedCommGroupWithZero Γ]

/-- Integral elements in F. -/
def plus (v : Valuation Ω Γ) (F : Subfield Ω) : Subring Ω :=
  F.toSubring ⊓ v.integer

lemma mem_plus {v : Valuation Ω Γ} {F : Subfield Ω} {x : Ω} :
    x ∈ plus v F ↔ x ∈ F ∧ v x ≤ 1 := Iff.rfl

lemma plus_mono (v : Valuation Ω Γ) {F E : Subfield Ω} (h : F ≤ E) :
    plus v F ≤ plus v E := fun _ hx => ⟨h hx.1, hx.2⟩

def LocalRingIn (v : Valuation Ω Γ) (A : Subring Ω) : Prop :=
  ∀ x ∈ A, v x = 1 → x⁻¹ ∈ A

lemma plus_local (v : Valuation Ω Γ) (F : Subfield Ω) : LocalRingIn v (plus v F) :=
  fun _ hx e => ⟨F.inv_mem hx.1, show v _ ≤ 1 by rw [map_inv₀, e, inv_one]⟩

def Charted (ρ : R →+* Ω) (A : Subring Ω) : Prop :=
  ∃ f : R →+* A, A.subtype.comp f = ρ ∧ Nice (Sp.map f)

def Capture (ρ : R →+* Ω) (v : Valuation Ω Γ) (F : Subfield Ω) (s : Set Ω) : Prop :=
  ∀ t : Set Ω, t ⊆ s → t.Finite → ∃ A : Subring Ω,
    Charted ρ A ∧ A ≤ plus v F ∧ t ⊆ A

variable {ρ : R →+* Ω} {v : Valuation Ω Γ} {F E : Subfield Ω} {s t : Set Ω}
    {A : Subring Ω}

variable {B : Type} [CommRing B]

lemma charted_range (g : R →+* B) (h : Nice (Sp.map g))
    (η : B →+* Ω) (inj : Function.Injective η) (w : η.comp g = ρ) :
    Charted ρ η.range := by
  refine ⟨η.rangeRestrict.comp g, w, ?_⟩
  have : Etale (Sp.map η.rangeRestrict) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (show η.rangeRestrict.Etale from
      RingHom.Etale.of_bijective ⟨fun _ _ e => inj (congrArg Subtype.val e),
        η.rangeRestrict_surjective⟩)
  rw [Sp.map_comp]
  exact Nice.etale _ h

lemma charted_base (inj : Function.Injective ρ) : Charted ρ ρ.range :=
  charted_range (RingHom.id R) (by rw [Sp.map_id]; exact .base) ρ inj rfl

lemma Charted.base_le (h : Charted ρ A) : ρ.range ≤ A := by
  obtain ⟨g, rfl, _⟩ := h
  rintro _ ⟨x, rfl⟩
  exact (g x).2

/-- Enlarge the chart to any nice extension. -/
lemma Charted.enlarge (h : Charted ρ A) (f : A →+* B)
    (nice : ∀ π : Sp A ⟶ Sp R, Nice π → Nice (Sp.map f ≫ π))
    (η : B →+* Ω) (inj : Function.Injective η) (w : ∀ x, η (f x) = (x : Ω)) :
    Charted ρ η.range ∧ A ≤ η.range := by
  obtain ⟨g, rfl, hg⟩ := h
  exact ⟨charted_range (f.comp g) (by rw [Sp.map_comp]; exact nice _ hg) η inj
    (RingHom.ext (fun x => w (g x))), fun x hx => ⟨_, w ⟨x, hx⟩⟩⟩

lemma Charted.localize (h : Charted ρ A) (f : A →+* B)
    (η : B →+* Ω) (inj : Function.Injective η) (w : ∀ x, η (f x) = (x : Ω))
    (bounded : ∀ b, η b ∈ plus v F)
    (d : B) (hd : v (η d) = 1)
    (het : ((algebraMap B (Localization.Away d)).comp f).Etale) :
    ∃ C : Subring Ω, Charted ρ C ∧ C ≤ plus v F ∧ A ≤ C ∧ η.range ≤ C ∧ (η d)⁻¹ ∈ C := by
  have ne : η d ≠ 0 := fun e => by simp [e] at hd
  let g := algebraMap B (Localization.Away d)
  let i : Localization.Away d →+* Ω := IsLocalization.Away.lift d (isUnit_iff_ne_zero.mpr ne)
  have e (b) : i (g b) = η b := IsLocalization.Away.lift_eq ..
  have unit : IsUnit (g d) := IsLocalization.Away.algebraMap_isUnit d
  have ii : Function.Injective i := by
    refine (injective_iff_map_eq_zero _).mpr (fun x hx => ?_)
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj d x
    have : b = 0 := inj (by rw [← e, ← hb, map_mul, hx, zero_mul, map_zero])
    rw [this, map_zero] at hb
    exact (unit.pow n).mul_left_eq_zero.mp hb
  have : Etale (Sp.map (g.comp f)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr het
  obtain ⟨hc, ha⟩ := h.enlarge (g.comp f) (fun _ => Nice.etale _) i ii (fun x =>
    (e (f x)).trans (w x))
  refine ⟨i.range, hc, ?_, ha, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj d x
    have eq : i x = η b * (η d)⁻¹ ^ n := by
      rw [← e b, ← hb, map_mul, map_pow, e, mul_assoc, ← mul_pow]
      simp [ne]
    rw [eq]
    exact mul_mem (bounded b) (pow_mem (plus_local v F _ (bounded d) hd) n)
  · rintro _ ⟨b, rfl⟩
    exact ⟨_, e b⟩
  · obtain ⟨x, hx⟩ := isUnit_iff_exists_inv.mp unit
    exact ⟨x, Eq.symm (inv_eq_of_mul_eq_one_right (by rw [← e, ← map_mul, hx, map_one]))⟩

lemma Charted.inv (h : Charted ρ A) (hb : A ≤ plus v F)
    {x : Ω} (hx : x ∈ A) (hv : v x = 1) :
    ∃ C : Subring Ω, Charted ρ C ∧ C ≤ plus v F ∧ A ≤ C ∧ x⁻¹ ∈ C := by
  obtain ⟨C, hc, he, ha, -, hy⟩ := h.localize (RingHom.id A) A.subtype Subtype.val_injective
    (fun _ => rfl) (fun a => hb a.2) ⟨x, hx⟩ hv (by
      rw [RingHom.comp_id, RingHom.etale_algebraMap]
      infer_instance)
  exact ⟨C, hc, he, ha, hy⟩

open Set

lemma Charted.capture (h : Charted ρ A) (hb : A ≤ plus v F) : Capture ρ v F A :=
  fun _ ht _ => ⟨A, h, hb, ht⟩

namespace Capture

lemma mono (h : Capture ρ v F s) (ht : t ⊆ s) : Capture ρ v F t :=
  fun _ hu => h _ (hu.trans ht)

lemma le (h : Capture ρ v F s) : s ⊆ plus v F := by
  intro x hx
  obtain ⟨A, -, ha, hs⟩ := h {x} (singleton_subset_iff.mpr hx) (finite_singleton x)
  exact ha (hs rfl)

lemma union (h : Capture ρ v F s) {u : Set Ω} (hu : u ⊆ s) (hf : u.Finite)
    (ext : ∀ A : Subring Ω, Charted ρ A → A ≤ plus v F → u ⊆ A →
      ∃ C : Subring Ω, Charted ρ C ∧ C ≤ plus v E ∧ A ≤ C ∧ t ⊆ C) :
    Capture ρ v E (s ∪ t) := by
  intro w hw hwf
  obtain ⟨A, ha, hb, hs⟩ := h (w ∩ s ∪ u) (union_subset inter_subset_right hu)
    ((hwf.inter_of_left _).union hf)
  obtain ⟨C, hc, he, hac, ht⟩ := ext A ha hb (fun _ hx => hs (.inr hx))
  refine ⟨C, hc, he, fun x hx => ?_⟩
  exact (hw hx).elim (fun hxs => hac (hs (.inl ⟨hx, hxs⟩))) (fun hxt => ht hxt)

theorem exists_local (h : Capture ρ v F s) :
    ∃ A : Subring Ω, Capture ρ v F A ∧ LocalRingIn v A ∧ s ⊆ A := by
  obtain ⟨m, hsm, hm⟩ : ∃ m, s ⊆ m ∧ Maximal (Capture ρ v F) m :=
    zorn_subset_nonempty {m | Capture ρ v F m} (fun c sub ch ne => by
      refine ⟨⋃₀ c, ?_, fun _ ht => subset_sUnion_of_mem ht⟩
      intro t ht hf
      obtain ⟨u, hu, htu⟩ := ch.directedOn.exists_mem_subset_of_finite_of_subset_sUnion ne hf ht
      exact sub hu _ htu hf) s h
  have sealm {x : Ω} (t : Set Ω) (ht : t ⊆ m) (hf : t.Finite)
      (ext : ∀ A : Subring Ω, t ⊆ A → x ∈ A) : x ∈ m := by
    have cap : Capture ρ v F (m ∪ {x}) :=
      hm.1.union ht hf (fun A ha hb hs => ⟨A, ha, hb, le_rfl,
        singleton_subset_iff.mpr (ext A hs)⟩)
    exact hm.2 cap subset_union_left (.inr rfl)
  let A : Subring Ω :=
    { carrier := m
      zero_mem' := sealm ∅ (empty_subset _) finite_empty (fun _ _ => zero_mem _)
      one_mem' := sealm ∅ (empty_subset _) finite_empty (fun _ _ => one_mem _)
      neg_mem' := fun {x} hx => sealm {x} (singleton_subset_iff.mpr hx) (by simp)
        (fun _ hs => neg_mem (hs rfl))
      add_mem' := fun {x y} hx hy => sealm {x, y} (pair_subset_iff.mpr ⟨hx, hy⟩) (by simp)
        (fun _ hs => add_mem (hs (by simp)) (hs (by simp)))
      mul_mem' := fun {x y} hx hy => sealm {x, y} (pair_subset_iff.mpr ⟨hx, hy⟩) (by simp)
        (fun _ hs => mul_mem (hs (by simp)) (hs (by simp))) }
  refine ⟨A, hm.1, ?_, hsm⟩
  intro x hx hv
  have cap : Capture ρ v F (m ∪ {x⁻¹}) := by
    refine hm.1.union (singleton_subset_iff.mpr (show x ∈ m from hx)) (finite_singleton _) ?_
    intro B hb he hs
    obtain ⟨C, hc, hh, hbc, hy⟩ := hb.inv he (hs rfl) hv
    exact ⟨C, hc, hh, hbc, singleton_subset_iff.mpr hy⟩
  exact hm.2 cap subset_union_left (.inr rfl)

end Capture

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.V
