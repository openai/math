module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.EffDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Ring
public import OAI.NumberTheory.Transcendence.Geo.SA.EffEnum

/-!
# Effective period ring operations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open Set Filter Topology

open Geo KZ MeasureTheory

@[effect] theorem kz.coe : Can (INPUT z : periodRing, kz ↑z) := by
  eff_intro (z, h); eff_apply h

@[effect] theorem kz.mk : Can (ALL (z : ℂ) (h : z ∈ periodRing),
    kz z ⟶ₑ getE (⟨z, h⟩ : periodRing)) := by
  eff_intro z h a; eff_apply a

theorem kz.intro : Can (INPUT n, ALL (f : Space n → ℂ) (z : ℂ) (_ : Integrates f z),
    esa f ⟶ₑ kz z) := by
  eff_intro n f z h _
  eff_use n
  eff_split
  · eff
  · eff_use f
    eff_split
    · eff
    · exact h

/-- Eliminate `kz` to get the underlying map. -/
theorem kz.elim : Can (ALL z, kz z ⟶ₑ
    SOME (n : ℕ) (f : Space n → ℂ), ensureE (Integrates f z) (getE n ∧ₑ esa f)) := by
  eff_intro z a
  eff_obtain n (b) := a
  eff_obtain f h := b eff_snd
  eff_use n
  eff_use f
  eff_split
  · eff
  · exact h

variable [ESATheory]

theorem kz.mem (z : ℂ) : Can (kz z) ↔ z ∈ periodRing := by
  simp only [kz, can_eSome_iff, can_eBoth_iff, can_ensureE_iff]
  constructor
  · rintro ⟨n, _, f, h, hf⟩
    exact Integrates.mem h ((can_esa_iff (by eff) (by eff)).mp hf)
  · intro hz
    obtain ⟨n, f, hf, h⟩ := exists_integrates hz
    exact ⟨n, by eff, f, h, (can_esa_iff (by eff) (by eff)).mpr hf⟩

theorem kzFrac.mem (z : ℂ) : Can (kzFrac z) ↔ z ∈ periodField := by
  simp only [kzFrac, can_eSome_iff, can_ensureE_iff, can_eBoth_iff, kz.mem, mem_periodField_iff]
  exact ⟨fun ⟨x, y, h, hx, hy⟩ => ⟨x, hx, y, hy, h⟩, fun ⟨x, hx, y, hy, h⟩ => ⟨x, y, h, hx, hy⟩⟩

@[effect] theorem kz.mass : Can (INPUT n, esa (massF n)) := by
  classical
  unfold massF
  simp only [mem_Icc]
  esa_eff

@[effect] theorem kz.tensor : Can (INPUT n m,
    SAINPUT f : Space n → ℂ, SAINPUT g : Space m → ℂ, esa (tensorF f g)) := by
  unfold tensorF
  esa_eff

theorem kz.of_esa : Can (ALL z, esaC z ⟶ₑ kz z) := by
  eff_intro z _
  eff_apply kz.intro 0 _ _ (Integrates.scalar z 0)
  · eff
  · esa_eff

@[effect] theorem kz.zero : Can (kz 0) := by esa_eff [kz.of_esa]

@[effect] theorem kz.one : Can (kz 1) := by esa_eff [kz.of_esa]

@[effect] theorem kz.I : Can (kz Complex.I) := by esa_eff [kz.of_esa]

@[effect] theorem kz.neg : Can (ALL z, kz z ⟶ₑ kz (-z)) := by
  eff_intro' z
  eff_obtain n f hf := kz.elim z
  · eff
  eff_apply kz.intro n _ _ hf.neg
  · eff
  · esa_eff

@[effect] theorem kz.mul : Can (ALL z w, kz z ⟶ₑ kz w ⟶ₑ kz (z*w)) := by
  eff_intro' z w
  eff_obtain n f hf := kz.elim z
  · eff
  eff_obtain m g hg := kz.elim w
  · eff
  eff_apply kz.intro _ _ _ (hf.tensor hg)
  · eff
  · esa_eff

@[effect] theorem kz.add : Can (ALL z w, kz z ⟶ₑ kz w ⟶ₑ kz (z+w)) := by
  eff_intro' z w
  eff_obtain n f hf := kz.elim z
  · eff
  eff_obtain m g hg := kz.elim w
  · eff
  eff_apply kz.intro _ _ _ (hf.add hg)
  · eff
  · unfold addF; esa_eff

@[effect] theorem kz.ops : Can (ringOps periodRing) := by
  eff_split
  · eff_split
    · eff_split
      · eff_change kz 0; eff
      · eff_intro x y
        eff_change kz (x+y:ℂ)
        eff
    · eff_split
      · eff_change kz 1; eff
      · eff_intro x y
        eff_change kz (x*y:ℂ)
        eff
  · eff_intro x
    eff_change kz (-(x:ℂ))
    eff

theorem kz.lift : Can (ALL z, kz z ⟶ₑ FIND w : periodRing, w = z) := by
  eff_intro z h
  eff_use ⟨z, (kz.mem z).mp h.can⟩
  · eff
  · rfl

theorem kzAPI_from_exact (h : Can (ALL z : ℂ, exactC z ⟶ₑ esaC z)) : KZAPI where
  mem := kz.mem
  alg := by
    eff_intro' z
    eff_apply kz.of_esa
    eff_apply h
    eff
  neg := kz.neg
  mul := kz.mul
  add := kz.add
  ops := kz.ops
  lift := kz.lift
  frac := kzFrac.mem

theorem kzFrac.lift : Can (ALL z, kzFrac z ⟶ₑ FIND w : periodField, w = z) := by
  eff_intro z h
  eff_use ⟨z, (kzFrac.mem z).mp h.can⟩
  · eff_apply h
  · rfl

omit [ESATheory] in
theorem kzFrac.mk : Can (ALL x y, kz x ⟶ₑ kz y ⟶ₑ kzFrac (x/y)) := by
  eff_intro' x y
  eff_use x
  eff_use y
  eff_split
  · eff
  · rfl

theorem kzFrac.of_kz : Can (ALL z, kz z ⟶ₑ kzFrac z) := by
  eff_intro' z
  rw [← div_one z]
  eff [kzFrac.mk]

omit [ESATheory] in
theorem kzFrac.enum : Can (enumerate periodRing ⟶ₑ enumerate periodField) := by
  eff_intro _
  eff_enum fun p : periodRing × periodRing => ⟨_, mem_periodField_iff.mpr
    ⟨_, p.1.property, _, p.2.property, rfl⟩⟩
  · intro z
    obtain ⟨x, hx, y, hy, h⟩ := mem_periodField_iff.mp z.property
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), Subtype.ext h.symm⟩
  · eff
  · eff_intro p
    eff_change kzFrac (p.1/p.2:ℂ)
    eff [kzFrac.mk]

omit [ESATheory] in
@[effect] theorem kz.scalar [KZAPI] : Eff (algebraMap qbar periodRing) := by
  eff_intro (z, h)
  eff_change kz ↑z
  eff_apply KZAPI.alg
  eff_apply h

theorem kz.real : Can (INPUT n, SAINPUT f : Space n → ℝ,
    ALL _ : Integrable f, kz (∫ x, f x : ℝ)) := by
  eff_intro' n f hi
  eff_apply kz.intro _ _ _ (Integrates.real hi)
  · eff
  · esa_eff

theorem kz.set : Can (INPUT n, SAINPUT f : Space n → ℂ,
    ALL (s : Set (Space n)) (_ : IntegrableOn f s),
    esa (fun x => x ∈ s) ⟶ₑ kz (∫ x in s, f x)) := by
  classical
  eff_intro' n f s hi
  have hs : SA ∅ (fun x => x ∈ s) := by esa_sa
  have hm : MeasurableSet s := hs.qf.measurableSet
  eff_apply kz.intro n (s.indicator f) _ ⟨(integrable_indicator_iff hm).mpr hi, integral_indicator hm⟩
  · eff
  · esa_eff

end OAI.NumberTheory.Transcendence.Effective
