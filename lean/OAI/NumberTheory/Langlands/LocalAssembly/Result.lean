module

public import OAI.NumberTheory.Langlands.CFT.LocalAPI
public import OAI.NumberTheory.Langlands.ClosureHom.Res
public import OAI.NumberTheory.Langlands.Relative.Trace
public import OAI.NumberTheory.Langlands.LocalReciprocity.Reciprocity
public import OAI.NumberTheory.Langlands.LubinTower

import OAI.NumberTheory.Langlands.LocalAssembly.Arch
import OAI.NumberTheory.Langlands.LocalAssembly.Nonarch

/-!
# Conclusions from the local assembly

For any single arrow of local fields we can fit both concrete groups
into the same abstract Weil group. Thus one-field and two-field laws
from the atlas immediately apply.
-/

public section

namespace OAI.NumberTheory.Langlands.LocalAssembly

open Langlands

open Langlands.WeilAtlas Langlands.LocalWeil

variable [CFT.LocalFormation]

private theorem available {K L : LObj} (T : Atlas P K) (f : Arrow K L) :
    Available T f := by
  rcases LocalFld.dichotomy K with h | h
  · exact available_arch T f
  · exact available_na T f

private theorem concrete (K) : ∃ T : Atlas P K, ∃ p : Concrete T (.id K), p.Legit := by
  obtain ⟨T⟩ := exists_atlas P K
  obtain ⟨p, hp, -⟩ := available T (.id K)
  exact ⟨T, p, hp⟩

theorem criterion (K : Type) [NontriviallyNormedField K] [LocalFld K]
    (b : LocalWeil K →ₜ* Kˣ) :
    ClassCriterion K b ↔ b = classArith K := by
  obtain ⟨T, p, h⟩ := concrete (pack K)
  exact (h.criterion b).trans (by rw [h.eq])

theorem reciprocity : LocalReciprocity where
  isTopAb_classArith K _ _ := by
    obtain ⟨T, p, h⟩ := concrete (pack K)
    rw [← h.eq]
    exact p.pin.isTopAb
  localTime_classArith K _ _ x := by
    obtain ⟨T, p, h⟩ := concrete (pack K)
    rw [← h.eq]
    exact h.time x
  ordHom_classArith K _ _ _ x := ((criterion K _).mpr rfl).ord x
  classArith_map {K L} _ _ _ _ f hf x := by
    obtain ⟨T⟩ := exists_atlas P (pack K)
    let g : Arrow (pack K) (pack L) := ⟨f, hf⟩
    obtain ⟨p, h, h'⟩ := available T g
    rw [← h.eq, ← h'.eq]
    exact (p.strict g).cl_norm x
  ver_classArith {K L} _ _ _ _ f hf x := by
    obtain ⟨T⟩ := exists_atlas P (pack K)
    let g : Arrow (pack K) (pack L) := ⟨f, hf⟩
    obtain ⟨p, h, h'⟩ := available T g
    rw [← h.eq, ← h'.eq]
    exact (p.strict g).ver_cl x

theorem lubin : LubinLaw where
  fix_iff {K} _ _ _ {π x} hx {a σ} h n := by
    have := reciprocity
    obtain ⟨w, rfl, rfl⟩ := LocalReciprocity.exists_weil K a σ h
    obtain ⟨T, p, hp⟩ := concrete (pack K)
    rw [← hp.eq]
    exact fix_iff p.pin hx w n

/-- Recovery of the relative class: push out the extension
`W_L → W_K → Gal(f)` by the arithmetic class map on `W_L`. -/
theorem relative {K L : Type} [NontriviallyNormedField K] [LocalFld K]
    [NontriviallyNormedField L] [LocalFld L] (f : ClosureHom K L)
    (hf : Continuous f.base) (hg : f.base.IsGalois) :
    ∃ R : Relative
      ((f.res (f.base.finite_of_continuous_local hf) hg).comp (toGalois K).toMonoidHom)
      (CFT.unitAct f.base),
      R.cls = CFT.localFund f.base ∧ (∀ x, R.ψ (map f hf x) = classArith L x) ∧
      ∀ x, R.trace x = Units.map f.base.toMonoidHom (classArith K x) := by
  obtain ⟨T⟩ := exists_atlas P (pack K)
  let g : GArrow (pack K) (pack L) := ⟨⟨f, hf⟩, hg⟩
  obtain ⟨p, h, h'⟩ := available T g.toArrow
  rw [← h.eq, ← h'.eq]
  exact (p.strict g.toArrow).relative (g := g)

end OAI.NumberTheory.Langlands.LocalAssembly
