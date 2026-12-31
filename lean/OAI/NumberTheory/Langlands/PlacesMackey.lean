module

public import OAI.NumberTheory.Langlands.ClosureHom.Coset
public import OAI.NumberTheory.Langlands.PlacesGalois
public import OAI.RepresentationTheory.Langlands.MackeyCondition.Mackey
import OAI.NumberTheory.Langlands.Place.Prolongation
import OAI.NumberTheory.Langlands.ClosureHom.ClosureContinuous

/-!
# Local-global Mackey formula

Consider `f : K → L` of number fields, a place `v` of K and a place w over v:
```
K   --f--> L
|          |
g          a
↓          ↓
K_v --b--> L_w
```
Choose lifts to algebraic closures. Now commutativity is up to an element
`r` of `G_K`, a double coset representative. Using all places over v,
we obtain the group-theoretic Mackey condition on the rectangle of abs.
Galois groups.
-/

public section

namespace OAI.NumberTheory.Langlands

open RepresentationTheory.Langlands

variable {K L k l : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [NontriviallyNormedField k] [LocalFld k] [NontriviallyNormedField l] [LocalFld l]

namespace ClosureHom

variable (f : ClosureHom K L) (g : ClosureHom K k)
  (a : ClosureHom L l) (b : ClosureHom k l)

/-- Equation defining the coset representative in the Mackey formula. -/
@[expose] def IsLocRep (r : AbsGal K) : Prop :=
  ∀ x, b.bar (g.bar (r x)) = a.bar (f.bar x)

omit [NumberField K] [NumberField L] [LocalFld k] [LocalFld l] in
lemma exists_isLocRep (h : ∀ x, b.base (g.base x) = a.base (f.base x)) :
    ∃ r, f.IsLocRep g a b r := by
  obtain ⟨r, hr⟩ := exists_auto (b.comp g) (a.comp f) (RingHom.ext h)
  exact ⟨r, fun x => congrArg (fun j => j.bar x) hr⟩

namespace IsLocRep

variable {f g a b} {r : AbsGal K} (hr : f.IsLocRep g a b r)
include hr

omit [NumberField K] [NumberField L] [LocalFld k] [LocalFld l] in
lemma comm (s : AbsGal l) :
    g.galMap (b.galMap s) * r = r * f.galMap (a.galMap s) := by
  ext x
  apply g.bar.injective
  apply b.bar.injective
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, g.bar_galMap, b.bar_galMap,
    hr, hr, f.bar_galMap, a.bar_galMap]

omit [LocalFld k] [LocalFld l] in
lemma locEmb (y) :
    b.bar (f.locEmb g r y) = algebraMap l _ (a.base y) := by
  rw [locEmb_apply, hr, bar_emb, a.commutes]

lemma locPlace (hb : Continuous b.base) :
    f.locPlace g r = Place.ofLocal a.base := by
  refine Place.ext fun y => ?_
  rw [abv_locPlace, Place.abv_ofLocal,
    ← (b.isometry_bar hb).norm_map_of_map_zero (map_zero _), hr.locEmb, norm_algebraMap'']

lemma stabilizer (hg : DenseRange g.base) (ha : DenseRange a.base) (hb : Continuous b.base)
    {t : AbsGal k} {σ : AbsGal L} (h : g.galMap t * r = r * f.galMap σ) :
    ∃ s, b.galMap s = t ∧ a.galMap s = σ := by
  have haσ : σ ∈ Set.range a.galMap := by
    rw [a.mem_range_galMap_iff_norm ha]
    intro y
    obtain ⟨x, rfl⟩ := (f.bijective_bar f.finite).surjective y
    rw [← f.bar_galMap, ← hr, ← hr,
      ← AlgEquiv.mul_apply r, ← h, AlgEquiv.mul_apply, g.bar_galMap]
    simp only [(b.isometry_bar hb).norm_map_of_map_zero (map_zero _)]
    exact (isometry_smul _ t).norm_map_of_map_zero (smul_zero t) _
  obtain ⟨s, rfl⟩ := haσ
  exact ⟨s, g.galMap_injective_of_denseRange hg
    (mul_right_cancel ((hr.comm s).trans h.symm)), rfl⟩

lemma mem_range_iff (hg : DenseRange g.base) (ha : DenseRange a.base)
    (hb : Continuous b.base) (t : AbsGal k) :
    r⁻¹ * g.galMap t * r ∈ f.range ↔ t ∈ b.range := by
  rw [mul_assoc]
  constructor
  · rintro ⟨σ, h⟩
    obtain ⟨s, hs, -⟩ := hr.stabilizer hg ha hb (inv_mul_eq_iff_eq_mul.mp h.symm)
    exact ⟨s, hs⟩
  · rintro ⟨s, rfl⟩
    exact ⟨_, (inv_mul_eq_iff_eq_mul.mpr (hr.comm s)).symm⟩

end IsLocRep

lemma mackey (hg : DenseRange g.base)
    {ι : Type} (w : ι → Place L) (hi : Function.Injective w)
    (hs : ∀ u : Place L, u.restrict f.base = Place.ofLocal g.base → u ∈ Set.range w)
    (b : ∀ i, ClosureHom k (w i).Comp) (hb : ∀ i, Continuous (b i).base)
    (r : ι → AbsGal K) (hr : ∀ i, f.IsLocRep g (w i).loc (b i) (r i)) :
    MackeyCondition f.galMap.toMonoidHom g.galMap.toMonoidHom
      (fun i => (w i).loc.galMap.toMonoidHom) (fun i => (b i).galMap.toMonoidHom) r := by
  have he (i) : f.locPlace g (r i) = w i :=
    ((hr i).locPlace (hb i)).trans (w i).ofLocal_comp
  exact {
    comm i := (hr i).comm
    surj z := by
      obtain ⟨i, h⟩ := hs _ (f.restrict_locPlace g z)
      exact ⟨i, (f.locPlace_eq_iff g hg).mp ((he i).trans h)⟩
    distinct {i j _ _} h :=
      hi (((he i).symm.trans (f.locPlace_congr g h)).trans (he j))
    stabilizer {i _ _} :=
      (hr i).stabilizer hg (w i).denseRange_loc (hb i) }

end ClosureHom

namespace Place

lemma exists_isLocRep (f : ClosureHom K L) (v : Place K) (w : Place L)
    (h : w.restrict f.base = v) (b : ClosureHom v.Comp w.Comp)
    (hb : b.base = map f.base h) :
    ∃ r, f.IsLocRep v.loc w.loc b r :=
  f.exists_isLocRep v.loc w.loc b fun x => by rw [hb]; exact map_algebraMap ..

lemma mackey (f : ClosureHom K L) (v : Place K)
    {ι : Type} (w : ι → Place L) (hi : Function.Injective w)
    (hs : ∀ u : Place L, u.restrict f.base = v → u ∈ Set.range w)
    (b : ∀ i, ClosureHom v.Comp (w i).Comp) (hb : ∀ i, Continuous (b i).base)
    (r : ι → AbsGal K) (hr : ∀ i, f.IsLocRep v.loc (w i).loc (b i) (r i)) :
    MackeyCondition f.galMap.toMonoidHom v.loc.galMap.toMonoidHom
      (fun i => (w i).loc.galMap.toMonoidHom) (fun i => (b i).galMap.toMonoidHom) r :=
  f.mackey v.loc v.denseRange_loc w hi (fun u hu => hs u (hu.trans v.ofLocal_comp)) b hb r hr

end Place

namespace FinPlace

lemma mackey (f : ClosureHom K L) (v : FinPlace K)
    {ι : Type} (w : ι → FinPlace L) (hi : Function.Injective w)
    (hs : ∀ u : FinPlace L, u.restrict f.base = v → u ∈ Set.range w)
    (b : ∀ i, ClosureHom v.Comp (w i).Comp) (hb : ∀ i, Continuous (b i).base)
    (r : ι → AbsGal K) (hr : ∀ i, f.IsLocRep v.loc (w i).loc (b i) (r i)) :
    MackeyCondition f.galMap.toMonoidHom v.loc.galMap.toMonoidHom
      (fun i => (w i).loc.galMap.toMonoidHom) (fun i => (b i).galMap.toMonoidHom) r :=
  Place.mackey f v.toPlace (fun i => (w i).toPlace)
    (fun _ _ h => hi (Place.finite.inj h))
    (by
      rintro (u|u) h
      · obtain ⟨i, rfl⟩ := hs _ (Place.finite.inj h)
        exact ⟨i, rfl⟩
      · cases h)
    b hb r hr

end FinPlace

end OAI.NumberTheory.Langlands
