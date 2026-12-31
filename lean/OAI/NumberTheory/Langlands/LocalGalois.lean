module

public import OAI.NumberTheory.Langlands.Place.Map
public import OAI.NumberTheory.Langlands.RingHom.Explicit
import OAI.NumberTheory.Langlands.PlacesMackey
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
import OAI.NumberTheory.Langlands.RingHom.Continuous

/-! Localizing a Galois extension yields a Galois extension. -/

public section

namespace OAI.NumberTheory.Langlands

open Langlands

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {f : K →+* L}

open Langlands.ClosureHom

lemma isGalois_loc {k l : Type}
    [NontriviallyNormedField k] [LocalFld k] [NontriviallyNormedField l] [LocalFld l]
    (g : K →+* k) (a : L →+* l) (b : k →+* l)
    (hf : f.IsGalois) (hg : DenseRange g) (ha : DenseRange a) (hb : Continuous b)
    (sq : ∀ x, b (g x) = a (f x)) :
    b.IsGalois := by
  have hn := ((of f).normal_range_iff (of f).finite).mpr hf
  obtain ⟨r, hr⟩ := (of f).exists_isLocRep (of g) (of a) (of b) sq
  have he : (of b).range = (of f).range.comap (of g).galMap := by
    ext t
    rw [← hr.mem_range_iff hg ha hb, Subgroup.mem_comap]
    constructor
    · exact fun h => by simpa [mul_assoc] using hn.conj_mem _ h r
    · exact fun h => by simpa using hn.conj_mem _ h r⁻¹
  apply ((of b).normal_range_iff (b.finite_of_continuous_local hb)).mp
  rw [he]
  exact hn.comap _

namespace Place

lemma isGalois_map (hf : f.IsGalois) {v : Place K} {w : Place L} (h : w.restrict f = v) :
    (map f h).IsGalois :=
  isGalois_loc (algebraMap K _) (algebraMap L _) _ hf v.denseRange w.denseRange
    (continuous_map f h) (map_algebraMap f h)

namespace CompAlgebra

open scoped CompAlgebra in
scoped instance [Algebra K L] [IsGalois K L] (v : Place K) (w : Place L)
    [h : Fact (w.restrict (algebraMap K L) = v)] :
    IsGalois v.Comp w.Comp :=
  (RingHom.isGalois_algebraMap _ _).mp (isGalois_map
    ((RingHom.isGalois_algebraMap _ _).mpr inferInstance) h.out)

end CompAlgebra
end Place
end OAI.NumberTheory.Langlands
