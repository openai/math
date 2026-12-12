module

public import OAI.NumberTheory.Transcendence.PeriodRelations.GoodPair.Basic
public import OAI.NumberTheory.Transcendence.Geo.Log.Boundary
public import OAI.NumberTheory.Transcendence.Geo.Log.OpenSpec
public import Mathlib.RingTheory.RegularLocalRing.Defs

import all OAI.NumberTheory.Transcendence.Geo.Log.DivisorProof -- reuse local algebra lemmas below
import OAI.NumberTheory.Transcendence.Geo.Log.OpenProof
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
import OAI.NumberTheory.Transcendence.Geo.Ideal.Point

/-!
# Good pairs over regular bases

For SNC over regular rings, the label-generated log structure is the full
divisorial one. This extends Geo.Log.DivisorProof, which works over fields.
-/

namespace OAI.NumberTheory.Transcendence.PeriodRelations.GoodPair

open CategoryTheory AlgebraicGeometry Filter Topology LogSch

section

open Scheme Scheme.Hom IdealSheafData

variable {X : Scheme.{0}} {x : X} {ι : Type} {D : ι → X.IdealSheafData}
variable {R : Type} [CommRing R] [IsRegularRing R] {f : X ⟶ Sp R}

private lemma domain_os (f : X ⟶ Sp R) [Smooth f] (x : X) : IsDomain (X.Os x) :=
  have : IsRegularLocalRing ((Sp R).Os (f x)) := by
    let p : PrimeSpectrum R := f x
    let : Algebra R ((structurePresheafInCommRingCat (CommRingCat.of R)).stalk p) :=
      StructureSheaf.stalkAlgebra _ p
    exact IsRegularLocalRing.of_ringEquiv (StructureSheaf.stalkIso R p).toRingEquiv
  have := (f.smoothAt x).regular
  IsRegularLocalRing.isDomain _

private lemma label_prime (h : f.SNC D) (i : ι) (hx : x ∈ (D i).support) :
    ((D i).stalk x).IsPrime := by
  obtain ⟨y,rfl⟩ := (D i).range_subschemeι.ge hx
  have := (smoothIdeal_iff.mp (h.smoothIdeal_mem i)).1
  have := domain_os ((D i).subschemeι ≫ f) y
  have e := (D i).subschemeι.stalk_ker y
  rw [ker_subschemeι] at e
  rw [e]
  exact RingHom.ker_isPrime _

private lemma compare_sub (h : f.SNC D) (x : X) :
    divisorialSub X (off D) x = divisorsSub D x := by
  apply le_antisymm
  · intro a ha
    have := h.smooth
    have := domain_os f x
    have := h.finite
    let := Fintype.ofFinite ι
    choose z hn hz using (h.sncAt x).principal
    obtain ⟨n,hb⟩ := divides ha z hz
    refine factor_mem (z := z) ?_ ?_ (fun _ => mem_divisorsSub_of_isUnit D) ?_ hb
    · intro i
      by_cases hx : x ∈ (D i).support
      · right
        rw [← Ideal.span_singleton_prime (nonZeroDivisors.ne_zero (hn i)), ← hz]
        exact label_prime h i hx
      · left
        simpa [mem_support_iff_stalk_ne_top,hz,Ideal.span_singleton_eq_top] using hx
    · exact fun i => mem_divisorsSub_of_fg D (mem_monomials D i) (h.fg i) (hz i)
    · exact pow_mem (prod_mem (fun i _ => Submonoid.subset_closure (Set.mem_range_self (f := z) i))) _
  · rintro _ ⟨I,hI,s,hs,rfl,e⟩
    rw [mem_divisorialSub X _ hs]
    filter_upwards [hs.eventually,e.eventually_nhds] with y hy ey
    intro ho
    exact trivialAt_ofDivisors D ho ⟨s y,I,hI,s,hy,rfl,ey⟩

public lemma divisorial_eq (h : f.SNC D) :
    (divisorial X {x | ∀ i, x ∉ (D i).support}).log = (ofDivisors D).log := by
  dsimp only [divisorial, ofDivisors]
  congr 1
  exact funext (compare_sub h)

end

section

variable {K L : Type} [CommRing K] [CommRing L] [IsRegularRing K] [IsRegularRing L]

public lemma boundary (X : GoodPair (Sp K)) : X.family.Boundary X.D := by
  refine ⟨X.snc, ?_⟩
  change Eq (α := PrelogSh X.bar.X.𝒪)
    (divisorial X.bar.X (Set.range X.j.hom)).log (ofDivisors X.D).log
  have e : Set.range X.j.hom = {x | ∀ i, x ∉ (X.D i).support} := Set.ext X.range
  rw [e]
  exact divisorial_eq X.snc

public lemma cart_log_isBC (X : GoodPair (Sp K)) (u : Sp L ⟶ Sp K) : (X.cart u).log.IsBC :=
  ⟨(X.baseChange u).boundary.strict X.boundary (X.cart u).log.hom (fun _ => rfl),
    unitsMap_strict u, (X.cart u).bar.pb⟩

end

variable {K : Type} [Field K] [CharZero K]

public lemma qiso_open (X : GoodPair (Sp K)) :
    (X.logJ.eval DiffSpace.derived).Qiso := by
  have : IsOpenImmersion X.logJ.hom.hom := inferInstanceAs (IsOpenImmersion X.j.hom)
  exact X.boundary.qiso_open X.logJ X.logJ_strict X.range

end OAI.NumberTheory.Transcendence.PeriodRelations.GoodPair
