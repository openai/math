module

public import OAI.NumberTheory.Transcendence.Geo.Log.DivisorSpec
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
import OAI.NumberTheory.Transcendence.Geo.Ideal.Point

/-!
# Comparison with divisorial log structure

For SNC over fields, the label-generated log structure is the full
divisorial one. Locally, a germ invertible off the boundary divides a
power of the product of boundary equations. The latter are prime up to
discarding unit labels, so this suffices.
-/

public section

namespace OAI.NumberTheory.Transcendence.LogSch

open CategoryTheory AlgebraicGeometry Filter Topology
open Scheme Scheme.Hom IdealSheafData

variable {X : Scheme.{0}} {x : X} {ι : Type} {D : ι → X.IdealSheafData}

private abbrev off (D : ι → X.IdealSheafData) := {x : X | ∀ i, x ∉ (D i).support}

private lemma factor_mem {R : Type} [CommRing R] [IsDomain R] {z : ι → R}
    {M : Submonoid R}
    (h : ∀ i, IsUnit (z i) ∨ Prime (z i)) (hz : ∀ i, z i ∈ M)
    (hu : ∀ a : R, IsUnit a → a ∈ M)
    {a b : R} (hb : b ∈ Submonoid.closure (Set.range z)) (hd : a ∣ b) :
    a ∈ M := by
  induction hb using Submonoid.closure_induction_left generalizing a with
  | one => exact hu _ (isUnit_of_dvd_one hd)
  | mul_left p hp b _ ih =>
    obtain ⟨i,rfl⟩ := hp
    rcases h i with u|p
    · exact ih (hd.trans (by simpa using (mul_dvd_mul (u.dvd : z i ∣ 1) (dvd_refl b))))
    obtain ⟨c,e⟩ := hd
    rcases p.dvd_or_dvd (show z i ∣ a * c from ⟨_,e.symm⟩) with ⟨a',rfl⟩|⟨c',rfl⟩
    · exact mul_mem (hz i) (ih ((mul_dvd_mul_iff_left p.ne_zero).mp ⟨_,e⟩))
    · rw [mul_left_comm a] at e
      exact ih ⟨_,mul_left_cancel₀ p.ne_zero e⟩

private lemma divides [Fintype ι] {a : X.Os x} (ha : a ∈ divisorialSub X (off D) x)
    (z : ι → X.Os x) (hz : ∀ i, (D i).stalk x = Ideal.span {z i}) :
    ∃ n : ℕ, a ∣ (∏ i, z i) ^ n := by
  simp only [← Ideal.mem_span_singleton, ← Ideal.mem_radical_iff]
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨hP,h⟩
  by_contra hb
  obtain ⟨s,hs,rfl⟩ := X.exists_regAt a
  let y := (X.ptOs x).map (algebraMap _ P.ResidueField)
  have hgen : y.support ⤳ x :=
    ((X.ptOs x).specializes_support_map _).trans (by rw [pt.support_ptOs])
  have hy : y.support ∈ off D := by
    intro i
    have hi : z i ∉ P := fun hm => hb (P.mem_of_dvd
      (Finset.dvd_prod_of_mem z (Finset.mem_univ i)) hm)
    rw [← eval_ne_top_iff, not_ne_iff]
    dsimp only [y]
    rw [eval_map,eval_ptOs,hz,Ideal.map_span,Set.image_singleton,Ideal.span_singleton_eq_top]
    exact Ne.isUnit (mt Ideal.algebraMap_residueField_eq_zero.mp hi)
  have e := (mem_divisorialSub _ _ hs).mp ha
  have hu : IsUnit (s y.support) := (e.filter_mono hgen).self_of_nhds hy
  have : IsUnit (y.eval s) := hu.map y.evalOs
  dsimp only [y] at this
  rw [pt.eval_map_of_reg, pt.eval_ptOs] at this
  · exact this.ne_zero (Ideal.algebraMap_residueField_eq_zero.mpr (hP (Ideal.subset_span rfl)))
  · rwa [pt.support_ptOs]

variable {K : Type} [Field K] {f : X ⟶ Sp K}

private lemma label_prime (h : f.SNC D) (i : ι) (hx : x ∈ (D i).support) :
    ((D i).stalk x).IsPrime := by
  obtain ⟨y,rfl⟩ := (D i).range_subschemeι.ge hx
  have := (smoothIdeal_iff.mp (h.smoothIdeal_mem i)).1
  have := ((D i).subschemeι ≫ f).isDomain_os y
  have e := (D i).subschemeι.stalk_ker y
  rw [ker_subschemeι] at e
  rw [e]
  exact RingHom.ker_isPrime _

private lemma compare_sub (h : f.SNC D) (x : X) :
    divisorialSub X (off D) x = divisorsSub D x := by
  apply le_antisymm
  · intro a ha
    have := h.smooth
    have := f.isDomain_os x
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

theorem DivisorFacts.assemblyStep : DivisorFacts where
  equal h := by
    dsimp only [divisorial,ofDivisors]
    congr 1
    exact funext (compare_sub h)

end OAI.NumberTheory.Transcendence.LogSch
