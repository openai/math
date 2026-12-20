module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Line
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import OAI.NumberTheory.Transcendence.Geo.Ideal.Map
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension

/-!
# Extending lines over locally factorial schemes

A closure lemma by colon ideals. We deduce Picard surjectivity
to a dense open carrying an ample line. Also injectivity for
complement an integral principal divisor.
-/

public section

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped nonZeroDivisors
namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.Duality

open Scheme.IdealSheafData

section Ring

variable {R : Type} [CommRing R]

lemma exists_span_colon [UniqueFactorizationMonoid R] (a : R) (I : Ideal R) :
    ∃ x, (Ideal.span {a}).quotBy I = Ideal.span {x} := by
  let J := (Ideal.span {a}).quotBy I
  obtain ⟨x,hx,h⟩ := (UniqueFactorizationMonoid.toWellFounded (α := R)).has_min J ⟨0,J.zero_mem⟩
  refine ⟨x, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))⟩
  let := UniqueFactorizationMonoid.toGCDMonoid R
  intro y hy
  apply Ideal.mem_span_singleton.mpr
  suffices x ∣ gcd x y from this.trans (gcd_dvd_right x y)
  by_contra nd
  refine h _ ?_ (dvdNotUnit_of_dvd_of_not_dvd (gcd_dvd_left x y) nd)
  apply Ideal.mem_quotBy.mpr
  intro b hb
  apply Ideal.mem_span_singleton.mpr
  refine dvd_trans (dvd_gcd ?_ ?_) (gcd_mul_right' b x y).dvd
  · exact Ideal.mem_span_singleton.mp (Ideal.mem_quotBy.mp hx b hb)
  · exact Ideal.mem_span_singleton.mp (Ideal.mem_quotBy.mp hy b hb)

private lemma colons_le {A I : Ideal R} (ha : PrincipalCartier A)
    (hi : PrincipalCartier I) (h : A ≤ I) : A.quotBy (A.quotBy I) ≤ I := by
  have q : PrincipalCartier (A.quotBy I) :=
    hi.of_mul (by rwa [hi.mul_quotBy h])
  apply q.mul_le_mul_iff.mp
  rw [mul_comm _ I, hi.mul_quotBy h, mul_comm]
  exact Ideal.quotBy_mul_le

end Ring

section Closure

variable {X Y : Scheme.{0}}

/-- Closure as double-colon locally. For a regular local equation a belonging
to the closure ideal, we can use the double-colon wrt (a) as an envelope.
This is principal (colon in UFD), agrees on the open (principal Cartier
cancellation), so already the closure. -/
lemma closure_cartier [IsLocallyNoetherian X] (j : Y ⟶ X)
    [IsOpenImmersion j] [QuasiCompact j] (hd : j.ker = ⊥)
    (hX : ∀ x, IsDomain (X.Os x)) (hf : ∀ x, UniqueFactorizationMonoid (X.Os x))
    {I : Y.IdealSheafData} (h : I.IsCartier) : (I.map j).IsCartier := by
  have hc : ((I.map j).comap j).IsCartier := by rwa [I.comap_map]
  refine isCartier_of_comap j hd hc (fg _) ?_
  intro x
  let J := (I.map j).stalk
  by_cases hb : J x = ⊥
  · exact ⟨0, hb.trans (by simp)⟩
  obtain ⟨a,ha,an⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨s,hs,rfl⟩ := X.exists_regAt a
  let A (z) := Ideal.span {s z}
  let B (z) := (A z).quotBy ((A z).quotBy (J z))
  have ja : FGAt x J := (fg _).fgAt _
  have aa : FGAt x A := fgAt_span_singleton hs
  have ba : FGAt x B := aa.quotBy (aa.quotBy ja)
  have g : ∀ᶠ z in 𝓝 x, PrincipalCartier (A z) ∧ A z ≤ J z := by
    have ann := ((fgAt_bot x).quotBy aa).eventually_eq (fgAt_bot x)
      ((Ideal.bot_quotBy_span_eq_bot _).mpr (mem_nonZeroDivisors_of_ne_zero an))
    filter_upwards [ann, ja.qcAt.eventually_mem hs ha] with z hz hj
    exact ⟨⟨_, (Ideal.bot_quotBy_span_eq_bot _).mp hz, rfl⟩,
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hj)⟩
  suffices J x = B x by
    change ∃ t, J x = _
    rw [this]
    exact exists_span_colon _ _
  apply le_antisymm
  · apply Ideal.le_quotBy_iff.mpr
    rw [mul_comm]
    exact Ideal.quotBy_mul_le
  intro b hb
  obtain ⟨t,ht,rfl⟩ := X.exists_regAt b
  apply (mem_stalk_map_iff I j ht).mpr
  filter_upwards [tendsto_comap.eventually g, tendsto_comap.eventually
    (ba.qcAt.eventually_mem ht hb)] with y hy hm
  have pc : PrincipalCartier (J (j y)) :=
    .of_map _ (j.bijective_mapOs y) (by rw [← stalk_comap]; exact hc.principal y)
  exact stalk_map_le I j y (colons_le hy.1 pc hy.2 hm)

end Closure

variable {X Y : Scheme.{0}}

lemma iso_of_span {L M : X.Line} {s t : X.Raw}
    (hs : L.Reg s) (hn : ∀ x, s x ∈ (X.Os x)⁰)
    (ht : M.Reg t) (he : ∀ x, Ideal.span {s x} = Ideal.span {t x}) :
    L.Isomorphic M := by
  choose a ha hit using fun x => exists_unit_of_span_eq (hn x) (he x)
  obtain ⟨u,rfl⟩ := (show IsUnit (a : X.Raw) from Pi.isUnit_iff.mpr ha)
  apply LineBundle.isomorphic_iff.mpr
  refine ⟨u, (div_eq_iff_eq_mul.mp ?_).symm⟩
  apply LineBundle.Reg.eq_principalLine
  apply hs.div hn
  rw [mul_div_cancel, mul_comm s, show u.val * s = t from funext hit]
  exact ht

lemma regular_of_generic [IsIntegral X] {L : X.Line} {s : X.Raw}
    (h : L.Reg s) (hn : IsUnit (s (genericPoint X))) (x : X) :
    s x ∈ (X.Os x)⁰ := by
  apply mem_nonZeroDivisors_of_ne_zero
  intro hx
  exact hn.ne_zero (mem_of_mem_nhds (s := {y | s y = 0}) ((genericPoint_specializes x)
    ((h x).eventuallyEq (L.regAt_zero x) hx)))

section PicSurj

variable [IsLocallyNoetherian X] [IsIntegral X] [IsIntegral Y]
  (j : Y ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
  (hd : j.ker = ⊥) (hf : ∀ x, UniqueFactorizationMonoid (X.Os x))
include hd hf

lemma line_extend_of_gg (L : Y.Line) (hl : L.GloballyGenerated) :
    ∃ M, L.Isomorphic (j.lineMap M) := by
  obtain ⟨s,hs,hsg⟩ := hl (genericPoint Y)
  have sn := regular_of_generic hs hsg
  obtain ⟨I,e⟩ := exists_ideal_line hs
  have cv := closure_cartier j hd (fun _ => inferInstance) hf (isCartier_line hs sn e)
  obtain ⟨M,t,ht,et⟩ := cv.exists_line
  refine ⟨M, iso_of_span hs sn (ht.pull j) ?_⟩
  intro y
  rw [← e]
  have g := stalk_comap (I.map j) j y
  rw [I.comap_map, et, Ideal.map_span, Set.image_singleton] at g
  exact g

lemma line_extend (ha : ∃ L : Y.Line, L.IsAmple) (L : Y.Line) :
    ∃ M, L.Isomorphic (j.lineMap M) := by
  obtain ⟨D,hD⟩ := ha
  obtain ⟨n,h1,h2⟩ := (hD.eventually_globallyGenerated.and
    (hD.eventually_globallyGenerated_mul L)).exists
  obtain ⟨A,eA⟩ := line_extend_of_gg j hd hf _ h1
  obtain ⟨B,eB⟩ := line_extend_of_gg j hd hf _ h2
  exact ⟨A⁻¹ * B, by simpa using eA.inv.mul eB⟩

end PicSurj

section PicInj

variable (j : Y ⟶ X) [IsOpenImmersion j] {π : X.Raw}
  (hp : (1 : X.Line).Reg π)

include hp

private lemma vertical_section [AlgebraicGeometry.IsNoetherian X]
    (hr : Set.range j = X.unitOpen π)
    (L : X.Line) (h : (j.lineMap L).Isomorphic 1) :
    ∃ s, L.Reg s ∧ X.unitOpen s = X.unitOpen π := by
  obtain ⟨u, hu⟩ := LineBundle.isomorphic_iff.mp h.symm
  rw [mul_one] at hu
  obtain ⟨t,ht,et⟩ := LineBundle.exists_of_reg_pull j
    (hu ▸ Y.reg_principalLine u)
  have lt : X.unitOpen π ≤ X.unitOpen t := by
    intro x hx
    have hx' : x ∈ Set.range j := hr.symm ▸ hx
    apply (ht hx').mem_unitOpen.mpr
    obtain ⟨y,rfl⟩ := hx'
    rw [← isUnit_map_iff (j.mapOs y)]
    change IsUnit (j.rawMap t y)
    rw [et]
    exact Pi.isUnit_iff.mp u.isUnit y
  rw [hr] at ht
  obtain ⟨n,s,hs,-,es⟩ := (hp.eventually_extend ht).exists
  rw [one_pow, one_mul] at hs
  exact ⟨s, hs, es.trans (inf_eq_left.mpr lt)⟩

variable [AlgebraicGeometry.IsNoetherian X]
  (hn : ∀ x, π x ∈ (X.Os x)⁰)
  {D : X.IdealSheafData} [IsIntegral D.subscheme]
  (hd : ∀ x, D.stalk x = Ideal.span {π x})
  (hr : Set.range j = X.unitOpen π)

include hn hd hr

private lemma trivialize (L : X.Line)
    (h : (j.lineMap L).Isomorphic 1) : L.Isomorphic 1 := by
  obtain ⟨s,hs,e⟩ := vertical_section j hp hr _ h
  obtain ⟨I,hi⟩ := exists_ideal_line hs
  let η := D.subschemeι (genericPoint D.subscheme)
  have hc : CartierLabels (fun _ : Unit => D) (fun _ => η) := by
    refine ⟨fun _ => isCartier_line hp hn hd, fun _ => inferInstance, fun _ => ?_, fun _ _ _ => rfl⟩
    have g := (genericPoint_spec D.subscheme).image D.subschemeι.continuous
    rwa [Set.image_univ, D.range_subschemeι, D.support.isClosed.closure_eq] at g
  have supp : (I.support : Set X) = ⋃ (_ : Unit), (D.support : Set X) := by
    rw [Set.iUnion_const]
    ext x
    change x ∈ I.support ↔ x ∈ D.support
    simp only [mem_support_iff_stalk_ne_top, hi, hd, ne_eq, Ideal.span_singleton_eq_top,
      ← hs.mem_unitOpen, ← hp.mem_unitOpen, e]
  obtain ⟨u,-,he⟩ := hc.exists_decomposition (fun x => ⟨_, hi x⟩) supp
  simp only [Fintype.prod_unique] at he
  have ht := hp.pow (u default)
  rw [one_pow] at ht
  refine (iso_of_span ht (fun x => pow_mem (hn x) _) hs ?_).symm
  intro x
  rw [← hi, he, stalk_pow, hd, Ideal.span_singleton_pow]
  rfl

lemma line_reflect {L M : X.Line}
    (h : (j.lineMap L).Isomorphic (j.lineMap M)) : L.Isomorphic M := by
  have h' : (j.lineMap (L * M⁻¹)).Isomorphic 1 := by
    simpa using h.mul (LineBundle.Isomorphic.refl (j.lineMap M)⁻¹)
  simpa using (trivialize j hp hn hd hr _ h').mul (LineBundle.Isomorphic.refl M)

end PicInj

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.Duality
