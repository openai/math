module

public import OAI.NumberTheory.Transcendence.Geo.Log.Divisors
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCExponent
public import OAI.NumberTheory.Transcendence.Deep.Frob.Free

/-!
# Free charts for relative SNC

The log structure made from labelled ideals has free charts given by generators of all the
labels (or just the active ones). Also, label-matching maps are strict.
-/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors

namespace OAI.NumberTheory.Transcendence.LogSch

open Scheme.IdealSheafData Scheme.Hom Prelog

variable {X S : Scheme.{0}} {f : X ⟶ S} {x : X}
variable {ι κ : Type*} {D : ι → X.IdealSheafData}

lemma associated_of_span_local {R : Type*} [CommRing R] [IsLocalRing R] {a b : R}
    (e : Ideal.span {a} = Ideal.span {b}) : Associated a b := by
  obtain ⟨u, hu⟩ := Ideal.span_singleton_le_span_singleton.mp e.ge
  obtain ⟨v, hv⟩ := Ideal.span_singleton_le_span_singleton.mp e.le
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (u * v) with h|h
  · exact ⟨(IsUnit.mul_iff.mp h).1.unit, hu.symm⟩
  · have ha : a = 0 := h.mul_left_eq_zero.mp (by
      rw [mul_sub, mul_one, ← mul_assoc, ← hu, ← hv, sub_self])
    rw [hu, ha, zero_mul]

local notation "L" => ofDivisors D

lemma ofDivisors_unit_mul {a b : (ofDivisors D).M x}
    (e : Ideal.span {(L).α x a} = Ideal.span {(L).α x b}) :
    ∃ u, a = ((L).isLog x).unit u * b := by
  obtain ⟨u, hu⟩ := associated_of_span_local (R := X.Os x) e.symm
  refine ⟨u, ofDivisors_injective D x ?_⟩
  rw [mul_comm, map_mul, IsLog.α_unit]
  exact hu.symm

lemma free_active (h : f.SNCAt x D) (z : active x D → (L).M x)
    (hz : ∀ i : active x D, (D i).stalk x = Ideal.span {(L).α x (z i)}) :
    ((L).log.stalk x).IsFreeChart z := by
  apply IsFreeChart.of_bijective ((L).isLog x)
  constructor
  · classical
    have := h.finite
    let := Fintype.ofFinite (active x D)
    rintro ⟨n, u⟩ ⟨m, v⟩ e
    dsimp only at e
    have ee := congrArg ((L).α x) e
    simp only [FreeM.lift_fintype, map_mul, map_prod, map_pow, IsLog.α_unit] at ee
    have ed : Associated (∏ i, (L).α x (z i) ^ n.toAdd i)
        (∏ i, (L).α x (z i) ^ m.toAdd i) := by
      refine ⟨u * v⁻¹, ?_⟩
      rw [Units.val_mul, ← mul_assoc, ee]
      simp
    have hr := h.restrict (Subtype.val_injective (p := fun i => x ∈ (D i).support))
    have en : n = m := by
      apply Multiplicative.toAdd.injective
      ext i
      exact le_antisymm
        ((hr.monomial_dvd hz _ _).mp ed.dvd i i.2)
        ((hr.monomial_dvd hz _ _).mp ed.dvd' i i.2)
    subst m
    exact Prod.ext rfl (Units.ext ((mul_cancel_left_mem_nonZeroDivisors
      (prod_mem fun i _ => pow_mem (hr.generator_regular i (hz i)) _)).mp ee))
  · intro a
    obtain ⟨I, hI, e⟩ := ofDivisors_monomial D a
    obtain ⟨n, en⟩ : ∃ n, I.stalk x = Ideal.span {(L).α x (FreeM.lift z n)} := by
      clear e
      induction hI using Submonoid.closure_induction with
      | mem _ hi =>
        obtain ⟨i, rfl⟩ := hi
        by_cases hi : x ∈ (D i).support
        · exact ⟨FreeM.gen ⟨i, hi⟩, by rw [FreeM.lift_gen]; exact hz ⟨i, hi⟩⟩
        · rw [mem_support_iff_stalk_ne_top, not_ne_iff] at hi
          exact ⟨1, by simp [hi]⟩
      | one => exact ⟨1, by simp⟩
      | mul _ _ _ _ h₁ h₂ =>
        obtain ⟨n, hn⟩ := h₁
        obtain ⟨m, hm⟩ := h₂
        exact ⟨n*m, by rw [stalk_mul, hn, hm, Ideal.span_singleton_mul_span_singleton,
          map_mul, map_mul]⟩
    obtain ⟨u, eu⟩ := ofDivisors_unit_mul (e.symm.trans en)
    exact ⟨(n, u), (mul_comm _ _).trans eu.symm⟩

lemma free_ofDivisors (h : f.SNCAt x D) {r : κ → ι} (hr : Function.Injective r)
    (ha : ∀ i, x ∈ (D i).support → i ∈ Set.range r)
    (z : κ → (L).M x)
    (hz : ∀ j, (D (r j)).stalk x = Ideal.span {(L).α x (z j)}) :
    ((L).log.stalk x).IsFreeChart z := by
  choose e he using fun i : active x D => ha _ i.2
  rw [← IsFreeChart.restrict e]
  · apply free_active h
    intro i
    simpa only [Function.comp_apply, he] using hz (e i)
  · intro i j hij
    exact Subtype.ext (by rw [← he, hij, he])
  · intro j hj
    rw [← Ideal.span_singleton_eq_top, ← hz, ← not_ne_iff, ← mem_support_iff_stalk_ne_top]
    exact fun h => hj ⟨⟨r j, h⟩, hr (he ⟨r j, h⟩)⟩

lemma free_all (h : f.SNCAt x D) (z : ι → (L).M x)
    (hz : ∀ i, (D i).stalk x = Ideal.span {(L).α x (z i)}) :
    ((L).log.stalk x).IsFreeChart z :=
  free_ofDivisors h Function.injective_id (fun i _ => ⟨i,rfl⟩) z hz

lemma exists_generator (h : f.SNCAt x D) (i : ι) :
    ∃ a : (L).M x, (D i).stalk x = Ideal.span {(L).α x a} := by
  obtain ⟨a, -, e⟩ := h.principal i
  refine ⟨⟨a, ?_⟩, e⟩
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  exact ⟨D i, mem_monomials D i, s, hs, rfl, (h.fgAt i).eventually_eq
    (fgAt_span_singleton hs) e⟩

lemma exists_active_chart (h : f.SNCAt x D) :
    ∃ z : active x D → (L).M x, ((L).log.stalk x).IsFreeChart z ∧
      f.Coord x ((L).α x ∘ z) ∧
      ∀ i : active x D, (D i).stalk x = Ideal.span {(L).α x (z i)} := by
  choose z hz using fun i : active x D => exists_generator h i
  exact ⟨z, free_active h z hz, h.coord_of_gens hz, hz⟩

variable {Y T : Scheme.{0}} {g : Y ⟶ T} {E : ι → Y.IdealSheafData}

lemma strict_matching (h : f.SNC D) (k : g.SNC E)
    (φ : ofDivisors D ⟶ ofDivisors E) (e : ∀ i, (E i).comap φ.hom = D i) :
    φ.IsStrict := by
  intro x
  choose z hz using exists_generator (k.sncAt (φ.hom x))
  refine IsFreeChart.strict_of_map (free_all (k.sncAt _) z hz)
    (free_all (h.sncAt x) _ ?_)
  intro i
  rw [← e, stalk_comap, hz, Ideal.map_span, Set.image_singleton, Function.comp_apply,
    Prelog.Hom.comm]
  rfl

lemma ofDivisorsMatch_strict (h : f.SNC D) (k : g.SNC E)
    (u : X ⟶ Y) (e : ∀ i, (E i).comap u = D i) :
    (ofDivisorsMatch u e).IsStrict :=
  strict_matching h k _ e


open Filter Topology

lemma exists_raw_active_chart (h : f.SNCAt x D) :
    ∃ z : active x D → (L).log.Raw, ∀ᶠ y in 𝓝 x,
      ((L).log.stalk y).IsFreeChart (fun i => z i y) ∧
      f.Coord y (fun i => (L).α y (z i y)) ∧
      (∀ i : active x D, (L).log.RegAt y (z i) ∧
        (D i).stalk y = Ideal.span {(L).α y (z i y)}) ∧
      ∀ i, y ∈ (D i).support → x ∈ (D i).support := by
  have := h.finite
  obtain ⟨t, -, hc, ht⟩ := exists_active_chart h
  choose z hz e using fun i => (L).log.exists_regAt (t i)
  rw [← funext e] at hc ht
  have hr i := X.regAt_𝒪.mp (PrelogSh.raw_regAt (hz i))
  have hg := eventually_all.mpr fun i => (hz i).eventually.and
    ((h.fgAt i).eventually_eq (fgAt_span_singleton (hr i)) (ht i))
  have hu : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ (D i).support → x ∈ (D i).support := by
    rw [eventually_all]
    intro i
    by_cases hi : x ∈ (D i).support
    · exact .of_forall fun _ _ => hi
    · filter_upwards [(D i).support.isClosed.isOpen_compl.mem_nhds hi]
        with y hy using fun h => (hy h).elim
  refine ⟨z, ?_⟩
  filter_upwards [h.eventually, hg, hc.eventually _ hr, hu] with y hy hg hc hu
  exact ⟨free_ofDivisors hy Subtype.val_injective (fun i hi => ⟨⟨i, hu i hi⟩, rfl⟩)
      _ (fun i => (hg i).2), hc, hg, hu⟩

end OAI.NumberTheory.Transcendence.LogSch
