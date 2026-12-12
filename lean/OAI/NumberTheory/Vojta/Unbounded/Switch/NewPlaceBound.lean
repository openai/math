module

public import OAI.NumberTheory.Vojta.Unbounded.Switch.LocalInterpolation
import OAI.NumberTheory.Vojta.Unbounded.Switch.SpecializationPrecision
import OAI.NumberTheory.Vojta.Unbounded.Switch.LocalSteps
import OAI.NumberTheory.Vojta.Unbounded.Switch.Compactness
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-!
# Payment at new places

By valuative compactness, some finite list of helpers suffices at
all new places (eventually). We can actually add all places paid by
those helpers; the enlargement has small total step cost thanks to
moderate heights.

Compare `AdmissibleSupport` for related support construction
and `RadicalOutsideAdmissiblePlaces` for transfer outside a place family.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Stage

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Filter

variable {s : Stage} {I : Type} {x : I → s.K} {S : ∀ i, Finset (Place (s.F i))}

/-- Add the poles of a tuple. -/
private lemma enlarge (hS : Admissible x S) {L : Type} [Finite L] (a : L → s.K) :
    ∃ S', Admissible a S' ∧ (∀ i, S i ⊆ S' i) ∧
      ∀ i, ∀ v ∈ S' i, v ∉ S i → ∃ k, 1 < v.abv (s.ev (a k) i) := by
  classical
  have hf (i : s.ι) :
      {v : Place (s.F i) | ¬ ∀ k, v.abv (s.ev (a k) i) ≤ 1}.Finite :=
    eventually_cofinite.mp (eventually_all.mpr fun _ => Place.eventually_le_one _)
  let S' i := S i ∪ (hf i).toFinset
  have hsub (i) : S i ⊆ S' i := Finset.subset_union_left
  have hnew i (v : Place (s.F i)) (hv : v ∈ S' i) (hn : v ∉ S i) :
      ∃ k, 1 < v.abv (s.ev (a k) i) := by
    simpa [S', hn] using hv
  refine ⟨S', ⟨?_, ?_, ?_⟩, hsub, hnew⟩
  · exact fun p => (hS.exhaust p).mono fun i hi v hv => hsub i (hi v hv)
  · refine Eventually.of_forall fun i v hv => ?_
    simp [S'] at hv
    exact hv.2
  · obtain ⟨q, hq, hbound⟩ := precision_upper (S := fun i => S' i \ S i)
      fun k => precision_log_one (a k)
    obtain ⟨C, hC⟩ := hq.small
    obtain ⟨D, hD⟩ := hS.small
    refine ⟨C + D, ?_⟩
    filter_upwards [hC, hD] with i hc hd
    rw [add_mul, ← Finset.sum_sdiff (hsub i)]
    refine add_le_add (le_trans (Finset.sum_le_sum ?_) hc) hd
    intro v hv
    obtain ⟨hv, hn⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨k, hk⟩ := hnew i v hv hn
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hbound k i v)) v.weight_pos.le
    simp only [max_eq_left hk.le]
    simpa using log_add_step_le one_ne_zero ((map_one v.abv).trans_lt hk)

variable [Finite I] {t d : s.K} {y : Option I → s.K} {Z : Set s.K}

/-- If all places outside the source set are tested, some finite helper
list succeeds simultaneously. -/
private lemma find_helpers (hS : Admissible x S)
    (ht : ∀ᶠ i in s.u, ∀ v : Place (s.F i), ¬ v.IsInf → v.abv (s.ev t i) ≤ 1)
    (hpay : Pays x t y d Z) :
    ∃ L : Finset Z, ∀ᶠ i in s.u, ∀ v ∉ S i,
      (v.abv (s.ev d i) = 1 ∧ ∀ k, v.abv (s.ev (y k) i) ≤ 1) ∨
      ∃ z ∈ L, 1 < v.abv (s.ev (d * (z : Z).val) i) := by
  classical
  let f (L : Finset Z) (w : s.Site) := w.2 ∉ S w.1 →
    (w.2.abv (s.ev d w.1) = 1 ∧ ∀ k, w.2.abv (s.ev (y k) w.1) ≤ 1) ∨
    ∃ z ∈ L, 1 < w.2.abv (s.ev (d * (z : Z).val) w.1)
  have mono : Monotone f := fun _ _ h _ ha hn =>
    (ha hn).imp_right fun ⟨z, hz, hp⟩ => ⟨z, h hz, hp⟩
  refine Spot.compact mono.directed_le fun p => ?_
  by_cases hp : ∀ᶠ w in p.l.toFilter, w.2 ∈ S w.1
  · exact ⟨∅, hp.mono fun _ hh hn => (hn hh).elim⟩
  rw [← Ultrafilter.eventually_not] at hp
  -- Escaping spot: exact transfer to the valuation ring. Compare
  -- `RadicalOutsideAdmissiblePlaces`, proof of `at_spot`.
  have he := p.escapes_of_outside hS hp
  have h1 : Ultrafield.mk 1 = s.inc 1 := by simp
  have mem (a : s.K) : a ∈ p.O ↔ ∀ᶠ w in p.l.toFilter, w.2.abv (s.ev a w.1) ≤ 1 := by
    rw [← p.O.valuation_le_one_iff]
    simpa only [map_one, Pi.one_apply] using p.test_exact he (s.mk_ev a) h1
  by_cases h : p.O.valuation d ≠ 1 ∨ ∃ k, y k ∉ p.O
  · have hx' k : x k ∈ p.O := by
      rw [mem]
      filter_upwards [hp, p.proj.eventually hS.poles] with w hw hx using hx _ hw k
    have ht' : t ∈ p.O := by
      rw [mem]
      filter_upwards [he none, p.proj.eventually ht] with w hw ht using ht _ hw
    obtain ⟨z, hz, hz'⟩ := hpay p.O p.rat hx' ht' h
    rw [← not_le, p.O.valuation_le_one_iff, mem, ← Ultrafilter.eventually_not] at hz'
    refine ⟨{⟨z, hz⟩}, hz'.mono fun _ hw _ => ?_⟩
    exact Or.inr ⟨_, Finset.mem_singleton_self _, not_le.mp hw⟩
  · push Not at h
    have hub := (mem _).mp ((p.O.valuation_le_one_iff _).mp h.1.le)
    have hlb : ∀ᶠ w in p.l.toFilter, 1 ≤ w.2.abv (s.ev d w.1) := by
      have := p.test_exact he h1 (s.mk_ev d)
      simp only [map_one, Pi.one_apply] at this
      exact this.mp h.1.ge
    refine ⟨∅, ?_⟩
    filter_upwards [hub, hlb, eventually_all.mpr fun k => (mem _).mp (h.2 k)]
      with w hu hl hy using fun _ => Or.inl ⟨le_antisymm hu hl, hy⟩

/-- Enlarge the source place family. This produces an admissible target
family including the places needed to account for the determinant.
Every added place is paid for by some helper on a finite list. -/
public theorem exists_admissible_extension (hS : Admissible x S)
    (ht : ∀ᶠ i in s.u, ∀ v : Place (s.F i), ¬ v.IsInf → v.abv (s.ev t i) ≤ 1)
    (hpay : Pays x t y d Z) :
    ∃ S', Admissible y S' ∧ ∃ L : Finset s.K, ↑L ⊆ Z ∧ ∀ᶠ i in s.u,
      S i ⊆ S' i ∧ (∀ v ∉ S' i, v.abv (s.ev d i) = 1) ∧
      ∀ v ∈ S' i, v ∉ S i → ∃ z ∈ L, 1 < v.abv (s.ev (d * z) i) := by
  classical
  obtain ⟨L, h⟩ := find_helpers hS ht hpay
  obtain ⟨S', hS', hsub, hnew⟩ := enlarge hS (fun z : L => d * z.val.val)
  have ho : ∀ᶠ i in s.u, ∀ v ∉ S' i,
      v.abv (s.ev d i) = 1 ∧ ∀ k, v.abv (s.ev (y k) i) ≤ 1 := by
    filter_upwards [h, hS'.poles] with i h hp v hv
    refine (h v (fun hn => hv (hsub i hn))).resolve_right ?_
    rintro ⟨z, hz, hb⟩
    exact hb.not_ge (hp v hv ⟨z, hz⟩)
  refine ⟨S', ⟨hS'.exhaust, ho.mono fun i h v hv => (h v hv).2, hS'.small⟩,
    L.image Subtype.val, ?_, ?_⟩
  · intro z hz
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hz
    exact z.property
  · filter_upwards [ho] with i h
    refine ⟨hsub i, fun v hv => (h v hv).1, fun v hv hn => ?_⟩
    obtain ⟨z, hz⟩ := hnew i v hv hn
    exact ⟨_, Finset.mem_image_of_mem _ z.property, hz⟩

end OAI.NumberTheory.Vojta.Unbounded.Switch.Stage
