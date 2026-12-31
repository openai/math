module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Detect
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
import OAI.NumberTheory.Langlands.Plumb
import OAI.NumberTheory.Langlands.LatticeModifications.Tack
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ordered

/-! # Persisting mismatch -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Digit _root_.MeasureTheory Set Fr Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {d : S.Dial}

namespace Cursor

variable {A : Arrangement S.n S.Emb S.Leg} {p : ℕ} [Fact p.Prime]

lemma endpoints' (hd : Ready A p d) {u : ℝ} {i : A.profile.Leg}
    {r s : S.Leg → ℝ} (hr : ∀ j, r j ∈ Icc (d.t₁ j) (d.t₃ j))
    (hs : ∀ j, s j ∈ Icc (d.t₁ j) (d.t₃ j))
    {k x y}
    (hx : At A p r u k x) (hy : At A p s u k y)
    (h : after p (r (A.legEquiv i)) u < after p (s (A.legEquiv i)) u) :
    x = i.succ ∧ y = i.castSucc := by
  rw [hx i,hy i] at h
  have cmp (a b : A.profile.Leg) (hab : a < b) :
      (if a.val < y.val then k else k+1) ≤ (if b.val < x.val then k else k+1) := by
    rw [← hy a,← hx b]
    exact after_mono _ ((hs _).2.trans (((A.order_pairwise _).mp hd.order _ _ hab).trans (hr _).1))
  constructor
  · apply vertex_ext
    intro j
    change _ ↔ j.val < i.val + 1
    by_cases hh : i.val < j.val
    · have := cmp i j hh; omega
    omega
  · apply vertex_ext
    intro j
    change _ ↔ j.val < i.val
    by_cases hh : j.val < i.val
    · have := cmp j i hh; omega
    omega


lemma endpoints (hd : Ready A p d) {u : ℝ} {i : A.profile.Leg}
    (h : after p (d.t₁ (A.legEquiv i)) u < after p (d.t₃ (A.legEquiv i)) u)
    (z : A.profile.Vertex) (hz : z = i.castSucc ∨ z = i.succ) :
    z = (main A p d u).2.1 ∨ z = (main A p d u).2.2 := by
  have hr (j) : d.std A.step j ∈ Icc (d.t₁ j) (d.t₃ j) := by simp [Dial.std]; split <;> simp [hd.leg]
  have hs (j) : d.dual A.step j ∈ Icc (d.t₁ j) (d.t₃ j) := by simp [Dial.dual]; split <;> simp [hd.leg]
  by_cases hh : (A.step (A.legEquiv i)).down
  · obtain ⟨h₁,h₂⟩ := endpoints' (i := i) hd hs hr (hd.read u).dual (hd.read u).std
      (by simpa [Dial.std, Dial.dual, hh] using h)
    rwa [h₁,h₂]
  obtain ⟨h₁,h₂⟩ := endpoints' (i := i) hd hr hs (hd.read u).std (hd.read u).dual
    (by simpa [Dial.std, Dial.dual, hh] using h)
  rwa [h₁,h₂,or_comm]

end Cursor


lemma mass_pass {p : ℕ} [Fact p.Prime] {r s : ℝ} (j : ℝ) (h : s ≤ r + logP p)
    {T : Set ℝ} (hT : T ⊆ slit p)
    (hpass : ∀ u ∈ slit p, after p r (u+j) < after p s (u+j) → u ∈ T) :
    s - r ≤ volume.real T := by
  have ht := (totals_after_add p s j).sub (totals_after_add p r j)
  have hm := measurableSet_toMeasurable volume T
  have hh := setIntegral_mono_on ht.int
    (Integrable.indicator (Totals.const p 1).int hm) measurableSet_Ioc fun u hu => by
      have ha := after_mono p (u := u + j) h
      have hb := after_turn p r (u+j) 1
      simp only [Int.cast_one, one_mul] at hb
      by_cases hy : u ∈ toMeasurable volume T
      · rw [indicator_of_mem hy]
        exact_mod_cast (show after p s (u + j) - after p r (u + j) ≤ 1 by omega)
      · rw [indicator_of_notMem hy]
        exact sub_nonpos.mpr (Int.cast_le.mpr (le_of_not_gt fun hx =>
          hy (subset_toMeasurable _ _ (hpass u hu hx))))
  rw [ht.eq,setIntegral_indicator hm,setIntegral_const,smul_eq_mul,mul_one] at hh
  have hsub : volume (slit p ∩ toMeasurable volume T) ≤ volume T := calc
    _ ≤ volume (toMeasurable volume T) := measure_mono inter_subset_right
    _ = _ := measure_toMeasurable T
  rw [Measure.real] at hh
  refine le_trans (by linarith) (ENNReal.toReal_mono ?_ hsub)
  exact (measure_mono hT).trans_lt measure_Ioc_lt_top |>.ne

namespace Scope.Quake
variable {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {s : Bool}
  {x y : q.Site s}

lemma find_peel {r s' : ℝ} {b j}
    (hxy : x.Common y) (hx : s' ≤ r + logP p)
    (h : x.mismatch y d b j < s' - r) :
    ∃ u, after p r u < after p s' u ∧
      ∃ t > 0, Mate t (x.plate.peel d b u) (y.plate.peel d b u) := by
  by_contra! he
  refine h.not_ge (mass_pass j hx (fun _ hu => hu.1) fun u hu ha => ⟨hu,?_⟩)
  rintro ⟨t,ht,(hm : Mate t ((x.plate.path d b j).M u) ((y.plate.path d b j).M u))⟩
  apply he _ ha t ht
  have href : x.plate.ref b = y.plate.ref b := by
    cases b
    · simp only [Plate.ref,Plate.mainRat, show x.plate.h = y.plate.h from hxy.base]
    · rfl
  rwa [Plate.M_eq,Plate.M_eq,href,mate_left] at hm

open _root_.Topology

lemma often_mate {n : ℕ} {u v : Fr p (Fin n)} {k : ℤ} {r : ℝ}
    (hr : 0 < r) (h : Mate (r / (p : ℝ)^k) u v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Mate t u v := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.prop.pos
  have hr' : 0 < r / (p : ℝ)^k := by positivity
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hr')] with t ht using h.mono ht

lemma aux_mate (hxy : x.Common y)
    (hd : Cursor.Ready (q.arr s) p d) (i : S.clock.Aux) {j}
    (h : x.mismatch y d (some i) j < d.a₂ i - d.a₁ i) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Mate t (x.plate.aux i) (y.plate.aux i) := by
  obtain ⟨u,ha,r,hr,h⟩ := find_peel hxy (hd.aux i).2 h
  rw [Plate.mate_peel_aux (by rfl),Plate.mate_auxAt] at h
  exact often_mate hr (h (decide_eq_true ha))

lemma endpoint_or_unique {n : ℕ} (z : Fin (n+1)) :
    (∃ i : Fin n, z = i.castSucc ∨ z = i.succ) ∨ ∀ k, z = k := by
  cases n with
  | zero => right; intro; omega
  | succ n =>
    refine .inl ?_
    refine Fin.cases ⟨0, .inl rfl⟩ (fun i => ⟨i,.inr rfl⟩) z


lemma vertex_mate [HaveBridge] (hxy : x.Common y)
    (hd : Cursor.Ready (q.arr s) p d) {j}
    (h : ∀ i, x.mismatch y d none j < d.t₃ i - d.t₁ i)
    (hall : x.mismatch y d none j < logP p) (z e) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Mate t (x.plate.vertex z e) (y.plate.vertex z e) := by
  have ok (u)
      (hz : z = (Cursor.main (q.arr s) p d u).2.1 ∨ z = (Cursor.main (q.arr s) p d u).2.2)
      (hm : ∃ r > 0, Mate r (x.plate.peel d none u) (y.plate.peel d none u)) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), Mate t (x.plate.vertex z e) (y.plate.vertex z e) := by
    obtain ⟨r,hr,hm⟩ := hm
    rw [Plate.mate_peel_main (by rfl),Plate.mate_mainAt] at hm
    rcases hz with rfl|rfl
    · exact often_mate hr (hm.1 e)
    · exact often_mate hr (hm.2 e)
  rcases endpoint_or_unique z with ⟨i,hi⟩|hz
  · obtain ⟨u,ha,hm⟩ := find_peel hxy (hd.spread _ _) (h ((q.arr s).legEquiv i))
    exact ok u (Cursor.endpoints hd ha _ hi) hm
  · obtain ⟨u,_,hm⟩ := find_peel (j := j) (b := none) (d := d)
      (r := 0) (s' := logP p) hxy (by simp) (by simpa)
    exact ok u (.inl (hz _)) hm

end Scope.Quake



namespace Scope

open _root_.Topology Quake

variable {p : Nat.Primes} (l : S.Scope p) {a : S.QuakeShape} {s : Bool}
    {D : Set S.clock.Color}

lemma eventual_lower (hD : IsCompact D) {f : S.clock.Color → ℝ}
    (hc : Continuous f) (hp : ∀ t ∈ D, 0 < f t) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ D, δ ≤ f t := by
  rcases D.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨t,ht,hmin⟩ := hD.exists_isMinOn hne hc.continuousOn
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (hp t ht))]
    with _ h _ ht using le_trans h (hmin ht)

lemma width_main (hD : IsCompact D) (hd : ∀ t ∈ D, Ordered p a s t) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ v i t, t ∈ D →
      δ ≤ (S.dial t v).t₃ i - (S.dial t v).t₁ i := by
  exact eventually_all.mpr fun v => eventually_all.mpr fun i =>
    eventual_lower hD
      (((continuous_apply _).comp (S.continuous_color v)).sub
        ((continuous_apply _).comp (S.continuous_color v))) fun _ ht =>
      sub_pos.mpr (((hd _ ht).variant v).1.basic.mono _ (show 1 < (3 : Fin 5) by decide))

lemma width_aux (hD : IsCompact D) (hd : ∀ t ∈ D, Ordered p a s t) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ v i t, t ∈ D →
      δ ≤ (S.dial t v).a₂ i - (S.dial t v).a₁ i := by
  exact eventually_all.mpr fun v => eventually_all.mpr fun i =>
    eventual_lower hD
      (((continuous_apply _).comp (S.continuous_color v)).sub
        ((continuous_apply _).comp (S.continuous_color v))) fun _ ht =>
      sub_pos.mpr (((hd _ ht).variant v).1.basic.mono _ (show 0 < (1 : Fin 2) by decide))


public theorem persisting [HaveBridge]
    (hD : IsCompact D) (hd : ∀ t ∈ D, Ordered p a s t) :
    ∃ δ > 0, ∀ {q : l.Quake}, q.shape = a → ∀ {x y : q.Site s},
      x.Common y → ¬ SameReduction x.string y.string →
      ∃ b, ∀ t ∈ D, ∀ v j, δ ≤ x.mismatch y (S.dial t v) b j := by
  have ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ ≤ logP p :=
    (Ioc_mem_nhdsGT (logP_pos p))
  obtain ⟨δ,⟨⟨hδ,hall⟩,hm⟩,ha⟩ :=
    ((ev.and (width_main hD hd)).and (width_aux hD hd)).exists
  refine ⟨δ,hδ,?_⟩
  rintro q rfl x y hxy hx
  by_contra! he
  have aux : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, Mate r (x.plate.aux i) (y.plate.aux i) := by
    apply eventually_all.mpr; intro i
    obtain ⟨t,ht,v,j,h⟩ := he (some i)
    exact aux_mate hxy ((hd t ht).ready l v) i (h.trans_le (ha v i t ht))
  have vert : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z e, Mate r (x.plate.vertex z e) (y.plate.vertex z e) := by
    obtain ⟨t,ht,v,j,h⟩ := he none
    exact eventually_all.mpr fun z => eventually_all.mpr
      (vertex_mate hxy ((hd t ht).ready l v) (fun i => h.trans_le (hm v i t ht))
        (h.trans_le hall) z)
  obtain ⟨r,⟨⟨hr,_⟩,hv⟩,ha'⟩ := ((ev.and vert).and aux).exists
  have pres (z : q.Site s) : q.Presents z.plate z.string := q.presents_plate ..
  refine hx ⟨r,hr,fun i => ?_,fun i => ?_⟩
  · rw [← (pres x).vertex,← (pres y).vertex]
    exact (Coset.close_iff_mate hr).mpr (hv i)
  · erw [← (pres x).aux,← (pres y).aux]
    exact (Coset.close_iff_mate hr).mpr fun _ => ha' i

end Scope
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
