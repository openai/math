module

public import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic
public import OAI.NumberTheory.Langlands.CubeChart.Cube
import OAI.NumberTheory.Langlands.Tiling

/-!
# Offset layers avoiding interaction

A fine net on a footprint can be split into boundedly many layers.
Within each layer even larger windows ("shadows") at the centers,
including a compact range of marking changes, are disjoint. The
number of layers is uniform in that the footprint can be arbitrary,
as long as it reads at a given compact-open level. The mesh threshold
to apply the result *can* depend on the footprint.
-/

open MeasureTheory Set Filter Topology
open scoped Pointwise

namespace OAI.NumberTheory.Langlands.Plaque.Geo

open Topology.Langlands

namespace Layer

/-- Packing with two scales. Choose tagged centers maximizing the count,
with small sets disjoint globally and big sets disjoint for each tag.
If a center has no small conflict, each tag has to supply a big conflict.
These give too many small sets in an envelope of controlled volume. -/
lemma pack {X D : Type} [MeasurableSpace D] (μ : Measure D) [IsProbabilityMeasure μ]
    (A : Set X) (small big : X → Set D) (N : ℕ) {v : ℝ} (hv : 0 < v)
    (mass : ∀ x ∈ A, MeasurableSet (small x) ∧ v ≤ μ.real (small x))
    (bound : ∀ x ∈ A, ∃ W, μ.real W < N * v ∧
      ∀ y ∈ A, ¬Disjoint (big x) (big y) → small y ⊆ W) :
    ∃ s : Fin N → Finset X,
      (∀ i, (s i : Set X) ⊆ A) ∧
      (∀ x ∈ A, ∃ i, ∃ y ∈ s i, ¬Disjoint (small x) (small y)) ∧
      (∑ i, ((s i).card : ℝ)) * v ≤ 1 ∧
      ∀ i, (s i : Set X).PairwiseDisjoint big := by
  classical
  let good (t : Finset (Fin N × X)) : Prop :=
    (∀ z ∈ t, z.2 ∈ A) ∧ (t : Set (Fin N × X)).Pairwise fun z w =>
      Disjoint (small z.2) (small w.2) ∧ (z.1 = w.1 → Disjoint (big z.2) (big w.2))
  have count {t} (h : good t) : t.card * v ≤ 1 := by
    have pair : (t : Set (Fin N × X)).PairwiseDisjoint (fun z => small z.2) :=
      fun _ hz _ hw n => (h.2 hz hw n).1
    have le := Finset.sum_le_sum (fun z hz => (mass _ (h.1 z hz)).2)
    rw [← measureReal_biUnion_finset pair (fun _ hz => (mass _ (h.1 _ hz)).1),
      Finset.sum_const,nsmul_eq_mul] at le
    exact (le.trans (measureReal_mono (subset_univ _))).trans (by simp)
  let S := {n | ∃ t, good t ∧ t.card = n}
  have bd : BddAbove S := by
    obtain ⟨B,hB⟩ := exists_nat_gt (1/v)
    refine ⟨B,?_⟩
    rintro _ ⟨t,h,rfl⟩
    exact_mod_cast ((le_div_iff₀ hv).mpr (count h)).trans hB.le
  obtain ⟨t,ht,max⟩ := Nat.sSup_mem (s := S)
    ⟨0,∅,by simp [good],rfl⟩ bd
  let s (i : Fin N) := (t.filter fun z => z.1 = i).image Prod.snd
  have eq {i y} : y ∈ s i ↔ (i,y) ∈ t := by simp [s]
  refine ⟨s,fun i _ hy => ht.1 _ (eq.mp hy),?_,?_,?_⟩
  · intro x hx
    by_contra! no
    obtain ⟨W,hW,w⟩ := bound x hx
    have pick i : ∃ y, (i,y) ∈ t ∧ ¬Disjoint (big x) (big y) := by
      by_contra! bad
      have notmem : (i,x) ∉ t := by
        intro h
        have emp := disjoint_self.mp (no i x (eq.mpr h))
        have le := (mass x hx).2
        simp [show small x = ∅ from emp] at le
        exact hv.not_ge le
      have g : good (insert (i,x) t) := by
        refine ⟨?_,?_⟩
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl|hz
          · exact hx
          · exact ht.1 _ hz
        · rw [Finset.coe_insert,pairwise_insert]
          refine ⟨ht.2,?_⟩
          rintro ⟨j,y⟩ hz _
          have l := no j y (eq.mpr hz)
          have r (e : i = j) := bad y (e.symm ▸ hz)
          exact ⟨⟨l,r⟩,l.symm,fun e => (r e.symm).symm⟩
      have le := le_csSup bd ⟨_,g,rfl⟩
      rw [Finset.card_insert_of_notMem notmem,max] at le
      exact Nat.not_succ_le_self _ le
    choose y hy hit using pick
    have ya i := ht.1 _ (hy i)
    have pair : Pairwise (fun i j => Disjoint (small (y i)) (small (y j))) :=
      fun i j n => (ht.2 (hy i) (hy j) (fun e => n (congrArg Prod.fst e))).1
    have sub : ⋃ i, small (y i) ⊆ W := iUnion_subset fun i => w _ (ya i) (hit i)
    apply hW.not_ge
    refine le_trans ?_ (measureReal_mono sub)
    rw [measureReal_iUnion_fintype pair (fun i => (mass _ (ya i)).1)]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (mass _ (ya i)).2)
  · have le : ∑ i, (s i).card ≤ t.card := by
      refine le_trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le) ?_
      simpa using (t.sum_card_fiberwise_eq_card_filter Finset.univ Prod.fst).le
    refine (mul_le_mul_of_nonneg_right ?_ hv.le).trans (count ht)
    exact_mod_cast le
  · intro i x hx y hy n
    exact (ht.2 (eq.mp hx) (eq.mp hy) (fun e => n (congrArg Prod.snd e))).2 rfl

end Layer

variable {J D H : Type} [Group J] [MulAction Jᵐᵒᵖ D]
  [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]

/-- Sweep under offset and marking changes, including noise. -/
@[expose] public def shadow (G : Geo J D H) (d : D) (A : Set H) (T : Set J) : Set D :=
  G.view d '' (A ×ˢ (T ×ˢ univ))

variable [TopologicalSpace J] [TopologicalSpace D] [Group H] [TopologicalSpace H]
  {G : Geo J D H} {K : Subgroup J} (ok : G.OK)

variable [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J]
  [SecondCountableTopology J] [BorelSpace J]
  [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [BorelSpace D]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [BorelSpace H]

set_option linter.unusedSectionVars false

namespace OK
include ok

public lemma shadow_mass (d : D) {A : Set H} {T : Set J} (ha : IsCompact A) (ht : IsCompact T) :
    MeasurableSet (G.shadow d A T) ∧ G.μ.real (G.shadow d A T) ≤ G.ν.real A * G.vol.real T ∧
    (InjOn (G.view d) (A ×ˢ (T ×ˢ univ)) →
      G.μ.real (G.shadow d A T) = G.ν.real A * G.vol.real T) := by
  let := ok.isHaarMeasure; let := ok.vol_isHaarMeasure; let := ok.noise_prob
  let := ok.countable; let := ok.borel
  have m : MeasurableSet (A ×ˢ (T ×ˢ (univ : Set G.V))) :=
    ha.measurableSet.prod (ht.measurableSet.prod MeasurableSet.univ)
  have eq : G.frameMass (A ×ˢ (T ×ˢ univ)) = G.ν A * G.vol T := by simp [frameMass_eq_prod]
  unfold Measure.real shadow
  rw [← ENNReal.toReal_mul]
  refine ⟨(ok.law d).measurable_image m, ENNReal.toReal_mono
    (ENNReal.mul_ne_top ha.measure_lt_top.ne ht.measure_lt_top.ne) ((ok.law d).le m |>.trans eq.le),
    fun i => congrArg _ ((ok.calibration d m i).trans eq)⟩

/-- If two shadows intersect, the second center's other window is
also accessible from the first. -/
public lemma shadow_hit {x y : D} {A B C : Set H} {S T : Set J}
    (h : ¬Disjoint (G.shadow x A S) (G.shadow y A S))
    (le : A * A⁻¹ * B ⊆ C) :
    G.shadow y B T ⊆ G.shadow x C (S * S⁻¹ * T) := by
  obtain ⟨_,⟨f,⟨hf,hs,_⟩,rfl⟩,g,⟨hg,hs',_⟩,e⟩ := not_disjoint_iff.mp h
  rintro _ ⟨k,⟨hb,ht,_⟩,rfl⟩
  refine ⟨f*g⁻¹*k,⟨le ?_,?_,trivial⟩,?_⟩
  · exact mul_mem_mul (mul_mem_mul hf (inv_mem_inv.mpr hg)) hb
  · exact mul_mem_mul (mul_mem_mul hs (inv_mem_inv.mpr hs')) ht
  · rw [← ok.act,← ok.act,← e,ok.act y,mul_inv_cancel,ok.view_one]

lemma wider (hK : IsCO K) {a : G.Foot} (ha : a.Reads K) :
    ∃ U ∈ 𝓝 (1:H),
      ∀ x ∈ closure (a.mask : Set H), ∀ y ∈ closure (a.mask : Set H),
        ∀ f ∈ U ×ˢ ((K : Set J) ×ˢ univ),
        ∀ g ∈ U ×ˢ ((K : Set J) ×ˢ univ),
        G.view (G.shift a.base x) f = G.view (G.shift a.base y) g →
        (x, (1:J), (1:G.V))*f = (y,1,1)*g := by
  obtain ⟨m,op,sub,read⟩ := ok.widen_reads hK ha
  obtain ⟨_,U,_,ho,hx,h1,le⟩ := generalized_tube_lemma a.mask.isJordan.compact
    (isCompact_singleton (x := 1)) (op.preimage continuous_mul) (by
      rintro ⟨x,_⟩ ⟨h,rfl⟩; simpa using sub h)
  refine ⟨U,ho.mem_nhds (h1 rfl),?_⟩
  intro x h y h' f hf g hg e
  rw [← ok.as_shift, ← ok.as_shift, ok.act, ok.act] at e
  refine read ⟨?_, ?_, trivial⟩ ⟨?_, ?_, trivial⟩ e
  · apply subset_closure
    exact le (a := (x,f.1)) ⟨hx h,hf.1⟩
  · exact K.mul_mem K.one_mem hf.2.1
  · apply subset_closure
    exact le (a := (y,g.1)) ⟨hx h',hg.1⟩
  · exact K.mul_mem K.one_mem hg.2.1

end OK

variable {n : ℕ} {C : CubeChart H n}

namespace Layer

lemma scale {a : ℝ} (ha : 0 < a) :
    Tendsto (a * ·) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by
    have h : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using h.const_mul a,
    (eventually_mem_set.mpr self_mem_nhdsWithin).mono (fun _ => mul_pos ha)⟩

lemma size (hc : C.OK G.ν) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r in 𝓝[>] 0,
      IsCompact (C.cube (a*r)) ∧
      (C.c/2 * a^n) * r^n ≤ G.ν.real (C.cube (a*r)) ∧
      G.ν.real (C.cube (a*r)) ≤ (2*C.c * a^n) * r^n := by
  have lim := hc.calibrated.comp (scale ha)
  filter_upwards [((scale ha).mono_right nhdsWithin_le_nhds).eventually hc.compact_cube,
    self_mem_nhdsWithin,
    lim.eventually (Icc_mem_nhds (half_lt_self C.pos) (show C.c < 2*C.c by linarith [C.pos]))]
    with r h hr le
  have pos := pow_pos (mul_pos ha hr) n
  exact ⟨h, by rw [mul_assoc, ← mul_pow]; exact (le_div_iff₀ pos).mp le.1,
    by rw [mul_assoc, ← mul_pow]; exact (div_le_iff₀ pos).mp le.2⟩

lemma double (hc : C.OK G.ν) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r in 𝓝[>] 0,
      C.cube (a*r) * (C.cube (a*r))⁻¹ ⊆ C.cube (3*a*r) := by
  filter_upwards [hc.recenter (scale ha) (scale ha)] with r h
  rw [show 3*a*r = a*r + 2*(a*r) by ring]
  exact (mul_subset_mul Subset.rfl subset_union_right).trans h.2

lemma triple (hc : C.OK G.ν) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ r in 𝓝[>] 0,
      C.cube (a*r) * (C.cube (a*r))⁻¹ * C.cube (b*r) ⊆ C.cube ((3*a+2*b)*r) := by
  filter_upwards [double hc ha, hc.recenter (scale (show 0 < 3*a by positivity)) (scale hb)]
    with r h h'
  rw [show (3*a+2*b)*r = 3*a*r + 2*(b*r) by ring]
  exact (mul_subset_mul h subset_union_left).trans h'.2

end Layer

include ok

omit ok in
lemma Layer.uniform {p : ℝ → Prop} (hp : ∀ᶠ x in 𝓝[>] 0, p x) :
    ∀ᶠ r in 𝓝[>] 0, ∀ t ∈ Ioc 0 r, p t := by
  obtain ⟨R,hR,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hp
  filter_upwards [Ioc_mem_nhdsGT hR] with r hr t ht
  exact h ⟨ht.1,ht.2.trans hr.2⟩

omit ok in
lemma Layer.mon {x : D} {A B : Set H} {S T : Set J}
    (h : A ⊆ B) (g : S ⊆ T) : G.shadow x A S ⊆ G.shadow x B T :=
  image_mono (prod_mono h (prod_mono g Subset.rfl))

/-- Nets in a footprint with controlled number of non-interacting layers. -/
public theorem OK.variable_layers (hc : C.OK G.ν) (hK : IsCO K) {T : Set J} (hT : IsCompact T)
    {b : ℝ} (hb : 0 < b) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {f : G.Foot}, f.Reads K → ∀ᶠ r in 𝓝[>] 0,
        ∀ {a : ℝ}, a ∈ Ioc 0 1 → ∀ {N : ℕ}, M ≤ N * a^n →
        ∀ A ⊆ closure (f.mask : Set H),
        ∃ s : Fin N → Finset H, (∀ i, (s i : Set H) ⊆ A) ∧
          (∀ g ∈ A, ∃ i, ∃ h ∈ s i, h⁻¹*g ∈ C.cube (a*r)) ∧
          (∑ i, ((s i).card : ℝ)) * (a*r)^n ≤ M ∧
          (∀ i, ((s i).card : ℝ) * r^n ≤ M) ∧
          ∀ i, (s i : Set H).PairwiseDisjoint
            (fun g => G.shadow (G.shift f.base g) (C.cube (b*r)) T) := by
  let := ok.prob
  let u : ℝ := 1/3
  let v := max b u
  let w := 3*v+2*u
  have hu : 0 < u := by unfold u; norm_num
  have hv : 0 < v := hb.trans_le (le_max_left ..)
  have hw : 0 < w := by unfold w; positivity
  let T' := T ∪ (K : Set J)
  have hT' : IsCompact T' := hT.union hK.isCompact
  let R := T' * T'⁻¹ * (K : Set J)
  have hR : IsCompact R := (hT'.mul hT'.inv).mul hK.isCompact
  let c := (C.c/2 * u^n) * G.vol.real K
  have pos : 0 < c :=
    mul_pos (mul_pos (half_pos C.pos) (pow_pos hu n)) (ok.vol_pos hK)
  let B := (2*C.c * w^n) * G.vol.real R
  let M := max (1/c) (B/c + 1)
  have lo : 1/c ≤ M := le_max_left ..
  have hi : B/c < M := (lt_add_one _).trans_le (le_max_right ..)
  refine ⟨M,(one_div_pos.mpr pos).trans_le lo,?_⟩
  intro f hf
  obtain ⟨U,hU,read⟩ := ok.wider hK hf
  filter_upwards [Layer.uniform (Layer.size hc hu), Layer.uniform (Layer.double hc hu),
    Layer.size hc hw, Layer.triple hc hv hu, self_mem_nhdsWithin,
    Layer.uniform (((Layer.scale hu).mono_right nhdsWithin_le_nhds).eventually
      (hc.near_cube (eventually_mem_set.mpr hU)))]
    with r size doubles size' triple hr small a ha N hN A hA
  change 0 < r at hr
  let S t x := G.shadow (G.shift f.base x) (C.cube (u*t)) K
  let P x := G.shadow (G.shift f.base x) (C.cube (v*r)) T'
  have mass (t) (ht : t ∈ Ioc 0 r) (x) (hx : x ∈ A) :
      MeasurableSet (S t x) ∧ c * t^n ≤ G.μ.real (S t x) := by
    obtain ⟨m,_,e⟩ := ok.shadow_mass (G.shift f.base x) (size t ht).1 hK.isCompact
    unfold S
    refine ⟨m,?_⟩
    rw [e, show c * t^n = (C.c/2 * u^n * t^n) * G.vol.real K by unfold c; ring]
    · exact mul_le_mul_of_nonneg_right (size t ht).2.1 measureReal_nonneg
    · intro i hi j hj eq
      exact mul_left_cancel (read x (hA hx) x (hA hx)
        i ⟨small t ht _ hi.1,hi.2⟩ j ⟨small t ht _ hj.1,hj.2⟩ eq)
  have ht : a*r ∈ Ioc 0 r := ⟨mul_pos ha.1 hr,mul_le_of_le_one_left hr.le ha.2⟩
  obtain ⟨s,sub,hit,count,dj⟩ := Layer.pack G.μ A (S (a*r)) P N
    (mul_pos pos (pow_pos ht.1 n)) (mass _ ht) (by
      intro x _
      refine ⟨G.shadow (G.shift f.base x) (C.cube (w*r)) R,?_,
        fun _ _ h => (Layer.mon
          (C.cube_mono (mul_le_mul_of_nonneg_left ht.2 hu.le)) Subset.rfl).trans
          (ok.shadow_hit h triple)⟩
      calc
        _ ≤ _ := (ok.shadow_mass _ size'.1 hR).2.1
        _ ≤ _ := mul_le_mul_of_nonneg_right size'.2.2 measureReal_nonneg
        _ = B * r^n := by unfold B; ring
        _ < N * a^n * c * r^n :=
          mul_lt_mul_of_pos_right ((div_lt_iff₀ pos).mp (hi.trans_le hN)) (pow_pos hr n)
        _ = _ := by ring)
  have bound {p t : ℝ} (h : p * (c * t^n) ≤ 1) : p * t^n ≤ M :=
    ((le_div_iff₀ pos).mpr (by rw [mul_assoc,mul_comm _ c]; exact h)).trans lo
  refine ⟨s,sub,?_,bound count,?_,?_⟩
  · intro g hg
    obtain ⟨i,h,hh,nd⟩ := hit g hg
    obtain ⟨_,⟨x,hx,rfl⟩,y,hy,e⟩ := not_disjoint_iff.mp nd
    have eq : g * x.1 = h * y.1 := congrArg Prod.fst (read g (hA hg) h (hA (sub _ hh))
      x ⟨small _ ht _ hx.1,hx.2⟩ y ⟨small _ ht _ hy.1,hy.2⟩ e.symm)
    have d := doubles _ ht
    rw [show 3*u = 1 by unfold u; norm_num, one_mul] at d
    exact ⟨i,h,hh,d ⟨_,hy.1,_,inv_mem_inv.mpr hx.1,by
      rw [mul_inv_eq_iff_eq_mul, mul_assoc,eq,inv_mul_cancel_left]⟩⟩
  · intro i
    have le x : S r x ⊆ P x := Layer.mon
      (C.cube_mono (mul_le_mul_of_nonneg_right (le_max_right ..) hr.le)) subset_union_right
    have pair : (s i : Set H).PairwiseDisjoint (S r) :=
      fun _ hx _ hy ne => (dj i hx hy ne).mono (le _) (le _)
    have m x (hx : x ∈ s i) := mass r ⟨hr,le_rfl⟩ x (sub i hx)
    have le := Finset.sum_le_sum (fun x hx => (m x hx).2)
    rw [← measureReal_biUnion_finset pair (fun x hx => (m x hx).1),
      Finset.sum_const,nsmul_eq_mul] at le
    exact bound ((le.trans (measureReal_mono (subset_univ _))).trans (by simp))
  · have le x : G.shadow (G.shift f.base x) (C.cube (b*r)) T ⊆ P x := Layer.mon
      (C.cube_mono (mul_le_mul_of_nonneg_right (le_max_left ..) hr.le)) subset_union_left
    exact fun i _ hx _ hy ne => (dj i hx hy ne).mono (le _) (le _)

/-- Nets in a footprint with uniformly many non-interacting layers. -/
public theorem OK.layers (hc : C.OK G.ν) (hK : IsCO K) {T : Set J} (hT : IsCompact T)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ N : ℕ, ∃ M : ℝ, 0 < M ∧
      ∀ {f : G.Foot}, f.Reads K → ∀ᶠ r in 𝓝[>] 0, ∀ A ⊆ closure (f.mask : Set H),
        ∃ s : Fin N → Finset H, (∀ i, (s i : Set H) ⊆ A) ∧
          (∀ g ∈ A, ∃ i, ∃ h ∈ s i, h⁻¹*g ∈ C.cube (a*r)) ∧
          (∑ i, ((s i).card : ℝ)) * r^n ≤ M ∧
          ∀ i, (s i : Set H).PairwiseDisjoint
            (fun g => G.shadow (G.shift f.base g) (C.cube (b*r)) T) := by
  let x := min a 1
  have hx : 0 < x := lt_min ha zero_lt_one
  obtain ⟨M,hM,layers⟩ := ok.variable_layers hc hK hT hb
  obtain ⟨N,hN⟩ := exists_nat_gt (M/x^n)
  refine ⟨N,M/x^n,by positivity,?_⟩
  intro f hf
  filter_upwards [layers hf,self_mem_nhdsWithin] with r h hr A hA
  obtain ⟨s,sub,cov,t,-,dj⟩ := h ⟨hx,min_le_right ..⟩
    ((div_le_iff₀ (pow_pos hx n)).mp hN.le) A hA
  rw [mul_comm x,mul_pow,← mul_assoc] at t
  refine ⟨s,sub,?_,(le_div_iff₀ (pow_pos hx n)).mpr t,dj⟩
  intro g hg
  obtain ⟨i,y,p,q⟩ := cov g hg
  exact ⟨i,y,p,C.cube_mono (mul_le_mul_of_nonneg_right (min_le_left ..) (le_of_lt hr)) q⟩

end OAI.NumberTheory.Langlands.Plaque.Geo
