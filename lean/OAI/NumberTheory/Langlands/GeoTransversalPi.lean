module

public import OAI.NumberTheory.Langlands.Plaque.GeoPi
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoTransversal
import OAI.NumberTheory.Langlands.MaskBounds
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Transversal with rectangular masks

For a plaque in a product geometry, a footprint's mask need not be a product.
We may pass to products, losing an arbitrarily small area and giving up exactness.
The resulting countable cover is still finite on compacta in the sense that a fixed finite
number of elements suffice there.
-/

open Set Filter MeasureTheory Topology

namespace OAI.NumberTheory.Langlands.Plaque

section Rectangles

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [BorelSpace X] [T2Space X]
  {μ : Measure X} [IsLocallyFiniteMeasure μ] {I : Type} [Fintype I]
local notation "m" => Measure.pi (fun _ : I => μ)

public lemma cover_rect (Ω : Jordan m)
    (V : I → X → Set X) (hV : ∀ i x, V i x ∈ 𝓝 x)
    (good : (I → Jordan μ) → Prop)
    (loc : ∀ᵐ x ∂m, x ∈ closure (Ω : Set (I → X)) → ∃ V ∈ 𝓝 x,
      ∀ a, univ.pi (fun i => (a i : Set X)) ⊆ V → good a)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∃ a : Fin N → I → Jordan μ,
      (∀ k i, ∃ x, ↑(a k i) ⊆ V i x) ∧
      (∀ k, ∃ x ∈ Ω, ∀ i, x i ∈ a k i) ∧
      (∀ x ∈ Ω, ∃ k, ∀ i, x i ∈ a k i) ∧
      ∀ (all : Bool) (t : Finset (Fin N)), (∀ k ∈ t, good (a k) → all) →
        ∑ k ∈ t, ∏ i, μ.real (a k i) ≤ (if all then (m).real Ω else 0) + ε := by
  classical
  obtain ⟨U,hU,op,fin,le⟩ := outer (μ := m) Ω.isJordan.compact.measure_lt_top.ne hε
  rw [Measure.real, Measure.real, Ω.isJordan.closure_mass_eq] at le
  have err := ae_iff.mp loc
  obtain ⟨Z,hZ,opZ,finZ,leZ⟩ := outer (μ := m) (ne_of_eq_of_ne err ENNReal.zero_ne_top) hε
  rw [Measure.real, Measure.real,err,ENNReal.toReal_zero] at leZ
  choose A _ sub _ using fun i => Jordan.exists_between μ
    (Ω.isJordan.compact.image (continuous_apply i)) isOpen_univ (subset_univ _)
  let l := Filter.pi fun i : I => (atBot : Filter (Finpartition (A i)))
  have ev : ∀ᶠ p in l, ∀ x ∈ closure (Ω : Set (I → X)), ∀ a : I → Jordan μ,
      (∀ i, a i ∈ (p i).parts) → (∀ i, x i ∈ a i) →
      univ.pi (fun i => (a i : Set X)) ⊆ U ∧
      (good a ∨ univ.pi (fun i => (a i : Set X)) ⊆ Z) := by
    apply eventually_compact _ _ Ω.isJordan.compact
    intro x hx
    obtain ⟨V,hV,hV'⟩ : ∃ V ∈ 𝓝 x, ∀ a, univ.pi (fun i => (a i : Set X)) ⊆ V →
        good a ∨ univ.pi (fun i => (a i : Set X)) ⊆ Z := by
      by_cases b : x ∈ Z
      · exact ⟨Z,opZ.mem_nhds b,fun _ h => .inr h⟩
      obtain ⟨V,hV,g⟩ := (not_not.mp (fun bad => b (hZ bad))) hx
      exact ⟨V,hV,fun _ h => .inl (g _ h)⟩
    obtain ⟨S,_,v,hv,h⟩ := Filter.mem_pi.mp
      (show U ∩ V ∈ Filter.pi (fun i => 𝓝 (x i)) by rw [← nhds_pi]; exact inter_mem (op.mem_nhds (hU hx)) hV)
    choose W hW e using fun i => (A i).cell_small (hv i)
    refine ⟨univ.pi W, ?_, ?_⟩
    · rw [nhds_pi]
      exact Filter.mem_pi.mpr ⟨_,finite_univ,W,hW,Subset.rfl⟩
    · have t := Filter.tendsto_pi.mp (tendsto_id (x := l))
      filter_upwards [eventually_all.mpr fun i => (t i).eventually (e i)] with p hp y hy a ha ya
      have g : univ.pi (fun i => (a i : Set X)) ⊆ U ∩ V := fun z hz => h fun i _ =>
        hp i _ (ha i) _ (hy i trivial) (ya i) (subset_closure (hz i trivial))
      exact ⟨g.trans inter_subset_left,hV' _ (g.trans inter_subset_right)⟩
  obtain ⟨p,hp,tiny⟩ := (ev.and (eventually_all.mpr fun i =>
    (Filter.tendsto_pi.mp (tendsto_id (x := l)) i).eventually
      ((A i).eventually_small (V i) (fun x _ => hV i x)))).exists
  let B := {a : (i : I) → ↥(p i).parts // ∃ x ∈ Ω, ∀ i, x i ∈ (a i).val}
  let e := (Fintype.equivFin B).symm
  let a k i := ((e k).val i).val
  refine ⟨_,a,?_,fun k => (e k).property,?_,?_⟩
  · intro k i
    obtain ⟨x,_,h⟩ := tiny i _ ((e k).val i).property
    exact ⟨x,subset_closure.trans h⟩
  · intro x hx
    choose r hr using fun i => (Jordan.mem_part (p i)
      (sub i (mem_image_of_mem _ (subset_closure hx)))).exists
    let b : B := ⟨fun i => ⟨_,(hr i).1⟩, x,hx,fun i => (hr i).2⟩
    exact ⟨e.symm b,fun i => by simpa [a,b] using (hr i).2⟩
  · let R k := univ.pi (fun i => (a k i : Set X))
    have subR k : R k ⊆ U ∧ (good (a k) ∨ R k ⊆ Z) := by
      obtain ⟨x,hx,h⟩ := (e k).property
      exact hp x (subset_closure hx) _ (fun i => ((e k).val i).property) h
    have dis : Pairwise (fun k j => Disjoint (R k) (R j)) := by
      intro k j h
      apply disjoint_left.mpr
      intro x hk hj
      apply h
      refine e.injective (Subtype.ext (funext fun i => Subtype.ext ?_))
      by_contra n
      exact disjoint_left.mp (Jordan.disjoint.mp ((p i).disjoint
        ((e k).val i).property ((e j).val i).property n)) (hk i trivial) (hj i trivial)
    intro all t ht
    have b : (m).real (⋃ k ∈ t, R k) ≤ (if all then (m).real Ω else 0) + ε := by
      split
      · exact (measureReal_mono (iUnion₂_subset fun k _ => (subR k).1) fin).trans le
      · rename_i h
        exact (measureReal_mono (iUnion₂_subset fun k hk =>
          (subR k).2.resolve_left (fun g => h (ht k hk g))) finZ).trans leZ
    refine le_trans ?_ b
    rw [measureReal_biUnion_finset (fun i _ j _ h => dis h) (fun _ _ =>
      MeasurableSet.pi (to_countable _) (fun _ _ => Jordan.measurableSet _))
      (fun k _ => (lt_of_le_of_lt (measure_mono (subR k).1) (lt_top_iff_ne_top.mpr fin)).ne)]
    simp [R,Measure.real,Measure.pi_pi,ENNReal.toReal_prod]

end Rectangles

end OAI.NumberTheory.Langlands.Plaque

open MeasureTheory Set Filter Topology MulOpposite
open scoped Pointwise

public lemma OAI.NumberTheory.Langlands.RegularSet.ae_plateau {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {s} (r : RegularSet μ s) :
    ∀ᵐ h ∂μ, ∀ᶠ y in 𝓝 h, y ∈ s ↔ h ∈ s := by
  filter_upwards [show (frontier _)ᶜ ∈ ae μ from
    mem_ae_iff.mpr (by simpa only [compl_compl] using r.null)] with h hh
  by_cases b : h ∈ closure s
  · have i := isOpen_interior.mem_nhds (show h ∈ interior s from by_contra fun h' => hh ⟨b,h'⟩)
    filter_upwards [i] with y hy
    exact iff_of_true (interior_subset hy) (interior_subset (mem_of_mem_nhds i))
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds b] with y hy
    exact iff_of_false (fun h => hy (subset_closure h)) (fun h => b (subset_closure h))

namespace OAI.NumberTheory.Langlands.Plaque.Geo

open Topology.Langlands

variable {J D H : Type} [Group J] [MulAction Jᵐᵒᵖ D]
  [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  [TopologicalSpace J] [TopologicalSpace D]
variable [Group H] [TopologicalSpace H]
  {G : Geo J D H} (ok : G.OK)

variable [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J]
  [SecondCountableTopology J] [BorelSpace J]
  [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [BorelSpace D]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [BorelSpace H]
  [Nonempty D]

include ok

omit [Nonempty D] in
public lemma OK.regular_shift {K : Subgroup J} (hK : IsCO K) {s : Set D} (hs : G.Large s) (d : D) :
    RegularSet G.ν (G.shift d ⁻¹' s) := by
  let A : Subgroup J :=
    { carrier := {j | ∀ x, op j • x ∈ s ↔ x ∈ s}
      one_mem' := fun _ => by simp
      mul_mem' := fun {j j'} hj hj' x => by rw [op_mul,mul_smul,hj',hj]
      inv_mem' := fun {j} hj x => by rw [← hj (op j⁻¹ • x), op_inv, smul_inv_smul] }
  have opA : IsOpen (A : Set J) := A.isOpen_of_mem_nhds (g := 1)
    (hs.smooth.mono fun _ hj => Set.ext_iff.mp hj)
  have c : IsCO (K ⊓ A) :=
    ⟨hK.isCompact.inter_right (A.isClosed_of_isOpen opA), hK.isOpen.inter opA⟩
  exact ok.regular_hit c hs (fun _ hj => Set.ext hj.2) d

omit [Nonempty D] in
public lemma OK.ae_plateau {K : Subgroup J} (hK : IsCO K) {s : Set D} (hs : G.Large s) (d : D) :
    ∀ᵐ h ∂G.ν, ∀ᶠ y in 𝓝 h, G.shift d y ∈ s ↔ G.shift d h ∈ s :=
  (ok.regular_shift hK hs d).ae_plateau

@[expose] public def Refines {I L : Type} (s : Set (I → D)) (parts : L → Set (I → D))
    (a : I → G.Foot) : Prop :=
  let trace := univ.pi fun i => (a i).trace
  trace ⊆ s ∧ ∀ l, trace ⊆ parts l ∨ Disjoint trace (parts l)

/-- A transversal for a large plaque in a product, by footprints with rectangular masks.
The cost bound is in the sense of arbitrary finite partial sums. Moreover except
for negligible cost, footprints stay in `s` and decide each of `parts`. -/
public theorem OK.transversal_refined {I : Type} [Fintype I] [Nonempty I] {K : Subgroup (I → J)}
    (hK : IsCO K) {s : Set (I → D)}
    (hs : letI := piAction J D I; (G.pi I).Large s)
    (fix : letI := piAction J D I; Plaques.Fixed K s)
    {L : Type} [Finite L] (parts : L → Set (I → D))
    (hp : letI := piAction J D I; ∀ l, (G.pi I).Large (parts l))
    {ε : ℝ} (hε : 0 < ε) :
    letI := piAction J D I
    ∃ a : ℕ → I → G.Foot,
      (∀ C : Set (I → D), IsCompact C → ∃ N : ℕ, ∀ x ∈ s ∩ C,
        ∃ n < N, ∃ j ∈ K, ∀ i, ∃ y ∈ (a n i).trace, G.Blur ((op j • x) i) y) ∧
      (∀ t : Finset ℕ, ∑ n ∈ t, ∏ i, (a n i).area ≤
        (G.pi I).μ.real s / (G.pi I).vol.real K + ε) ∧
      ∀ t : Finset ℕ, (∀ n ∈ t, ¬Refines s parts (a n)) →
        ∑ n ∈ t, ∏ i, (a n i).area ≤ ε := by
  classical
  let := piAction J D I
  have p := ok.pi I
  let := ok.isHaarMeasure
  let := p.prob
  obtain ⟨w,r,-,d,l,e⟩ := p.countable_tubes hK hs fix (fun _ => univ) (fun _ => univ_mem)
  obtain ⟨δ,hδ,δsum⟩ := (to_countable (univ : Set ℕ)).exists_pos_forall_sum_le hε

  let good n (b : I → Jordan G.ν) := Refines (G := G) s parts (fun i => ⟨(w n).base i,b i⟩)
  have loc n : ∀ᵐ x ∂(G.pi I).ν, x ∈ closure ((w n).mask : Set (I → H)) →
      ∃ V ∈ 𝓝 x, ∀ a : I → Jordan G.ν, univ.pi (fun i => (a i : Set H)) ⊆ V → good n a := by
    filter_upwards [p.ae_plateau hK hs (w n).base,
      eventually_all.mpr fun l => p.ae_plateau hK (hp l) (w n).base] with x xs xl hx
    let z := (G.pi I).shift (w n).base x
    obtain ⟨u,hu,wu⟩ := mem_closure_iff_nhds.mp hx _ xs
    have hz : z ∈ s := hu.mp (e.subset ((subset_iUnion _ n) (p.trace_subset (w n) K ⟨_,wu,rfl⟩)))
    refine ⟨_, xs.and (eventually_all.mpr xl), ?_⟩
    intro a ha
    have sub (y : I → D) (hy : ∀ i, y i ∈ (Geo.Foot.mk (G := G) ((w n).base i) (a i)).trace) :
        y ∈ s ∧ ∀ l, y ∈ parts l ↔ z ∈ parts l := by
      choose v hv eq using hy
      have : (G.pi I).shift (w n).base v = y := funext eq
      subst y
      have h := ha (show v ∈ _ from fun i _ => hv i)
      exact ⟨h.1.mpr hz,h.2⟩
    refine ⟨fun y hy => (sub y (fun i => hy i trivial)).1,fun l => ?_⟩
    by_cases hz : z ∈ parts l
    · exact .inl fun y hy => ((sub y (fun i => hy i trivial)).2 l).mpr hz
    · exact .inr (disjoint_left.mpr fun {y} hy h => hz (((sub y (fun i => hy i trivial)).2 l).mp h))
  choose M b _ _ cv le using fun n => cover_rect (μ := G.ν) (w n).mask
    (fun _ _ => univ) (fun _ _ => univ_mem) _ (loc n) (δ n) (hδ n)
  let T := (n : ℕ) × Option (Fin (M n))
  have : Infinite T := Infinite.of_injective (fun n => (⟨n,none⟩ : T))
    (fun _ _ h => congrArg Sigma.fst h)
  let := Denumerable.ofEncodableOfInfinite T
  let f := Denumerable.eqv T
  let a (z : T) (i : I) : G.Foot :=
    ⟨(w z.1).base i, z.2.elim ⊥ (fun k => b z.1 k i)⟩
  refine ⟨fun n => a (f.symm n), ?_, ?_⟩
  · intro C hC
    let u := (l.finite_nonempty_inter_compact hC).toFinset.sigma
      (fun n => (Finset.univ : Finset (Option (Fin (M n)))))
    refine ⟨u.sup f + 1, ?_⟩
    rintro x ⟨hx,hxC⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp (e.symm.subset hx)
    obtain ⟨j,hj,_,⟨h,hh,rfl⟩,v,hv⟩ := (p.tube_iff_blur _ _).mp hn
    obtain ⟨k,hk⟩ := cv n h hh
    refine ⟨f ⟨n,some k⟩, Nat.lt_succ_of_le (Finset.le_sup ?_), j,hj, ?_⟩
    · exact Finset.mem_sigma.mpr ⟨(Finite.mem_toFinset _).mpr ⟨x,hn,hxC⟩,
        Finset.mem_univ _⟩
    · simp only [f.symm_apply_apply]
      change I → G.V at v
      intro i
      exact ⟨_,⟨_,hk i,rfl⟩,v i,congrFun hv i⟩
  · suffices bound : ∀ (all : Bool) (t : Finset ℕ),
        (∀ n ∈ t, Refines s parts (a (f.symm n)) → all) →
        ∑ n ∈ t, ∏ i, (a (f.symm n) i).area ≤
          (if all then (G.pi I).μ.real s / (G.pi I).vol.real K else 0) + ε by
      constructor
      · intro t
        simpa using bound true t (fun _ _ _ => rfl)
      · intro t h
        simpa using bound false t (fun n hn g => (h n hn g).elim)
    intro all t ht
    let u := t.map f.symm.toEmbedding
    let q := u.image Sigma.fst
    let v n := Finset.univ.filter fun k => (⟨n,k⟩ : T) ∈ u
    calc
      _ = ∑ z ∈ u, ∏ i, (a z i).area := (Finset.sum_map ..).symm
      _ ≤ ∑ z ∈ q.sigma v, ∏ i, (a z i).area :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun z hz => Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hz,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩⟩)
          (fun _ _ _ => Finset.prod_nonneg (fun _ _ => Foot.area_nonneg _))
      _ ≤ ∑ n ∈ q, ((if all then (w n).area else 0) + δ n) := by
        rw [Finset.sum_sigma]
        apply Finset.sum_le_sum
        intro n _
        unfold v
        rw [Finset.sum_filter,Fintype.sum_option]
        have hz : ∏ i, (a ⟨n,none⟩ i).area = 0 := by
          simp [a,Foot.area]
        rw [hz,ite_self,zero_add, ← Finset.sum_filter]
        refine le n all _ ?_
        intro k hk g
        obtain ⟨i,hi,e⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hk).2
        change f.symm i = _ at e
        exact ht i hi (by rw [e]; exact g)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        refine add_le_add ?_ (δsum q (subset_univ _))
        by_cases h : all <;> simp only [h,ite_true]
        swap
        · simp
        rw [← Finset.sum_attach, Finset.attach_eq_univ,
          p.union_area hK (fun i : q => w i) (fun i => r i.val)
          (fun i j h => d (Subtype.val_injective.ne h))]
        exact div_le_div_of_nonneg_right
          (measureReal_mono (iUnion_subset fun n => (subset_iUnion _ n.val).trans e.subset))
          (p.vol_pos hK).le

/-- A transversal for a large plaque in a product, by footprints with rectangular masks.
The cost bound is in the sense of arbitrary finite partial sums. -/
public theorem OK.transversal {I : Type} [Fintype I] [Nonempty I] {K : Subgroup (I → J)}
    (hK : IsCO K) {s : Set (I → D)}
    (hs : letI := piAction J D I; (G.pi I).Large s)
    (fix : letI := piAction J D I; Plaques.Fixed K s)
    {ε : ℝ} (hε : 0 < ε) :
    letI := piAction J D I
    ∃ a : ℕ → I → G.Foot,
      (∀ C : Set (I → D), IsCompact C → ∃ N : ℕ, ∀ x ∈ s ∩ C,
        ∃ n < N, ∃ j ∈ K, ∀ i, ∃ y ∈ (a n i).trace, G.Blur ((op j • x) i) y) ∧
      ∀ t : Finset ℕ, ∑ n ∈ t, ∏ i, (a n i).area ≤
        (G.pi I).μ.real s / (G.pi I).vol.real K + ε := by
  let := piAction J D I
  obtain ⟨a,c,b,-⟩ := ok.transversal_refined hK hs fix (fun _ : Unit => s)
    (fun _ => hs) hε
  exact ⟨a,c,b⟩

end OAI.NumberTheory.Langlands.Plaque.Geo
