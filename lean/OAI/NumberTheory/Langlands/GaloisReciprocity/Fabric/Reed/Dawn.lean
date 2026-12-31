module

public import OAI.NumberTheory.Langlands.Profile.Margin
public import OAI.NumberTheory.Langlands.Profile.Zoom
public import OAI.NumberTheory.Langlands.Profile.Thin
public import OAI.NumberTheory.Langlands.Profile.FiberCrossing

/-!
# Crossing coordinates on the diagonal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  [SecondCountableTopology G]

open Filter _root_.MeasureTheory TimeGroup

/-- Address at a low-high crossing, on a port (true = high). -/
def address (b : Bool) {Z : Type} [Mul Z] (z u : Z) : Z :=
  if b then u * z else u

variable (b : Bool) (p f : Profile G) (z : TimeGroup G)

def Deep (d : ℝ) : Prop :=
  ∀ u, p (address b z u) ≠ 0 → f (address (!b) z u) ≠ 0 →
    scale u * (p (address b z u) + f (address (!b) z u)) ≤ d

def Buried (d : ℝ) : Prop :=
  ∀ u, f (address (!b) z u) ≠ 0 →
    d ≤ scale u * (p (address b z u) - f (address (!b) z u))

def gleam : Profile G :=
  if b then f.crossing p else p.crossing f

theorem gleam_mass :
    (gleam b p f).mass = if b then f.moment * p.mass else p.moment * f.mass := by
  cases b <;> simp [gleam, Profile.mass_crossing]

theorem gleam_apply : gleam b p f z =
    ∫ u, scale u * p (address b z u) * f (address (!b) z u) ∂kappa G := by
  cases b <;>
    simp [gleam, Profile.crossing_apply, Profile.interaction, address] <;>
    apply integral_congr_ae <;> filter_upwards with u <;> ring

open scoped Pointwise

omit [CompactSpace G] in
theorem deep_large [T2Space G] :
    ∀ᶠ D : Profile G in atTop, ∀ z, Deep b p f z (D z) := by
  obtain ⟨P,hP⟩ := p.bdd
  obtain ⟨F,hF⟩ := f.bdd
  let K := tsupport p ∪ tsupport f
  have hK : IsCompact K := p.hasCompactSupport.union f.hasCompactSupport
  obtain ⟨S,hS⟩ := hK.bddAbove_image continuous_scale.continuousOn
  have h := hK.inv.mul hK
  filter_upwards [eventually_ge_atTop (Profile.strip h.measurableSet h.closure
    (S*(P+F)).toNNReal)] with D hD
  intro z u hp hf
  have km : u ∈ K ∧ u*z ∈ K := by
    have i := Or.inl (subset_tsupport p hp) (b := address b z u ∈ tsupport f)
    have j := Or.inr (subset_tsupport f hf) (a := address (!b) z u ∈ tsupport p)
    cases b
    · exact ⟨i,j⟩
    · exact ⟨j,i⟩
  have hz : z ∈ K⁻¹ * K := by
    simpa using Set.mul_mem_mul (Set.inv_mem_inv.mpr km.1) km.2
  refine le_trans ?_ (hD z)
  rw [Profile.coe_strip, Set.indicator_of_mem hz]
  refine le_trans (b := S*(P+F)) ?_ (le_max_left ..)
  have su : scale u ≤ S := hS (Set.mem_image_of_mem _ km.1)
  exact mul_le_mul su (add_le_add ((le_abs_self _).trans (hP _))
    ((le_abs_self _).trans (hF _))) (add_nonneg (p.nonneg _) (f.nonneg _))
    ((scale_pos u).le.trans su)

open _root_.Topology

omit [CompactSpace G] [SecondCountableTopology G] in
theorem buried_margin (hp : Continuous p) (c : Profile G)
    (hc : c.Margin (if b then p else p.dual)) :
    ∀ᶠ f in Profile.thin G, ∀ z, c z ≠ 0 → Buried b p f z (c z) := by
  let low (y z : TimeGroup G) := if b then y else y * z⁻¹
  let W : Set ((TimeGroup G × ℝ) × TimeGroup G) :=
    {t | c t.2 < scale (low t.1.1 t.2) *
      (p (address b t.2 (low t.1.1 t.2)) - t.1.2)}
  have wo : IsOpen W := by
    refine isOpen_lt (hc.continuous.comp continuous_snd) ?_
    cases b <;> simp only [address,low, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have h : {(1,0)} ×ˢ tsupport c ⊆ W := by
    rintro ⟨_,z⟩ ⟨rfl,hz⟩
    have k := hc.lt z hz
    cases b <;> simpa [W, address, low, Profile.dual_apply, div_eq_inv_mul] using k
  obtain ⟨s,t,hs,_,hi,hj,hk⟩ := generalized_tube_lemma isCompact_singleton
    c.hasCompactSupport wo h
  have hm := hs.mem_nhds (hi (Set.mem_singleton _))
  rw [nhds_prod_eq] at hm
  obtain ⟨U,hU,V,hV,hs⟩ := mem_prod_iff.mp hm
  obtain ⟨δ,hδ,hd⟩ := (eventually_mem_nhdsWithin.and
    (show V ∈ 𝓝[>] 0 from mem_nhdsWithin_of_mem_nhds hV)).exists
  refine Profile.eventually_thin.mpr ⟨U,hU,δ,hδ,?_⟩
  intro f hf z hz u hu
  let y := address (!b) z u
  obtain ⟨hy,hf⟩ := Profile.thin_one.mp hf
  have ht : c z < scale (low y z) * (p (address b z (low y z)) - δ) :=
    hk (show ((y,δ),z) ∈ s ×ˢ t from ⟨hs ⟨hy hu,hd⟩, hj (subset_tsupport c hz)⟩)
  have e : low y z = u := by cases b <;> simp [low, address,y]
  rw [e] at ht
  exact ht.le.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (hf y) _) (scale_pos _).le)

theorem continuous_approx [T2Space G] :
    ∃ D : Profile G, p ≤ D ∧
      ∃ a : ℕ → Profile G, (∀ n, a n ≤ D) ∧ (∀ n, Continuous (a n)) ∧
        Tendsto a atTop (𝓝 p) := by
  obtain ⟨P,hP⟩ := p.bdd
  have le (x) : p x ≤ P := (le_abs_self _).trans (hP x)
  obtain ⟨V,ho,hv,_,hk⟩ := exists_open_between_and_isCompact_closure p.hasCompactSupport
    isOpen_univ (Set.subset_univ _)
  let D := Profile.strip ho.measurableSet hk P.toNNReal
  have hD (q : Profile G) (hq : tsupport q ⊆ V) (h : ∀ x, q x ≤ P) : q ≤ D := by
    intro x
    by_cases hx : q x = 0
    · rw [hx]; exact D.nonneg _
    unfold D
    rw [Profile.coe_strip, Set.indicator_of_mem (hq (subset_tsupport q hx))]
    exact (h x).trans (le_max_left ..)
  have h : p ∈ closure {q : Profile G | q ≤ D ∧ Continuous q} := by
    rw [Metric.mem_closure_iff]
    intro ε he
    obtain ⟨f,hf,hv,hb,d⟩ := p.exists_lsc_approx ho hv le (half_pos he)
    obtain ⟨g,hg,s⟩ := Profile.exists_margin hf (half_pos he)
    exact ⟨g, ⟨hg.le.trans (hD f hv hb),hg.continuous⟩,
      (dist_triangle p f g).trans_lt ((add_lt_add d ((dist_comm ..).trans_lt s)).trans_eq
        (add_halves ε))⟩
  obtain ⟨a,ha,l⟩ := mem_closure_iff_seq_limit.mp h
  exact ⟨D,hD p hv le,a,(fun n => (ha n).1), (fun n => (ha n).2), l⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
