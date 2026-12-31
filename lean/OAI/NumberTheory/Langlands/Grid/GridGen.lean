module

public import OAI.Combinatorics.Langlands.UpperCodes.GridCode
import Mathlib.MeasureTheory.Measure.Regular
import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Tactic.Linarith

/-!
# Generating measured grids

A grid can be specified by generators alone when the rank of every lattice expression
matches its measure. The proof extends an isometry (for symmetric difference and
rank distance) by density and completeness, then recovers the lattice operations.
-/

@[expose] public section

noncomputable section

/-!
## Generating upper events by positive formulas

A countable family of upper events reflecting order generates a dense sublattice,
for symmetric difference in any finite measure (`Grid.exists_expr`). We use the
resulting order embedding into a Cantor cube, where compact sets can be separated
by one lattice expression.
-/

namespace OAI.NumberTheory.Langlands.Grid

open Combinatorics.Langlands

open MeasureTheory Set
open scoped symmDiff

/-- A lattice expression in variables indexed by `ι`. -/
inductive Expr (ι : Type*)
  | var (i : ι)
  | top
  | bot
  | sup (p q : Expr ι)
  | inf (p q : Expr ι)

variable {ι Ω : Type*}

namespace Expr

variable {L : Type*} [Lattice L] [BoundedOrder L]

@[simp] def eval (p : Expr ι) (x : ι → L) : L :=
  match p with
  | .var i => x i
  | .top => ⊤
  | .bot => ⊥
  | .sup p q => p.eval x ⊔ q.eval x
  | .inf p q => p.eval x ⊓ q.eval x

theorem upperEvent [Preorder Ω] [MeasurableSpace Ω]
    {f : ι → Set Ω} (hf : ∀ i, UpperEvent (f i)) (p : Expr ι) :
    UpperEvent (p.eval f) := by
  induction p with
  | var i => exact hf i
  | top => exact .univ
  | bot => exact .empty
  | sup _ _ h k => exact h.union k
  | inf _ _ h k => exact h.inter k


theorem isClopen [TopologicalSpace Ω]
    {f : ι → Set Ω} (hf : ∀ i, IsClopen (f i)) (p : Expr ι) :
    IsClopen (p.eval f) := by
  induction p with
  | var i => exact hf i
  | top => exact isClopen_univ
  | bot => exact isClopen_empty
  | sup _ _ h k => exact h.union k
  | inf _ _ h k => exact h.inter k

theorem preimage {Θ : Type*} (e : Θ → Ω) (f : ι → Set Ω) (p : Expr ι) :
    e ⁻¹' (p.eval f) = p.eval (fun i => e ⁻¹' (f i)) := by
  induction p with
  | sup p q h k => exact congrArg₂ (· ∪ ·) h k
  | inf p q h k => exact congrArg₂ (· ∩ ·) h k
  | _ => rfl

end Expr

theorem cut_eval [Preorder Ω] [MeasurableSpace Ω] {L : Type*}
    [CompleteLattice L] [Ranked L] [CutOK L]
    (G : Grid Ω L) {f : ι → Set Ω} (hf : ∀ i, UpperEvent (f i)) (p : Expr ι) :
    G.cut (p.eval f) = p.eval (fun i => G.cut (f i)) := by
  induction p with
  | var => rfl
  | top => exact G.cut_univ
  | bot => exact G.cut_empty
  | sup p q h k => exact
      (G.cut_union (p.upperEvent hf) (q.upperEvent hf)).trans (congrArg₂ (· ⊔ ·) h k)
  | inf p q h k => exact
      (G.cut_inter (p.upperEvent hf) (q.upperEvent hf)).trans (congrArg₂ (· ⊓ ·) h k)


theorem separates [TopologicalSpace Ω]
    {f : ι → Set Ω} (hf : ∀ i, IsClopen (f i))
    {s t : Set Ω} (hs : IsCompact s) (ht : IsCompact t)
    (h : ∀ x ∈ s, ∀ y ∈ t, ∃ i, x ∈ f i ∧ y ∉ f i) :
    ∃ p : Expr ι, s ⊆ p.eval f ∧ t ⊆ (p.eval f)ᶜ := by
  have key (x) (hx : x ∈ s) : ∃ p : Expr ι, x ∈ p.eval f ∧ t ⊆ (p.eval f)ᶜ := by
    let P := {p : Expr ι // x ∈ p.eval f}
    have : Nonempty P := ⟨.top, trivial⟩
    let U (p : P) := (p.1.eval f)ᶜ
    have hc : t ⊆ ⋃ p, U p := by
      intro y hy
      obtain ⟨i, hi, hi'⟩ := h x hx y hy
      exact mem_iUnion.mpr ⟨⟨.var i, hi⟩, hi'⟩
    have hd : Directed (· ⊆ ·) U := fun p q =>
      ⟨⟨.inf p.1 q.1, p.2, q.2⟩, compl_subset_compl.mpr inter_subset_left,
        compl_subset_compl.mpr inter_subset_right⟩
    obtain ⟨p, hp⟩ := ht.elim_directed_cover U (fun p => (p.1.isClopen hf).compl.isOpen) hc hd
    exact ⟨p.1, p.2, hp⟩
  let P := {p : Expr ι // t ⊆ (p.eval f)ᶜ}
  have : Nonempty P := ⟨.bot, fun _ _ k => k⟩
  let U (p : P) := p.1.eval f
  have hc : s ⊆ ⋃ p, U p := by
    intro x hx
    obtain ⟨p, hp, hp'⟩ := key x hx
    exact mem_iUnion.mpr ⟨⟨p, hp'⟩, hp⟩
  have hd : Directed (· ⊆ ·) U := by
    intro p q
    refine ⟨⟨.sup p.1 q.1, ?_⟩, subset_union_left, subset_union_right⟩
    rintro x hx (hp|hq)
    · exact p.2 hx hp
    · exact q.2 hx hq
  obtain ⟨p, hp⟩ := hs.elim_directed_cover U (fun p => (p.1.isClopen hf).isOpen) hc hd
  exact ⟨p.1, hp, p.2⟩

/-- Positive coordinate tests on a cube. -/
def bit (i : ι) : Set (ι → Bool) := {x | x i = true}

theorem isClopen_bit (i : ι) : IsClopen (bit i) :=
  (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply i)

theorem upperEvent_bit (i : ι) : UpperEvent (bit i) where
  meas := (measurable_pi_apply i : Measurable (fun x : ι → Bool => x i))
    (measurableSet_singleton true)
  upper := by
    intro x y h hx
    have hx' : x i = true := hx
    have := h i
    rw [hx'] at this
    exact le_antisymm le_top this

theorem le_of_bit {x y : ι → Bool} (h : ∀ i, x ∈ bit i → y ∈ bit i) : x ≤ y := by
  intro i
  have : x i = true → y i = true := h i
  cases hx : x i
  · simp
  · rw [this hx]

@[simp] theorem code_mem_bit (f : ι → Set Ω) (x i) :
    UpperCodes.code f x ∈ bit i ↔ x ∈ f i :=
  UpperCodes.code_eq_true ..


variable [Countable ι] [PartialOrder Ω] [MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- Positive lattice expressions in countably many tests approximate any upper event. -/
theorem exists_expr
    {f : ι → Set Ω} (hf : ∀ i, UpperEvent (f i))
    (hr : ∀ x y, (∀ i, x ∈ f i → y ∈ f i) → x ≤ y)
    (μ : Measure Ω) [IsFiniteMeasure μ] {s : Set Ω} (hs : UpperEvent s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Expr ι, μ.real (s ∆ p.eval f) < ε := by
  let e := UpperCodes.code f
  have he : MeasurableEmbedding e := UpperCodes.measurableEmbedding_code hf hr
  have inner (A : Set Ω) (hA : MeasurableSet A) :
      ∃ K ⊆ e '' A, IsCompact K ∧ μ.real (A \ e ⁻¹' K) < ε / 2 := by
    obtain ⟨K, hK, hK', hμ⟩ := (he.measurableSet_image.mpr hA).exists_isCompact_sdiff_lt
      (measure_ne_top (μ.map e) _) (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
    rw [he.map_apply, preimage_sdiff, preimage_image_eq _ he.injective] at hμ
    refine ⟨K, hK, hK', ?_⟩
    rw [← ENNReal.ofReal_lt_ofReal_iff (half_pos hε), ofReal_measureReal]
    exact hμ
  obtain ⟨A, ha, ha', haμ⟩ := inner s hs.meas
  obtain ⟨B, hb, hb', hbμ⟩ := inner sᶜ hs.meas.compl
  have sep : ∀ x ∈ A, ∀ y ∈ B, ∃ i, x ∈ bit i ∧ y ∉ bit i := by
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := ha hx
    obtain ⟨v, hv, rfl⟩ := hb hy
    simp only [e, code_mem_bit]
    by_contra! h
    exact hv (hs.upper (hr u v h) hu)
  obtain ⟨p, pa, pb⟩ := separates isClopen_bit ha' hb' sep
  have cut : p.eval f = e ⁻¹' p.eval bit := by
    rw [p.preimage, show (fun i => e ⁻¹' bit i) = f from
      funext fun i => Set.ext fun x => code_mem_bit ..]
  have sub : (s ∆ p.eval f) ⊆ (s \ e ⁻¹' A) ∪ (sᶜ \ e ⁻¹' B) := by
    rw [cut]
    rintro x (⟨hx, hn⟩|⟨hx, hn⟩)
    · exact .inl ⟨hx, fun h => hn (pa h)⟩
    · exact .inr ⟨hn, fun h => pb h hx⟩
  refine ⟨p, (measureReal_mono sub).trans_lt ((measureReal_union_le ..).trans_lt ?_)⟩
  simpa only [add_halves] using add_lt_add haμ hbμ

theorem measure_ext_eval {f : ι → Set Ω} (hf : ∀ i, UpperEvent (f i))
    (hr : ∀ x y, (∀ i, x ∈ f i → y ∈ f i) → x ≤ y)
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (eq : ∀ p : Expr ι, μ.real (p.eval f) = ν.real (p.eval f)) : μ = ν := by
  refine UpperCodes.measure_ext hf hr (C := range (fun p : Expr ι => p.eval f))
    ?_ (fun i => ⟨.var i, rfl⟩) ?_ ⟨.top, rfl⟩ ?_
  · rintro _ ⟨p, rfl⟩
    exact (p.upperEvent hf).meas
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ _
    exact ⟨.inf p q, rfl⟩
  · rintro _ ⟨p, rfl⟩
    exact eq p

end OAI.NumberTheory.Langlands.Grid

/-! ## Extension -/

namespace OAI.NumberTheory.Langlands.Grid

open MeasureTheory Set
open scoped symmDiff

open Filter Topology in
private theorem extend {I X Y : Type*}
    [PseudoMetricSpace X] [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
    (u : I → X) (v : I → Y) (h : ∀ i j, dist (v i) (v j) = dist (u i) (u j))
    {P : X → Prop} (hd : ∀ x, P x → ∀ ε > 0, ∃ i, dist x (u i) < ε) :
    ∃ g : X → Y, (∀ i, g (u i) = v i) ∧
      ∀ s t, P s → P t → dist (g s) (g t) = dist s t := by
  let good (s : X) (a : Y) : Prop := ∃ i : ℕ → I,
    Tendsto (u ∘ i) atTop (𝓝 s) ∧ Tendsto (v ∘ i) atTop (𝓝 a)
  have good_dist {s a t b} (hs : good s a) (ht : good t b) : dist a b = dist s t := by
    obtain ⟨i, hi, hi'⟩ := hs
    obtain ⟨j, hj, hj'⟩ := ht
    exact tendsto_nhds_unique ((hi'.dist hj').congr (fun n => h (i n) (j n))) (hi.dist hj)
  have ex (s) (hs : s ∈ closure (range u)) : ∃ a, good s a := by
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff_seq_limit.mp hs
    choose i hi using hw
    have hu : Tendsto (u ∘ i) atTop (𝓝 s) := hw'.congr fun n => (hi n).symm
    have hc : CauchySeq (v ∘ i) := by
      simpa only [Metric.cauchySeq_iff, Function.comp_apply, h] using hu.cauchySeq
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨a, i, hu, ha⟩
  choose! g hg using ex
  have dens (s) (hs : P s) : s ∈ closure (range u) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨i, hi⟩ := hd s hs ε hε
    exact ⟨_, mem_range_self i, hi⟩
  refine ⟨g, fun i => ?_, fun s t hs ht => good_dist (hg s (dens s hs)) (hg t (dens t ht))⟩
  have hi : good (u i) (v i) := ⟨fun _ => i, tendsto_const_nhds, tendsto_const_nhds⟩
  rw [← dist_eq_zero, good_dist (hg _ (subset_closure (mem_range_self i))) hi, dist_self]

variable {Ω L : Type*} [PartialOrder Ω] [MeasurableSpace Ω]
  [CompleteLattice L] [Ranked L] [CutOK L]

private theorem mass_diff (μ : Measure Ω) [IsFiniteMeasure μ] {s t : Set Ω}
    (hs : UpperEvent s) (ht : UpperEvent t) :
    μ.real (s ∆ t) = μ.real (s ∪ t) - μ.real (s ∩ t) := by
  rw [symmDiff_eq_sup_sdiff_inf]
  exact measureReal_sdiff (inter_subset_left.trans subset_union_left) (hs.meas.inter ht.meas)


/-- A grid can be specified by distances. -/
theorem exists_of_isometry {μ : Measure Ω} [IsFiniteMeasure μ]
    (g : Set Ω → L) (ge : g ∅ = ⊥) (gu : g univ = ⊤)
    (gd : ∀ s t, UpperEvent s → UpperEvent t → rdist (g s) (g t) = μ.real (s ∆ t)) :
    ∃ G : Grid Ω L, G.law = μ ∧ ∀ s, UpperEvent s → G.cut s = g s := by
  have hr {s} (hs : UpperEvent s) : rk (g s) = μ.real s := by
    simpa [ge, rdist_eq, show s ∆ ∅ = s from symmDiff_bot s] using gd s ∅ hs .empty
  have pair {s t} (hs : UpperEvent s) (ht : UpperEvent t) :
      rk (g s ⊔ g t) = rk (g (s ∪ t)) ∧ rk (g s ⊓ g t) = rk (g (s ∩ t)) := by
    rw [hr (hs.union ht), hr (hs.inter ht)]
    have h := gd s t hs ht
    have h' := rk_sup_add_rk_inf (g s) (g t)
    rw [rdist_eq, mass_diff μ hs ht] at h
    rw [hr hs, hr ht, ← measureReal_union_add_inter ht.meas] at h'
    constructor <;> linarith
  have mono {s t} (hs : UpperEvent s) (ht : UpperEvent t) (hst : s ⊆ t) : g s ≤ g t := by
    have h := (pair hs ht).1
    rw [union_eq_self_of_subset_left hst] at h
    exact le_sup_left.trans (eq_of_le_of_rk_ge le_sup_right h.le).ge
  refine ⟨Grid.of μ g ?_ ?_ gu hr, rfl, fun s hs => cut_of _ _ _ _ _ _ hs⟩
  · intro s t hs ht
    symm
    exact eq_of_le_of_rk_ge
      (sup_le (mono hs (hs.union ht) subset_union_left)
        (mono ht (hs.union ht) subset_union_right))
      (pair hs ht).1.ge
  · intro s t hs ht
    exact eq_of_le_of_rk_ge
      (le_inf (mono (hs.inter ht) hs inter_subset_left)
        (mono (hs.inter ht) ht inter_subset_right))
      (pair hs ht).2.le

variable [StandardBorelSpace Ω]

theorem exists_of_tests {ι : Type*} [Countable ι]
    {f : ι → Set Ω} (hf : ∀ i, UpperEvent (f i))
    (hr : ∀ x y, (∀ i, x ∈ f i → y ∈ f i) → x ≤ y)
    {μ : Measure Ω} [IsFiniteMeasure μ] {x : ι → L}
    (h : ∀ p : Expr ι, rk (p.eval x) = μ.real (p.eval f)) :
    ∃ G : Grid Ω L, G.law = μ ∧ ∀ i, G.cut (f i) = x i := by
  have ext : ∃ g : Set Ω → L, (∀ p : Expr ι, g (p.eval f) = p.eval x) ∧
      ∀ s t, UpperEvent s → UpperEvent t → rdist (g s) (g t) = μ.real (s ∆ t) := by
    have hd (p q : Expr ι) : rdist (p.eval x) (q.eval x) = μ.real (p.eval f ∆ q.eval f) := by
      rw [rdist_eq, mass_diff μ (p.upperEvent hf) (q.upperEvent hf)]
      exact congrArg₂ (· - ·) (h (.sup p q)) (h (.inf p q))
    let := Ranked.metricSpace L
    have := RankMetric.completeSpace L
    let : PseudoMetricSpace (Set Ω) := {
      dist s t := μ.real (s ∆ t)
      dist_self s := by simp
      dist_comm s t := by rw [symmDiff_comm]
      dist_triangle _ _ _ := measureReal_symmDiff_le _
    }
    exact extend (fun p : Expr ι => p.eval f) (fun p => p.eval x) hd
      (P := UpperEvent) (fun _ hs _ hε => exists_expr hf hr μ hs hε)
  obtain ⟨g, hg, gd⟩ := ext
  obtain ⟨G, hl, hc⟩ := exists_of_isometry g (hg .bot) (hg .top) gd
  exact ⟨G, hl, fun i => (hc _ (hf i)).trans (hg (.var i))⟩

/-- To put the cuts of a grid in a closed sublattice it suffices to test
on generators. -/
theorem cut_induction [MetricSpace L] [RankMetric L]
    (G : Grid Ω L) {ι : Type*} [Countable ι]
    {f : ι → Set Ω} (hf : ∀ i, UpperEvent (f i))
    (hr : ∀ x y, (∀ i, x ∈ f i → y ∈ f i) → x ≤ y)
    {P : L → Prop} (hc : IsClosed {x | P x})
    (top : P ⊤) (bot : P ⊥)
    (sup : ∀ x y, P x → P y → P (x ⊔ y))
    (inf : ∀ x y, P x → P y → P (x ⊓ y))
    (ht : ∀ i, P (G.cut (f i))) {s} (hs : UpperEvent s) :
    P (G.cut s) := by
  apply hc.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨p, hp⟩ := exists_expr hf hr G.law hs hε
  refine ⟨G.cut (p.eval f), ?_, ?_⟩
  · rw [G.cut_eval hf]
    clear hp
    induction p with
    | var i => exact ht i
    | top => exact top
    | bot => exact bot
    | sup _ _ h k => exact sup _ _ h k
    | inf _ _ h k => exact inf _ _ h k
  · rw [dist_eq_rdist, G.rdist_cut hs (p.upperEvent hf)]
    exact hp

end OAI.NumberTheory.Langlands.Grid
