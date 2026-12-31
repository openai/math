module

public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.UpperLower.Basic

/-!
# Measured grids in ranked lattices

The grids of P1 (calculus:grid), in a presentation also convenient outside finite families
of scores. A measured grid is a joint law of events with all measurable upper sets realized
as cuts. Its union and intersection operations correspond exactly to join and meet.
Not every family of cuts admits a common grid (the lattice needn't be distributive).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Set

variable {Ω Θ : Type*} [Preorder Ω] [MeasurableSpace Ω] [Preorder Θ] [MeasurableSpace Θ]

/-- A measurable upper set. -/
structure UpperEvent (s : Set Ω) : Prop where
  meas : MeasurableSet s
  upper : IsUpperSet s

namespace UpperEvent

variable {s t : Set Ω}

@[simp] theorem empty : UpperEvent (∅ : Set Ω) := ⟨.empty, fun _ _ _ h => h⟩

@[simp] theorem univ : UpperEvent (univ : Set Ω) := ⟨.univ, fun _ _ _ h => h⟩

theorem union (hs : UpperEvent s) (ht : UpperEvent t) : UpperEvent (s ∪ t) :=
  ⟨hs.meas.union ht.meas, hs.upper.union ht.upper⟩


theorem inter (hs : UpperEvent s) (ht : UpperEvent t) : UpperEvent (s ∩ t) :=
  ⟨hs.meas.inter ht.meas, hs.upper.inter ht.upper⟩

theorem prod {u : Set Θ} (hs : UpperEvent s) (hu : UpperEvent u) : UpperEvent (s ×ˢ u) :=
  ⟨hs.meas.prod hu.meas, fun _ _ h hxu => ⟨hs.upper h.1 hxu.1, hu.upper h.2 hxu.2⟩⟩

theorem preimage {f : Θ → Ω} (hs : UpperEvent s) (hf : Measurable f) (hm : Monotone f) :
    UpperEvent (f ⁻¹' s) :=
  ⟨hf hs.meas, fun _ _ h hx => hs.upper (hm h) hx⟩

theorem fst (hs : UpperEvent s) : UpperEvent (Prod.fst ⁻¹' s : Set (Ω × Θ)) :=
  hs.preimage measurable_fst monotone_fst

theorem snd (hs : UpperEvent s) : UpperEvent (Prod.snd ⁻¹' s : Set (Θ × Ω)) :=
  hs.preimage measurable_snd monotone_snd

end UpperEvent

/-- A finite measured space with upper events realized as cuts in the lattice L. -/
structure Grid (Ω : Type*) [Preorder Ω] [MeasurableSpace Ω] (L : Type*)
    [CompleteLattice L] [Ranked L] where
  law : Measure Ω
  finiteLaw : IsFiniteMeasure law
  cut : Set Ω → L
  cut_union {s t} : UpperEvent s → UpperEvent t → cut (s ∪ t) = cut s ⊔ cut t
  cut_inter {s t} : UpperEvent s → UpperEvent t → cut (s ∩ t) = cut s ⊓ cut t
  cut_univ : cut univ = ⊤
  rk_cut {s} : UpperEvent s → rk (cut s) = law.real s
  cut_invalid {s} : ¬UpperEvent s → cut s = ⊥


namespace Grid

attribute [instance] finiteLaw
attribute [simp] cut_univ

variable {L : Type*} [CompleteLattice L] [Ranked L]
  (G : Grid Ω L) {s t : Set Ω}

open scoped symmDiff

@[simp] theorem cut_empty [CutOK L] : G.cut ∅ = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [G.rk_cut .empty, rk_bot, measureReal_empty]

theorem total : G.law.real univ = rk (⊤ : L) := by
  rw [← G.rk_cut .univ, G.cut_univ]

theorem cut_mono (hs : UpperEvent s) (ht : UpperEvent t) (h : s ⊆ t) :
    G.cut s ≤ G.cut t := by
  rw [← sup_eq_right, ← G.cut_union hs ht, union_eq_self_of_subset_left h]

theorem gap_cut (hs : UpperEvent s) (ht : UpperEvent t) :
    gap (G.cut s) (G.cut t) = G.law.real (s \ t) := by
  rw [gap, ← G.cut_inter hs ht, G.rk_cut hs, G.rk_cut (hs.inter ht)]
  rw [sub_eq_iff_eq_add]
  exact (measureReal_sdiff_add_inter ht.meas).symm

theorem rdist_cut (hs : UpperEvent s) (ht : UpperEvent t) :
    rdist (G.cut s) (G.cut t) = G.law.real (s ∆ t) := by
  rw [rdist, G.gap_cut hs ht, G.gap_cut ht hs,
    measureReal_symmDiff_eq hs.meas ht.meas]

theorem cut_congr (hs : UpperEvent s) (ht : UpperEvent t) (h : s =ᵐ[G.law] t) :
    G.cut s = G.cut t := by
  rw [← rdist_eq_zero, G.rdist_cut hs ht, measureReal_eq_zero_iff, measure_symmDiff_eq_zero_iff]
  exact h


open Classical in
/-- A constructor accepting a raw cut function with no promises off the measurable
upper sets. -/
def of (μ : Measure Ω) [IsFiniteMeasure μ] (f : Set Ω → L)
    (hun : ∀ {s t}, UpperEvent s → UpperEvent t → f (s ∪ t) = f s ⊔ f t)
    (hint : ∀ {s t}, UpperEvent s → UpperEvent t → f (s ∩ t) = f s ⊓ f t)
    (htop : f univ = ⊤)
    (hrk : ∀ {s}, UpperEvent s → rk (f s) = μ.real s) : Grid Ω L where
  law := μ
  finiteLaw := inferInstance
  cut s := if UpperEvent s then f s else ⊥
  cut_union hs ht := by rw [ite_eq_left hs, ite_eq_left ht, ite_eq_left (hs.union ht), hun hs ht]
  cut_inter hs ht := by rw [ite_eq_left hs, ite_eq_left ht, ite_eq_left (hs.inter ht), hint hs ht]
  cut_univ := by rw [ite_eq_left .univ, htop]
  rk_cut hs := by rw [ite_eq_left hs, hrk hs]
  cut_invalid hs := ite_eq_right hs

theorem cut_of (μ : Measure Ω) [IsFiniteMeasure μ] (f : Set Ω → L)
    (hun hint htop hrk) (hs : UpperEvent s) :
    (Grid.of μ f hun hint htop hrk).cut s = f s := by simp [Grid.of, hs]

@[ext]
theorem ext (G H : Grid Ω L) (hl : G.law = H.law)
    (hc : ∀ {s}, UpperEvent s → G.cut s = H.cut s) : G = H := by
  have h : G.cut = H.cut := by
    funext s
    by_cases hs : UpperEvent s
    · exact hc hs
    rw [G.cut_invalid hs, H.cut_invalid hs]
  cases G; cases H; cases hl; cases h; rfl


/-- Pushforward. -/
def map (f : Ω → Θ) (hf : Measurable f) (hm : Monotone f) : Grid Θ L :=
  Grid.of (G.law.map f) (fun s => G.cut (f ⁻¹' s))
    (fun hs ht => G.cut_union (hs.preimage hf hm) (ht.preimage hf hm))
    (fun hs ht => G.cut_inter (hs.preimage hf hm) (ht.preimage hf hm))
    G.cut_univ (fun hs => by
      rw [G.rk_cut (hs.preimage hf hm), map_measureReal_apply hf hs.meas])

@[simp] theorem law_map (f : Ω → Θ) (hf hm) :
    (G.map f hf hm).law = G.law.map f := rfl

theorem cut_map {u : Set Θ} (f : Ω → Θ) (hf hm) (hu : UpperEvent u) :
    (G.map f hf hm).cut u = G.cut (f ⁻¹' u) :=
  cut_of _ _ _ _ _ _ hu

/-- The marginal grids agree. -/
structure Joint (G : Grid Ω L) (H : Grid Θ L) (K : Grid (Ω × Θ) L) : Prop where
  fst : K.map Prod.fst measurable_fst monotone_fst = G
  snd : K.map Prod.snd measurable_snd monotone_snd = H

namespace Joint
variable {G : Grid Ω L} {H : Grid Θ L} {K : Grid (Ω × Θ) L}

theorem cut_fst (h : Joint G H K) (hs : UpperEvent s) :
    K.cut (Prod.fst ⁻¹' s) = G.cut s := by
  rw [← h.fst, cut_map _ _ _ _ hs]

theorem cut_snd (h : Joint G H K) {u} (hu : UpperEvent u) :
    K.cut (Prod.snd ⁻¹' u) = H.cut u := by
  rw [← h.snd, cut_map _ _ _ _ hu]


theorem cut_prod (h : Joint G H K) (hs : UpperEvent s) {u} (hu : UpperEvent u) :
    K.cut (s ×ˢ u) = G.cut s ⊓ H.cut u := by
  change K.cut ((Prod.fst ⁻¹' s) ∩ (Prod.snd ⁻¹' u)) = _
  rw [K.cut_inter hs.fst hu.snd, h.cut_fst hs, h.cut_snd hu]

end Joint

/-- Modularity after intersecting with one cut, expressed by preservation of joins.
See `compatible_iff` below. -/
def Compatible (a : L) : Prop :=
  ∀ ⦃s t⦄, UpperEvent s → UpperEvent t →
    G.cut (s ∪ t) ⊓ a = (G.cut s ⊓ a) ⊔ (G.cut t ⊓ a)

theorem compatible_iff (a : L) : G.Compatible a ↔
    ∀ ⦃s t⦄, UpperEvent s → UpperEvent t →
      rk (G.cut (s ∪ t) ⊓ a) + rk (G.cut (s ∩ t) ⊓ a) =
      rk (G.cut s ⊓ a) + rk (G.cut t ⊓ a) := by
  have e {s t} (hs : UpperEvent s) (ht : UpperEvent t) :
      G.cut (s ∩ t) ⊓ a = (G.cut s ⊓ a) ⊓ (G.cut t ⊓ a) := by
    rw [G.cut_inter hs ht, ← inf_idem a, inf_inf_inf_comm, inf_idem]
  constructor
  · intro h s t hs ht
    rw [h hs ht, e hs ht, rk_sup_add_rk_inf]
  · intro h s t hs ht
    have := h hs ht
    rw [e hs ht, ← rk_sup_add_rk_inf (G.cut s ⊓ a), add_left_inj] at this

    symm
    refine eq_of_le_of_rk_ge ?_ this.le
    rw [G.cut_union hs ht]
    exact sup_le (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_right le_rfl)

theorem compatible_of_chain [Std.Total (α := Ω) (· ≤ ·)] (a : L) :
    G.Compatible a := by
  intro s t hs ht
  have h : s ⊆ t ∨ t ⊆ s := by
    by_contra! he
    obtain ⟨x, hx, hxt⟩ := not_subset.mp he.1
    obtain ⟨y, hy, hys⟩ := not_subset.mp he.2
    rcases total_of (· ≤ ·) x y with l|l
    · exact hys (hs.upper l hx)
    · exact hxt (ht.upper l hy)
  rw [G.cut_union hs ht]
  rcases h with h|h
  · rw [sup_eq_right.mpr (G.cut_mono hs ht h)]
    exact (sup_eq_right.mpr (inf_le_inf (G.cut_mono hs ht h) le_rfl)).symm
  · rw [sup_eq_left.mpr (G.cut_mono ht hs h)]
    exact (sup_eq_left.mpr (inf_le_inf (G.cut_mono ht hs h) le_rfl)).symm

/-- A criterion to join grids. -/
structure Mutual (G : Grid Ω L) (H : Grid Θ L) : Prop where
  left {u} : UpperEvent u → G.Compatible (H.cut u)
  right {s : Set Ω} : UpperEvent s → H.Compatible (G.cut s)


theorem Joint.mutual {G : Grid Ω L} {H : Grid Θ L} {K : Grid (Ω × Θ) L}
    (h : Joint G H K) : Mutual G H where
  left hu s t hs ht := by
    rw [← h.cut_prod (hs.union ht) hu, ← h.cut_prod hs hu, ← h.cut_prod ht hu, union_prod]
    exact K.cut_union (hs.prod hu) (ht.prod hu)
  right hs u v hu hv := by
    rw [inf_comm, inf_comm (H.cut u), inf_comm (H.cut v), ← h.cut_prod hs (hu.union hv),
        ← h.cut_prod hs hu, ← h.cut_prod hs hv, prod_union]
    exact K.cut_union (hs.prod hu) (hs.prod hv)

end Grid

end OAI.NumberTheory.Langlands

