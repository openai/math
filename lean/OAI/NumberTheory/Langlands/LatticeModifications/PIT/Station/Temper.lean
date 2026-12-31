module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plate

/-!
# Real limit widths

Through-frame width in the real price space.
The width lies between the nominal width and this plus padding; exact
for movers (whose year widths approach).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Station

open Filter Supply Topology

variable {I : Type} (s : Station I)

/-- Nominal width in the palette. -/
def here : Qty →ₗ[ℚ] (s.F → ℝ) where
  toFun x := fun i => x i
  map_add' x y := funext fun i => Rat.cast_add ..
  map_smul' p x := funext fun i => by
    show (((p * x i : ℚ) : ℝ)) = p • (x i : ℝ)
    rw [Rat.cast_mul, Rat.smul_def]

/-- Real through-frame width. -/
def temper (y : I → Qty) : s.F → ℝ :=
  fun i => limUnder s.U.f (fun t => s.here (y t) i)

/-- Width attained in the frame. -/
structure Attained (y : I → Qty) (u : s.F → ℝ) : Prop where
  current : ∀ᶠ i in s.U.f, s.F.supports (y i)
  tendsto : Tendsto (fun t => s.here (y t)) s.U.f (𝓝 u)

/-- Variety of acceptable widths for nominal x. -/
def variety (x : Qty) (u : s.F → ℝ) : Prop :=
  s.here x ≤ u ∧ ∀ c, u c ≤ s.here x c + (s.pad : ℝ)

variable {s} {x : Qty} {y z : I → Qty} {u v : s.F → ℝ}

theorem Attained.temper_eq (h : s.Attained y u) : s.temper y = u :=
  funext fun i => ((tendsto_pi_nhds.mp h.tendsto) i).limUnder_eq

theorem Attained.add (h : s.Attained y u) (k : s.Attained z v) :
    s.Attained (y+z) (u+v) where
  current := by
    filter_upwards [h.current, k.current] with t ht kt
    exact fun c hc => by rw [Pi.add_apply, Pi.add_apply, ht _ hc, kt _ hc, add_zero]
  tendsto := by
    simp only [Pi.add_apply, map_add]
    exact h.tendsto.add k.tendsto

theorem Attained.congr (h : s.Attained y u) (e : y =ᶠ[s.U.f] z) :
    s.Attained z u where
  current := by
    filter_upwards [h.current, e] with t ht et
    exact et ▸ ht
  tendsto := h.tendsto.congr' (e.fun_comp _)

theorem attained_of_approaches (h : Approaches s.U s.F y x) :
    s.Attained y (s.here x) where
  current := h.current
  tendsto := tendsto_pi_nhds.mpr fun i =>
    (Rat.isEmbedding_coe_real.continuous.tendsto _).comp ((tendsto_pi_nhds.mp h.tendsto) i)

theorem attained_near (h : Near s y x) : s.Attained y (s.temper y) where
  current := h.current
  tendsto := by
    rw [tendsto_pi_nhds]
    intro i
    let f : I → ℝ := fun t => s.here (y t) i
    let B : ℝ := ((x i + s.pad + 1 : ℚ) : ℝ)
    have hmem : Set.Icc (s.here x i) B ∈ s.U.ultra.map f := by
      change ∀ᶠ t in s.U.f, _
      filter_upwards [h.le, h.upper i 1 zero_lt_one] with t ht ht'
      exact ⟨Rat.cast_le.mpr (ht i), Rat.cast_le.mpr ht'⟩
    obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hmem
    have ht : Tendsto f s.U.f (𝓝 a) := ha
    change Tendsto f s.U.f (𝓝 (limUnder _ f))
    rwa [ht.limUnder_eq]

theorem variety_near (h : Near s y x) : s.variety x (s.temper y) := by
  have ht := tendsto_pi_nhds.mp (attained_near h).tendsto
  constructor
  · intro i
    exact ge_of_tendsto (ht i) (by
      filter_upwards [h.le] with t hle
      exact Rat.cast_le.mpr (hle i))
  · intro i
    refine le_of_forall_pos_le_add fun ε hε => le_of_tendsto (ht i) ?_
    obtain ⟨q, hq, hqe⟩ := exists_rat_btwn hε
    filter_upwards [h.upper i q (Rat.cast_pos.mp hq)] with t hle
    apply le_trans _ (add_le_add le_rfl hqe.le)
    have hy := Rat.cast_le (K := ℝ) |>.mpr hle
    rw [Rat.cast_add, Rat.cast_add] at hy
    exact hy

theorem variety_eq (h : s.variety x u) (hz : s.pad = 0) : u = s.here x :=
  le_antisymm (fun c => by simpa only [hz, Rat.cast_zero, add_zero] using h.2 c) h.1

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Station
