module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Scope
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Zoom

import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Schedule

/-! Choosing Rees grids with rational step apertures. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open Filter Pane
open scoped Topology

/-- The steps of the grid are themselves eligible apertures (positive
rational ≤ root). -/
structure FitsGrid (j : ℚ) (g : Grid) : Prop where
  j_eq : g.j = j
  step {i : ℕ} (h : i < g.n) : ∃ k : ℚ, g.k i = k ∧ k ∈ Set.Ioc 0 j

lemma FitsGrid.of_q {j : ℚ} {g : Grid} (hj : g.j = j) {q : ℚ} (hq : g.q = q) :
    FitsGrid j g where
  j_eq := hj
  step {i} hi := by
    let k : ℚ := q - i*(q/g.n)
    have nz : (g.n : ℝ) ≠ 0 := (Nat.cast_pos.mpr <| Nat.zero_le i |>.trans_lt hi).ne'
    have ek : g.k i = k := by
      unfold k
      push_cast
      rw [Grid.k,← hq,g.q_eq, mul_div_cancel_left₀ _ nz]
    refine ⟨k, ek, ?_, ?_⟩
    · exact Rat.cast_pos (K:=ℝ) |>.mp (ek ▸ g.k_pos hi)
    · exact Rat.cast_le (K:=ℝ) |>.mp (ek ▸ hj ▸ (g.k_le i).trans g.q_lt.le)

structure Clock.Timed (c : Clock) (j : ℚ) (g : ℕ → Grid) : Prop where
  zoom : Zoom j g
  fits (n) : FitsGrid j (g n)
  pins : ∀ᶠ n in atTop, (g n).q = c.q j n ∧ (g n).T = c.t n

variable {c : Clock} {j : ℚ}

/-- On all years (including early), every step in the chosen grid
has rational aperture in `(0,j]`. -/
theorem Clock.Valid.timed (h : c.Valid) (hj : 0 < j) : ∃ g, c.Timed j g := by
  obtain ⟨g,z,pins⟩ := Pane.exists_zoom (Rat.cast_pos.mpr hj) h.late (h.close hj) (h.room hj) 0
  simp only [Grid.aperture, zero_div, add_zero] at pins
  obtain ⟨a,ha⟩ := eventually_atTop.mp (z.root.and pins)
  have hm : Tendsto (fun n => max n a) atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_left n a) tendsto_id
  refine ⟨fun n => g (max n a), ?_, ?_, ?_⟩
  · exact {
      root := hm.eventually z.root
      ap x := hm.eventually (z.ap x)
      depth := z.depth.comp hm
      aim := z.aim.comp hm
      mesh := z.mesh.comp hm
    }
  · intro n
    obtain ⟨ej,-,eq⟩ := ha _ (le_max_right n a)
    exact FitsGrid.of_q ej eq
  filter_upwards [eventually_ge_atTop a] with n hn
  rw [max_eq_left hn]
  exact (ha n hn).2.symm

/-- Aperture late agrees with calendar at every offset. -/
lemma Clock.Timed.ask {g : ℕ → Grid} (h : c.Timed j g) :
    ∀ᶠ n in atTop, (g n).aperture = c.ask j n :=
  h.pins.mono fun _ e => funext fun x => by rw [Grid.aperture,e.1,e.2]; rfl

lemma Clock.Valid.pos_t (h : c.Valid) : ∀ᶠ n in atTop, 0 < c.t n :=
  h.late.eventually (eventually_gt_atTop _)

lemma Clock.Valid.approach (h : c.Valid) (hj : 0 < j) (x : ℝ) :
    Tendsto (fun n => c.ask j n x) atTop (𝓝 (j : ℝ)) := by
  simpa only [Clock.ask, add_zero] using (h.close hj).add ((tendsto_const_nhds (x:=x)).div_atTop h.late)

lemma Clock.Valid.inside (h : c.Valid) (hj : 0 < j) (x : ℝ) :
    ∀ᶠ n in atTop, c.ask j n x ∈ Set.Ioo 0 (j : ℝ) := by
  filter_upwards [h.pos_t, (h.approach hj x).eventually (lt_mem_nhds (Rat.cast_pos.mpr hj)),
    (h.room hj).eventually (eventually_gt_atTop x)] with n hn hp hr
  exact ⟨hp, lt_sub_iff_add_lt'.mp ((div_lt_iff₀ hn).mpr hr)⟩

lemma Clock.diff (c : Clock) (j) {n} (ht : 0 < c.t n) (x y : ℝ) :
    (c.ask j n x - c.ask j n y) * c.t n = x-y := by
  rw [Clock.ask,Clock.ask,add_sub_add_left_eq_sub,← sub_div,div_mul_cancel₀ _ ht.ne']

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
