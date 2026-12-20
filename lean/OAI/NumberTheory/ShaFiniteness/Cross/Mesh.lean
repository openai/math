module

public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsApprox
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsPush

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Cross

open OAI.NumberTheory.HeckeWeil.AR

structure Mesh (d : ℝ) where
  pos : 0 < d
  grid : Levels
  hi : grid.hi = 0
  jump (i) : grid.jump i = d

namespace Mesh

variable {d : ℝ} (m : Mesh d)

def T : ℝ := -m.grid.lo

def time (i : Fin (m.grid.n+1)) : ℝ := -m.grid i

theorem score (i) : m.grid i = -m.time i := by rw [time, neg_neg]

theorem lo : m.grid.lo = -m.T := by rw [T, neg_neg]

@[simp] theorem time_zero : m.time 0 = m.T := rfl

@[simp] theorem time_last : m.time (.last _) = 0 := by simp [time, m.hi]

theorem step (i : Fin m.grid.n) : m.time i.castSucc = m.time i.succ + d := by
  have h := m.jump i
  rw [Levels.jump, m.score, m.score] at h
  linarith only [h]

theorem anti : Antitone m.time :=
  fun _ _ h => neg_le_neg (m.grid.strictMono.monotone h)

theorem time_nonneg (i) : 0 ≤ m.time i :=
  (m.time_last).ge.trans (m.anti (Fin.le_last _))

theorem exists_long (hd : 0 < d) (w : ℝ) : ∃ m : Mesh d, w ≤ m.T := by
  obtain ⟨n, hn⟩ := exists_nat_gt (w / d)
  refine ⟨⟨hd, Levels.uniform n (-(n*d)) d hd, by simp, fun _ => Levels.uniform_jump ..⟩, ?_⟩
  simpa [T] using ((div_lt_iff₀ hd).mp hn).le

variable {X Y : Type*} [Flags X] [Flags Y]

/-- A flag and its cuts in the given grid. At gap `i`, the cut is taken at
time `i.succ` (the earlier time, higher score); in applications, we are
interested in the data revealed in this gap. -/
structure Data (x : X) (f : Fin m.grid.n → Obj X) : Prop where
  supports : m.grid.Supports x
  cut_eq (i : Fin m.grid.n) : cut x (m.grid i.succ) = f i

theorem data_flag {f : Fin m.grid.n → Obj X} (hf : Antitone f) :
    m.Data (m.grid.flag f) f :=
  ⟨m.grid.supports_flag _, m.grid.cut_flag hf⟩

namespace Data

variable {m} {x y : X} {f g : Fin m.grid.n → Obj X}

theorem via {c : ℝ} {p : Obj X → Obj Y} (hx : m.Data x f) (hp : Push c p) :
    m.Data (push p x : Y) (fun i => p (f i)) where
  supports := hx.supports.push hp
  cut_eq i := by rw [hp.cut_push, hx.cut_eq]

theorem d1_eq (hx : m.Data x f) (hy : m.Data y g) :
    d1 x y = d * ∑ i, dist (f i) (g i) := by
  simp only [hx.supports.d1_eq hy.supports, jump, hx.cut_eq, hy.cut_eq, Finset.mul_sum]

theorem spread_eq (hx : m.Data x f) {h : Obj X → ℝ} (hb : h ⊥ = 0) (ht : h ⊤ = 0) :
    spread h x = d * ∑ i, h (f i) := by
  simp only [hx.supports.spread_eq hb, ht, mul_zero, zero_add, jump, hx.cut_eq, Finset.mul_sum]

theorem pair_eq (hx : m.Data x f) (Z : Obj X) :
    pair x (ind Z) = -m.T * len Z + d * ∑ i, len (f i ⊓ Z) := by
  simp only [hx.supports.pair_ind_eq, lo, jump, hx.cut_eq, Finset.mul_sum]

theorem len_eq (hx : m.Data x f) :
    len x = -m.T * rate X + d * ∑ i, len (f i) := by
  simp only [hx.supports.len_eq, lo, jump, hx.cut_eq, Finset.mul_sum]

/-- Distance estimate by sandwiching. -/
theorem dist_le (hx : m.Data x f) (hy : InCap (-m.T) 0 y) {μ : ℝ} (hμ : 0 ≤ μ)
    (hl : ∀ i, cut y (μ - m.time i.succ) ≤ f i)
    (hr : ∀ i, f i ≤ cut y (-m.time i.castSucc)) :
    dist x y ≤ √(rate X) * (μ + d) := by
  have h : 0 ≤ μ + d := add_nonneg hμ m.pos.le
  rw [← dist_inf_sup]
  refine (dist_mono_left (inf_le_left.trans le_sup_left)
    (z := shift (x ⊓ y) (μ+d)) ?_).trans_eq ?_
  · rw [shift_inf, sup_le_iff, le_inf_iff, le_inf_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact le_shift _ h
    · refine le_iff_cut.mpr fun s => ?_
      rw [cut_shift]
      cases s using m.grid.cases with
      | lo l =>
        rw [anchor_le_iff.mp (le_trans (anchor_mono _) hy.1)]
        · exact le_top
        · rw [m.lo] at l
          linarith
      | hi l => rw [hx.supports.hi l]; exact bot_le
      | gap i l r =>
        rw [hx.supports.gap i l r, hx.cut_eq]
        refine (hr i).trans (antitone_cut y ?_)
        rw [m.score] at r
        linarith [m.step i]
    · refine le_iff_cut.mpr fun s => ?_
      rw [cut_shift]
      generalize e : s - (μ + d) = t
      cases t using m.grid.cases with
      | lo l => rw [hx.supports.lo l]; exact le_top
      | hi l =>
        rw [m.hi] at l
        rw [le_anchor_iff.mp hy.2 _ (by linarith)]
        exact bot_le
      | gap i l r =>
        rw [hx.supports.gap i l r, hx.cut_eq]
        refine le_trans (antitone_cut y ?_) (hl i)
        rw [m.score] at l
        linarith [m.step i]
    · exact le_shift _ h
  · rw [dist_comm, dist_to_shift, abs_of_nonneg h]

end Data

/-! ## The sliding mask

Each step, the mask grows from the originally given mask towards the whole slot:
we absorb price cuts once they're ripe to reach full slot rank by evaluation.
-/

def mask (μ : ℝ) (y : X) (M : Obj X) (i : Fin (m.grid.n+1)) : Obj X :=
  M ⊔ cut y (μ - m.time i)

theorem mask_anti (μ : ℝ) (y : X) (M : Obj X) : Antitone (m.mask μ y M) :=
  fun _ _ h => sup_le_sup le_rfl (antitone_cut _ (sub_le_sub le_rfl (m.anti h)))

variable {μ : ℝ} {y : X}

theorem mask_zero (hy : InCap (μ - m.T) 0 y) (M : Obj X) :
    m.mask μ y M 0 = ⊤ := by
  rw [mask, time_zero, anchor_le_iff.mp hy.1, sup_top_eq]

theorem mask_last (hμ : 0 < μ) (hy : InCap (μ - m.T) 0 y) (M : Obj X) :
    m.mask μ y M (.last _) = M := by
  rw [mask, time_last, sub_zero, le_anchor_iff.mp hy.2 _ hμ, sup_bot_eq]

/-- First time moment with offset `μ` of the mask increments, paying rounding
by one mesh step. -/
theorem mask_moment (hμ : 0 < μ) (hy : InCap (μ - m.T) 0 y) (M : Obj X) :
    ∑ i : Fin m.grid.n, (m.time i.castSucc - μ) *
      (len (m.mask μ y M i.castSucc) - len (m.mask μ y M i.succ)) ≤
      pair y (ind M) - len y + d * rate X := by
  let f : Fin m.grid.n → Obj X := fun i => cut y (μ - m.time i.succ)
  let r := m.grid.round (shift y (-μ))
  have dat : m.Data r f := by
    refine ⟨m.grid.supports_round _, fun i => ?_⟩
    dsimp only [r, f]
    rw [m.grid.cut_round, cut_shift, m.score]
    congr 1; ring
  let g (i : Fin (m.grid.n+1)) :=
    (m.time i - μ) * (len (m.mask μ y M i) - len M)
  have step (i : Fin m.grid.n) :
      (m.time i.castSucc - μ) *
        (len (m.mask μ y M i.castSucc) - len (m.mask μ y M i.succ)) =
      (g i.castSucc - g i.succ) - d * (len (f i) - len (f i ⊓ M)) := by
    rw [show len (f i) - len (f i ⊓ M) = len (m.mask μ y M i.succ) - len M by
      rw [← gap, gap_eq_sup, sup_comm]; rfl]
    dsimp only [g]
    rw [m.step i]
    ring
  simp_rw [step]
  rw [Finset.sum_sub_distrib, sum_steps, ← Finset.mul_sum, Finset.sum_sub_distrib]
  dsimp only [g]
  rw [m.mask_zero hy, m.mask_last hμ hy, time_zero, len_top, total_obj]
  have h₁ : r ≤ shift y (-μ) := by
    apply m.grid.round_le
    rw [anchor_le_iff, cut_shift, m.lo, show -m.T - -μ = μ - m.T by ring]
    exact anchor_le_iff.mp hy.1
  have h₂ : shift y (-μ) ≤ shift r d := by
    have up : shift y (-μ) ≤ anchor m.grid.hi := by
      rw [m.hi, shift_le_iff, shift_anchor, zero_add, neg_neg]
      exact hy.2.trans (anchor_mono hμ.le)
    exact (m.grid.le_shift_round up).trans
      (shift_le_shift le_rfl (m.grid.mesh_le m.pos.le fun i => (m.jump i).le))
  have hp := pair_mono_left h₁ (ind_nonneg M)
  have hl := len_mono h₂
  rw [pair_shift_left, len_ind, dat.pair_eq] at hp
  rw [len_shift, len_shift, dat.len_eq] at hl
  linarith only [hp, hl]

end Mesh
end OAI.NumberTheory.ShaFiniteness.Cross
