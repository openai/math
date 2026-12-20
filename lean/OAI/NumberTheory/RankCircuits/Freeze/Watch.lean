module

public import OAI.NumberTheory.RankCircuits.Freeze.Console
public import OAI.NumberTheory.RankCircuits.Freeze.HWard
public import OAI.NumberTheory.RankCircuits.EC.Flame

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square


/-- Uniform bad-place budget. Covers polynomial costs in log Master. -/
@[trop_unfold] abbrev watchN := QN 210

variable (E : Env)

@[internal] def rank : ℝˢ := std (E.r : ℝ)

@[scoped trop_trigger rank]
theorem rank_size : 1 ≤ rank E ∧ rank E ≼ 1 := by
  constructor
  · standardize
    exact_mod_cast E.r_pos
  · unfold rank; trop

/-- Token price for an r-gate product on labels times integer jump. -/
@[internal] def ticket (l : Level) (c : ℕˢ) (j : ℤˢ) : ℝˢ :=
  rank E * ((j:ℝˢ)^2 * labelCost E l c) * (1+1/S)

@[scoped trop_trigger ticket]
theorem ticket_eq (l : Level) (c : ℕˢ) (j : ℤˢ) :
    ticket E l c j = rank E * ((j:ℝˢ)^2 * labelCost E l c) * (1+1/S) := rfl

@[scoped trop_trigger labelCost]
theorem labelCost_nonneg (l : Level) (c : ℕˢ) : 0 ≤ labelCost E l c := by
  unfold labelCost; trop

attribute [scoped trop_trigger labelCost] labelCost_ver labelCost_hor

example (l : Level) : labelCost E l (levelC E l ver) ≺ 1 := by trop

variable {E}

/-- Common-denominator ward at given width. -/
@[internal] def Watch (r : ℝˢ) (u : Wave E) : Prop :=
  0 ≤ r ∧ ∀ p, Ward E watchN (pencilWidth*r) (u p)

theorem Watch.nonneg {u : Wave E} {r} (h : Watch r u) : 0 ≤ r := h.1

theorem Watch.mono {u : Wave E} {r s} (h : Watch r u) (e : r ≤ s) :
    Watch s u :=
  ⟨h.1.trans e, fun p => (h.2 p).mono le_rfl (mul_le_mul_of_nonneg_left e (by trop))⟩

theorem Watch.lit {u : Wave E} {r} (h : Watch r u) : Lit u :=
  fun p => (h.2 p).ne

theorem Keys.chip_ward (j : Job E) (q p : Board j) :
    j.Ward 0 0 (chip j q p) := by
  refine ⟨?_, chip_ne _ _ _, fun _ σ => Spectral.abs_chi (tone j) (Place.fin ⟨_,σ⟩).abs p q⟩
  intro v
  simp [chip,Spectral.abs_chi]

theorem chip_ward (q p : Sensor E) : Ward E 0 0 (chip q p) := by
  standardize; exact Keys.chip_ward ..

theorem chip_watch (q : Sensor E) : Watch 0 (chip q) :=
  ⟨le_rfl, fun p => (chip_ward q p).mono (by standardize; exact Nat.zero_le _) (by simp)⟩

theorem Watch.chipped {u : Wave E} {r} (h : Watch r u) (q : Sensor E) :
    Watch r (chip q * u) := by
  refine ⟨h.1, fun p => ?_⟩
  have m := (chip_ward q p).mul (h.2 p)
  rw [NF.row_mul]; simpa using m

theorem Keys.mark_ward (j : Job E) (c : ℕ) (y : Dot E → Z)
    (hy : ∀ i, pr (y i) ∈ E.level j.d) (t : ℝ)
    (b : ∀ i, E.height (pr (resolution E j c (y i))) ≤ t) (p : Board j) :
    j.Ward (E.r * j.k^4) (E.r * t) (mark j c y p) := by
  have h (i : Dot E) :=
    ((j.gate_stamp c (stringed_main j y hy i) (pad j p i)).mono (b i)).ward
  simpa [Dot, mark] using Job.ward_prod Finset.univ (fun i _ => h i)

theorem mark_watch (c : ℕˢ) (y : Strings E) (hy : Stringed y)
    (r : ℝˢ) (hr : 0 ≤ r)
    (b : ∀ i, hvHeight E (resolve E c (y i)) / pencilWidth ≤ r) :
    Watch (rank E * r) (mark c y) := by
  refine ⟨by trop, fun p => ?_⟩
  have n : rank E * (depthN E : ℝˢ)^4 ≤ watchN := by trop
  have h (i) : hvHeight E (resolve E c (y i)) ≤ pencilWidth*r := by
    rw [mul_comm, ← div_le_iff₀ (by trop)]
    exact b i
  rw [mul_left_comm]
  standardize with hy h n
  exact (Keys.mark_ward _ _ _ hy _ h p).mono (by exact_mod_cast n) le_rfl

theorem Stringed.zsmul {y : Strings E} (h : Stringed y) (j : ℤˢ) :
    Stringed (j • y) := by
  intro i
  rw [show (j • y) i = j • y i by standardize; rfl]
  exact IsLabel.zsmul E j (h i)

theorem watch_mark_ticket (l : Level) {c : ℕˢ} (hc : c ∣ masterN E) (j : ℤˢ) :
    Watch (ticket E l c j) (mark c (j • labels E l)) := by
  rw [ticket_eq, mul_assoc]
  apply mark_watch _ _ ((labels_stringed l).zsmul _) _ (by trop)
  intro i
  rw [show (j • labels E l) i = j • labels E l i by standardize; rfl]
  exact (sub_le_iff_le_add.mp (abs_le.mp (labels_height_single E l hc i j)).2).trans_eq (by ring)

theorem watch_tilt_ticket (l : Level) {c : ℕˢ} (hc : c ∣ masterN E)
    (σ : (field E).Gal) (j : ℤˢ) :
    Watch (ticket E l c j) (tilt c (labels E l) σ j) :=
  (watch_mark_ticket l hc j).chipped _

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
