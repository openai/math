module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Proof.SpeedBound
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Recursion

/-!
# Weaving by comparators

*Arithmetic estimates* §G8, *p-adic Schanuel*. Shared construction for new grids and for refreshing
low-row representatives on any grid.
For the finite-round shear estimate we use G2 (`Vec.Speed`).
Compare also `SweepEstimates.SectorChoice` for the localization.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Grid

namespace PuiseuxBounds

open Filter LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

abbrev Pt := ℤ × ℤ
def d : Pt := (1,-1)

/-! ### Recursion -/

def depth (z : ℤ) (i : Pt) := (total i - z).natAbs

variable {z : ℤ} {i : Pt}

lemma depth_zero (h : total i = z) : depth z i = 0 := by simp [depth, h]

/-- Direction of recursion (`true` for high). -/
def Beyond (z : ℤ) (hi : Bool) (i : Pt) := bif hi then z < total i else total i < z

def left (hi : Bool) (i : Pt) := bif hi then i - (1,0) else i + (0,1)
def right (hi : Bool) (i : Pt) := bif hi then i - (0,1) else i + (1,0)

variable {hi : Bool}

lemma Beyond.lt (h : Beyond z hi i) :
    depth z (left hi i) < depth z i ∧ depth z (right hi i) < depth z i := by
  cases hi <;> simp [depth, left, right, Beyond, total] at h ⊢ <;> omega

lemma induction (z : ℤ) (P : Pt → Prop)
    (base : ∀ i, total i = z → P i)
    (step : ∀ i hi, Beyond z hi i → P (left hi i) → P (right hi i) → P i)
    (i : Pt) : P i := by
  induction i using (measure (depth z)).wf.induction with
  | h i ih =>
    have : ∀ hi, Beyond z hi i → P i :=
      fun hi h => step i hi h (ih _ h.lt.1) (ih _ h.lt.2)
    rcases lt_trichotomy (total i) z with lo|e|up
    · exact this false lo
    · exact base i e
    · exact this true up

lemma total_d (i) : total (i+d) = total i := along_total i 1

lemma Beyond.d' (h : Beyond z hi i) : Beyond z hi (i+d) := by
  rwa [Beyond,total_d]

lemma left_add (hi i) : left hi i + d = right hi i := by
  cases hi <;> ext <;> simp [left,right,d, sub_eq_add_neg]

lemma left_d (hi i) : left hi (i+d) = left hi i + d := by
  cases hi <;> simp [left] <;> abel

lemma right_d (hi i) : right hi (i+d) = right hi i + d := by
  rw [← left_add, left_d, left_add]

structure Sheet where
  z : ℤ
  s : Pt → Prop
  fork {i : Pt} {hi : Bool} : Beyond z hi i → s i → s (left hi i) ∧ s (right hi i)

def whole : Sheet := ⟨1, fun _ => True, fun _ _ => ⟨trivial,trivial⟩⟩

def square (N : ℕ) : Sheet := ⟨0, In N, by
  intro i hi h
  cases hi <;> simp [Beyond,left,right,In,total] at h ⊢ <;> omega⟩

section
variable [Digit] {α : Type} {B : Batch α} {t : Therm}

/-- Exact recursion exists on the entire plane. -/
private def make (m : Bool) (z : ℤ) (x : ℤ → ComplexBandFamily B t Unit) (i : Pt) : ComplexBandFamily B t Unit :=
  if _ : total i < z then
    fun k => Vec.down m (make m z x (left false i) k) (make m z x (right false i) k)
  else if _ : z < total i then
    fun k => Vec.up m (make m z x (left true i) k) (make m z x (right true i) k)
  else x i.1
termination_by depth z i
decreasing_by
  · apply (Beyond.lt _).1; assumption
  · apply (Beyond.lt _).2; assumption
  · apply (Beyond.lt _).1; assumption
  · apply (Beyond.lt _).2; assumption

lemma exists_recurs (m z) (x : ℤ → ComplexBandFamily B t Unit) : ∃ W, Recurs m z x W :=
  ⟨⟨make m z x⟩,
   fun i h => by dsimp; rw [make]; simp [h],
   fun i h => by dsimp; rw [make,dite_eq_left h]; rfl,
   fun i h => by dsimp; rw [make,dite_eq_right h.not_gt,dite_eq_left h]; rfl⟩

def turn {A : Arena} (m hi : Bool) (a b : Site A t) :=
  bif hi then Vec.up m a b else Vec.down m a b

variable {m : Bool} {x : ℤ → ComplexBandFamily B t Unit} {W : Square B t}

lemma Beyond.raw (h : Beyond z hi i) (w : Recurs m z x W) :
    W.raw i = fun k => turn m hi (W.raw (left hi i) k) (W.raw (right hi i) k) := by
  cases hi
  · exact w.down _ h
  · exact w.up _ h
end

/-! ### Localization and speed -/

variable [Digit]

def Warped {A : Arena} {t : Therm} (k : ℝ) (b : Bond) (c : ℝ) (s : Set (Site A t)) :=
  Vec.Together s (Real.exp (c*k)) ∧ ∀ a ∈ s, a.Close b k

section
variable [FullBandLaws]

def BondDomination (w : ℝ) (a : Bond) (n : ℕ) (b : Bond) :=
  ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
  ∀ {k : ℝ} {s : Set (Site A t)}, (∀ x ∈ s, x.Close a k) →
    ∀ x ∈ Vec.rounds s n, x.Close b k

def tension (w : ℝ) (a : Bond) (n : ℕ) : Bond :=
  Classical.epsilon (BondDomination w a n)

lemma tension_ok (w : ℝ) (a : Bond) (n : ℕ) :
    BondDomination w a n (tension w a n) := by
  apply Classical.epsilon_spec
  induction n with
  | zero =>
    refine ⟨a, ?_⟩
    intro _ _ _ _ _ _ _ h
    rwa [Vec.rounds]
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨u, hu⟩ := StateSpace.out_rate (ι := Unit × Bool) w b
    obtain ⟨v, hv⟩ := StateSpace.dial_close (ι := Unit × Bool) w u |Real.log √2|
    refine ⟨b + (u+v), ?_⟩
    intro A _ _ t bound k s h x hx
    have prev := hb bound h
    rw [Vec.rounds] at hx
    rcases hx with old | ⟨m,y,hy,z,hz,e⟩
    · exact (prev x old).mono (b.add_left _)
    apply StateSpace.Close.mono _ (b.add_right _)
    obtain ⟨lo,hi,-⟩ := hu bound (prev _ hy) (prev _ hz)
    cases m
    · apply StateSpace.Close.mono _ (u.add_left _)
      rcases e with rfl|rfl
      · exact lo
      · exact hi
    · apply StateSpace.Close.mono _ (u.add_right _)
      have enough := le_mul_of_one_le_right (abs_nonneg (Real.log √2)) (le_max_left 1 k)
      rcases e with rfl|rfl
      · exact hv bound lo (by rwa [abs_neg])
      · exact hv bound hi enough

open ThermalInput

lemma Warped.rounds [Vec.Speed] [Vec.MoreSpeed] {A : Arena} [A.FlagInterpolation] [A.Fold]
    {t : Therm} {w k c : ℝ} {b : Bond} {s : Set (Site A t)} (hk : 1 ≤ k)
    (bound : t.width ≤ w) (h : Warped k b c s) (n : ℕ) :
    Warped k (tension w b n) (boost (16^n) c) (Vec.rounds s n) := by
  obtain ⟨-,mx,sh⟩ := Vec.Speed.atA.finite h.1 n
  exact ⟨⟨(Real.exp_pos _).le,mx,
    fun x hx y hy => Vec.MoreSpeed.atA.shear_mono (sh x hx y hy) (earn hk _ _)⟩,
    tension_ok _ _ _ bound h.2⟩

end

lemma round_zero {A : Arena} {t : Therm} (s : Set (Site A t)) (n : ℕ) :
    s ⊆ Vec.rounds s n := by
  induction n with
  | zero => rw [Vec.rounds]
  | succ n ih =>
    rw [Vec.rounds]
    exact ih.trans Set.subset_union_left

lemma Warped.pool {A : Arena} {t : Therm} {k c : ℝ} {b : Bond}
    {s : Set (Site A t)} (h : Warped k b c s) {I : Type}
    {f : I → Site A t} (hf : ∀ i, f i ∈ s) :
    ReadyGroup k c f := by
  constructor
  · intro i
    exact ⟨(h.2 _ (hf i)).localized, h.1.2.1 _ (hf i)⟩
  · intro i j
    exact h.1.2.2 _ (hf i) _ (hf j)

variable {α : Type} {B : Batch α} {t : Therm}

lemma follows {S : Sheet} {m} {x : ℤ → ComplexBandFamily B t Unit} {W}
    (w : Recurs m S.z x W) {k} {s}
    (line : ∀ i, total i = S.z → S.s i → x i.1 k ∈ s) (j) :
    S.s j → ∀ n ≥ depth S.z j, W.raw j k ∈ Vec.rounds s n := by
  apply induction S.z _ _ _ j
  · intro i e hi n _
    rw [w.line _ e]
    exact round_zero _ _ (line _ e hi)
  · intro i hi h l r good n ge
    obtain ⟨L,R⟩ := h.lt
    obtain _|n := n
    · omega
    obtain ⟨a,b⟩ := S.fork h good
    rw [h.raw w, Vec.rounds]
    right
    exact ⟨m,_,l a n (by omega),_,r b n (by omega),
      by cases hi; exact .inl rfl; exact .inr rfl⟩

def Sheet.Turn (S : Sheet) (n : ℕ) :=
  {i // S.s i ∧ depth S.z i ≤ n}

/-- Bounds at a thermal index on the initial diagonal. -/
def Axis (S : Sheet) (K : LogScale B.U) (b : Bond) (c : ℝ)
    (x : ℤ → ComplexBandFamily B t Unit) (k : α) :=
  ∃ s, Warped (K.height k) b c s ∧ ∀ i, total i = S.z → S.s i → x i.1 k ∈ s

open ThermalInput

structure Tempered (S : Sheet) (w : ℝ) (K : LogScale B.U) (b : Bond) (c : ℝ)
    (W : Square B t) (k : α) : Prop where
  ready (n : ℕ) :
    ReadyGroup (K.height k) (boost (16^n) c) (fun i : S.Turn n => W.raw i.val k)
  close (n : ℕ) (i : S.Turn n) : (W.raw i.val k).Close (tension w b n) (K.height k)

variable {S : Sheet} {w c : ℝ} {K : LogScale B.U} {b : Bond}
variable {m : Bool} {x : ℤ → ComplexBandFamily B t Unit} {W : Square B t}

lemma Axis.tempered [FullBandLaws] [B.VanishingBatch] [Vec.Speed] [Vec.MoreSpeed]
    (recurs : Recurs m S.z x W) (bound : t.width ≤ w)
    {k} (hk : 1 ≤ K.height k) (h : Axis S K b c x k) :
    Tempered S w K b c W k := by
  obtain ⟨s, warp, line⟩ := h
  exact ⟨fun n => (warp.rounds hk bound n).pool fun i =>
    follows recurs line _ i.property.1 _ i.property.2,
    fun n i => (warp.rounds hk bound n).2 _
      (follows recurs line _ i.property.1 _ i.property.2)⟩

variable {P : PairGauge} {r : GridRateBounds}

/-- The resulting speed. -/
def speedCap (r : GridRateBounds) (c : ℝ) (n : ℕ) : ℕ → ℝ :=
  maxSpeed r (boost (16^n) c)

lemma Tempered.rate [B.VanishingBatch] [Vec.MoreSpeed] (a : Across P B t r)
    {k} (hk : 1 ≤ K.height k) (h : Tempered S w K b c W k)
    {I : Type} [Fintype I] [DecidableEq I] (f : I → Pt) (n : ℕ)
    (hf : ∀ i, S.s (f i) ∧ depth S.z (f i) ≤ n) :
    OrbitBound (StateSpace.cfamily fun i => W.raw (f i) k)
      (Real.exp (speedCap r c n (Nat.card I) * K.height k)) :=
  (a k).select hk (h.ready n) (fun i => ⟨_,hf i⟩)

/-- Aggregate. -/
structure GridComparators (S : Sheet) (P : PairGauge) (r : GridRateBounds) (K : LogScale B.U)
    (W : Square B t) : Prop where
  across : Across P B t r
  ready (n : ℕ) :
    ∃ c, ReadyAlong K c (fun i : S.Turn n => W.raw i.val)

lemma kilned (a : Across P B t r) (h : ∀ᶠ k in B.U, Tempered S w K b c W k) :
    GridComparators S P r K W :=
  ⟨a, fun n => ⟨_, h.mono (fun _ t => t.ready n)⟩⟩

lemma GridComparators.readyAt (h : GridComparators S P r K W) (hi : S.s i) :
    ∀ᶠ k in B.U, Ready (W.raw i k) :=
  (h.ready (depth S.z i)).choose_spec.mono (fun _ q => q.1 ⟨i,hi,le_rfl⟩)

lemma GridComparators.good (h : GridComparators S P r K W) (hi : S.s i) : (W.raw i).Good :=
  ⟨(h.readyAt hi).mono (fun _ q => q.localized),
    (h.readyAt hi).mono (fun _ q => q.maxwell)⟩

lemma GridComparators.trine [B.VanishingBatch] [Vec.MoreSpeed] (h : GridComparators S P r K W)
    {j k} (hi : S.s i) (hj : S.s j) (hk : S.s k) :
    JointLocality K (W.raw i) (W.raw j) (W.raw k) := by
  obtain ⟨_,g⟩ := h.ready (depth S.z i + depth S.z j + depth S.z k)
  exact h.across.trine g ⟨_,hi,by omega⟩ ⟨_,hj,by omega⟩ ⟨_,hk,by omega⟩

lemma GridComparators.lip [B.VanishingBatch] [Vec.MoreSpeed] (h : GridComparators S P r K W)
    {j} (hi : S.s i) (hj : S.s j) :
    ∀ᶠ k in B.U, PairLip (W.raw i k) (W.raw j k) := by
  obtain ⟨_,g⟩ := h.ready (depth S.z i + depth S.z j)
  exact h.across.pairLip g ⟨_,hi,by omega⟩ ⟨_,hj,by omega⟩

/-- Parallel inequality assumption (normalized case from HodgeGridConstruction). -/
def Parallel (m : Bool) (P : PairGauge) (B : Batch α) (t : Therm) :=
  ∀ k, ∀ {x y z v : Site (B.arena k) t},
    Ready x → Ready y → Ready z → Ready v →
    PairLip x z → PairLip y v → ∀ hi,
      P.H (turn m hi x y) (turn m hi z v) ≤ P.H x z + P.H y v

lemma parallel (a : Across P B t r) : Parallel true P B t := by
  intro k x y z v hx hy hz hv l r hi
  have := (a k).parallel hx hy hz hv l r hi
  cases hi <;> exact this

def CheapSteps (S : Sheet) (P : PairGauge) (K : LogScale B.U) (W : Square B t) :=
  ∀ i, S.s i → S.s (i+d) → P.LowCost K (W.raw i) (W.raw (i+d))

variable [B.VanishingBatch] [Vec.MoreSpeed]

lemma GridComparators.nonneg (h : GridComparators S P r K W) {j} (hi : S.s i) (hj : S.s j) :
    ∀ᶠ k in B.U, 0 ≤ P.H (W.raw i k) (W.raw j k) := by
  filter_upwards [h.readyAt hi, h.readyAt hj, h.lip hi hj] with k x y lip
  exact (h.across k).nonneg x y lip

lemma GridComparators.cost (h : GridComparators S P r K W)
    (recurs : Recurs m S.z x W) (cmp : Parallel m P B t)
    (line : ∀ i, total i = S.z → S.s i → S.s (i+d) →
      P.LowCost K (x i.1) (x (i+d).1)) :
    CheapSteps S P K W := by
  have rn := (K.grows.eventually (eventually_ge_atTop 1)).mono (fun k one =>
    div_nonneg (zero_le_one.trans one) (Real.log_nonneg one))
  apply induction S.z
  · intro i e
    rw [recurs.line i e, recurs.line (i+d) ((total_d i).trans e)]
    exact line i e
  · intro i hi g l r good good'
    obtain ⟨a,b⟩ := S.fork g good
    obtain ⟨a',b'⟩ := S.fork g.d' good'
    rw [← left_d] at l
    rw [← right_d] at r
    specialize l a a'
    specialize r b b'
    unfold PairGauge.LowCost at l r ⊢
    have price := l.add r
    rw [add_zero] at price
    refine squeeze_zero' ?_ ?_ price
    · filter_upwards [rn,h.nonneg good good'] with k hk nn using mul_nonneg hk nn
    · filter_upwards [rn,h.readyAt a,h.readyAt b,h.readyAt a',h.readyAt b',
        h.lip a a',h.lip b b'] with k hk aa bb aa' bb' al bl
      rw [← mul_add, g.raw recurs, g.d'.raw recurs]
      exact mul_le_mul_of_nonneg_left (cmp k aa bb aa' bb' al bl hi) hk

end PuiseuxBounds
end OAI.NumberTheory.Transcendence.PeriodBounds.Grid
