module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.RankObstructionSetup
public import OAI.NumberTheory.Transcendence.PadicSchanuel.FinalBounds.LatticeConstraints
public import OAI.NumberTheory.Transcendence.PadicSchanuel.MergeBounds.Statement
public import OAI.NumberTheory.Transcendence.PadicSchanuel.RootsOfUnityOrder
import OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Matching

/-!
# The measurement inequality from a movement rule

An ideal filtration bounds the cumulative loss of rank tests. The movement rule then gives the required inequality.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FilteredTestSystem

open ModelComparison MergeBounds MatrixModels OAI.NumberTheory.Transcendence.Schanuel Filter

variable [StateSpace.Facts] {p : ℕ} [Fact p.Prime] {j : CalibrationProblem p}
variable {s : MeasurementStage j} {L : ℕ}

namespace DeletionFiltration

lemma width (s : MeasurementStage j) : CompatibleRadixScale s.batch.toScale s.band :=
  ⟨s.weight_tendsto, _, s.width_tendsto⟩

variable [Fact L.Prime] {I : Type} [Fintype I]

/-! ### Deletion principle -/

section
variable [HasSubmoduleCharts]

lemma bill_mono (x : Scene s I) {P Q : Seat s L I} (h : P ≤ Q) :
    P.score x ≤ Q.score x :=
  (width s).valAt_mono _ (.of_forall fun _ => h _)

lemma bill_super (x : Scene s I) (P Q : Seat s L I) :
    P.score x + Q.score x ≤
      Seat.score (P ⊓ Q) x + Seat.score (P ⊔ Q) x :=
  (width s).valAt_super ..

/-- Joint loss from deletion tests is at most the sum of the losses. -/
lemma bill_deletions (x : Scene s I) {β : Type*}
    (P : Seat s L I) (Q : β → Seat s L I) (h : ∀ b, Q b ≤ P)
    (t : Finset β) :
    P.score x - Seat.score (P ⊓ t.inf Q) x ≤ ∑ b ∈ t, (P.score x - (Q b).score x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert b t hb ih =>
    rw [Finset.inf_insert, inf_left_comm, Finset.sum_insert hb]
    have hsum := bill_super x (Q b) (P ⊓ t.inf Q)
    have hle : Q b ⊔ (P ⊓ t.inf Q) ≤ P := sup_le (h _) inf_le_left
    linarith only [hsum, bill_mono x hle, ih]

end

/-! ### Denominator deletion -/

lemma vol_perm
    (P Q : ∀ i, Port L (s.band i) I)
    (f : ∀ i, MatrixModels.Wire L (s.band i) I → MatrixModels.Wire L (s.band i) I)
    (he : ∃ e : ∀ i, Equiv.Perm (MatrixModels.Wire L (s.band i) I),
      s.batch.toScale.Near f (fun i x => e i x))
    (h : ∀ i x, x ∈ P i → f i x ∈ Q i) :
    volumeHt s.batch.toScale P ≤ volumeHt s.batch.toScale Q := by
  obtain ⟨e, he⟩ := he
  let E (i) := Set.range (fun x => f i x - e i x)
  have bound i : Nat.card (P i) ≤ Nat.card (Q i) * (E i).ncard := by
    let g (x : P i) : Q i × E i :=
      (⟨f i x, h i x x.property⟩, ⟨_, x.val, rfl⟩)
    have hinj : Function.Injective g := by
      intro x y he
      have he₁ : f i x = f i y := congrArg (·.1.val) he
      have he₂ : f i x - e i x = f i y - e i y := congrArg (·.2.val) he
      apply Subtype.ext
      apply (e i).injective
      simpa only [he₁, sub_right_inj] using he₂
    simpa [Nat.card_prod] using Nat.card_le_card_of_injective _ hinj
  unfold volumeHt
  rw [← add_zero (s.batch.toScale.eval (fun i => 2 * Real.log (Nat.card (Q i))))]
  have hE : s.batch.toScale.eval (fun i => 2 * Real.log (E i).ncard) = 0 := by
    unfold E
    rw [OAI.Analysis.Scale.eval_const_mul, he.thin_sub.eval, mul_zero]
  rw [← hE, ← OAI.Analysis.Scale.eval_add]
  apply s.batch.toScale.eval_mono
  refine .of_forall fun i => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hy : (0 : ℝ) < Nat.card (P i) := Nat.cast_pos.mpr Nat.card_pos
  have hc : (Nat.card (P i) : ℝ) ≤ Nat.card (Q i) * (E i).ncard := by exact_mod_cast bound i
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp (hy.trans_le hc).ne'
  rw [← Real.log_mul ha hb]
  exact Real.log_le_log hy hc

-- Final calculation follows `MomentPacking.permute_iAct` (Snag).
lemma vol_dilate
    (P Q : ∀ i, Port L (s.band i) I)
    (c : s.f.I → ℤ) (hc : ∀ i, c i ≠ 0) (hsub : s.clock.Sub c)
    (h : ∀ i x, x ∈ P i → (c i : MatrixModels.R L (s.band i)) • x ∈ Q i) :
    volumeHt s.batch.toScale P ≤ volumeHt s.batch.toScale Q := by
  refine vol_perm P Q (fun i x => (c i : MatrixModels.R L (s.band i)) • x) ?_ h
  let pi (i) : (I → ℤ) →+ MatrixModels.Wire L (s.band i) I :=
    { toFun := fun x j => x j
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  refine MomentPacking.permute_of_denominator pi ?_ (.of_additive (fun i x y => smul_add _ x y))
    s.clock.ramp.log ?_ c ((s.clock.sub_iff c).mp hsub) ?_
  · intro i x
    refine ⟨fun j => (x j).val, ?_⟩
    ext; simp [pi]
  · exact .of_forall fun i => inv_mul_cancel₀ (s.clock.lk_pos i).ne'
  · exact .of_forall fun i => ⟨hc i, fun x => ⟨x, Int.cast_smul_eq_zsmul ..⟩⟩

lemma bill_dilate [HasSubmoduleCharts] (x : Scene s I)
    (P Q : Seat s L I) (hq : Q ≤ P)
    (c : ℕ → ℤ) (hc : ∀ i, c i ≠ 0) (hsub : j.d.clock.Sub c)
    (h : ∀ n z, z ∈ P n → (c n : MatrixModels.R L (s.bits n)) • z ∈ Q n) :
    P.score x ≤ Q.score x := by
  apply sub_nonpos.mp
  refine ((width s).valAt_diff_le x (.of_forall fun _ => hq _)).trans (sub_nonpos.mpr ?_)
  apply (algebraMap_strictMono (OAI.Analysis.RealGerm s.batch.toScale.U)).le_iff_le.mp
  rw [(width s).real_portVolume, (width s).real_portVolume]
  refine vol_dilate _ _ (c ∘ s.f.n) (fun _ => hc _) ?_ (fun _ => h _)
  exact fun e he => s.f.tendsto.eventually (hsub e he)

end DeletionFiltration

/-! ### Parameters and slicing -/

/-- Pair of scenes, and the arithmetic parameters. -/
structure DeletionFiltrationData (r : FilteredTestSystem) (s : MeasurementStage j) (L : ℕ) where
  see : Bool → Scene s r.Wire
  u : ℕ → ℤ
  ne : ∀ n, u n ≠ 0
  small : j.d.clock.Sub u
  m : ℕ → ℕ
  lower : ∀ n, j.d.clock.k n ^ j.d.clock.a ≤ (L : ℝ) ^ m n

namespace DeletionFiltrationData

variable {r : FilteredTestSystem} (t : DeletionFiltrationData r s L)

/-- Number of slices. -/
def span (s : MeasurementStage j) : ℕ :=
  ⌊2 * (s.R : ℝ) / j.d.clock.a⌋₊ + 1

def mark (n) : MatrixModels.R L (s.bits n) := (L : MatrixModels.R L (s.bits n)) ^ t.m n

lemma enough [Fact L.Prime] :
    ∀ᶠ n in j.d.clock.U, t.mark n ^ span s = 0 := by
  have hgap : 2 * (s.R : ℝ) < j.d.clock.a * span s := by
    rw [← div_lt_iff₀' j.d.clock.a_pos, span, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  filter_upwards [(s.rootsOfUnityOrder_growth L).rate _ hgap] with n hn
  have hle : (s.rootsOfUnityOrder L n : ℝ) ≤ (L : ℝ) ^ (t.m n * span s) := by
    have hk := j.d.clock.k_pos n
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_mul_natCast hk.le] at hn
    rw [pow_mul]
    exact hn.trans (pow_le_pow_left₀ (by positivity) (t.lower n) _)
  have hdeg : depth L (s.bits n) ≤ t.m n * span s :=
    (Nat.pow_le_pow_iff_right (Fact.out : L.Prime).one_lt).mp (by exact_mod_cast hle)
  rw [mark, ← pow_mul, ← Nat.cast_pow]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow L hdeg)

/-- Step ideal, cut down on bad indices to guarantee a uniform number of steps. -/
def grain (n) : Ideal (MatrixModels.R L (s.bits n)) :=
  if t.mark n ^ span s = 0 then Ideal.span {t.mark n} else 0

lemma grain_ae [Fact L.Prime] :
    ∀ᶠ i in s.f.V, t.grain (s.f.n i) = Ideal.span {t.mark (s.f.n i)} :=
  (s.f.tendsto.eventually t.enough).mono (fun _ h => ite_eq_left h)

def cut (k n : ℕ) := t.grain n ^ k

lemma cut_first (n) : t.cut 0 n = ⊤ := by
  rw [cut, pow_zero, Ideal.one_eq_top]

lemma cut_last (n) : t.cut (span s) n = ⊥ := by
  rw [cut, grain]
  split
  · rwa [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot]
  · rw [zero_pow (show span s ≠ 0 from Nat.succ_ne_zero _), Ideal.zero_eq_bot]

lemma cut_mul (k n) : t.cut k n * t.grain n = t.cut (k+1) n :=
  (pow_succ ..).symm

lemma cut_desc (k n) : t.cut (k+1) n ≤ t.cut k n :=
  Ideal.pow_le_pow_right (I := t.grain n) (Nat.le_succ k)

/-! ### Static tests -/

def bench (_ : DeletionFiltrationData r s L) (a : Test) : Seat s L r.Wire :=
  fun _ => r.seat a _

def wing (k : ℕ) : Seat s L r.Wire :=
  fun n => r.slice (t.cut k n)

def stump (k : ℕ) : Seat s L r.Wire :=
  fun n => r.rest (t.cut k n) (t.cut (k+1) n)

def del (k : ℕ) (α : r.shape.Pin) : Seat s L r.Wire :=
  fun n => r.deletion (t.u n) α (t.cut k n) (t.cut (k+1) n)

def middle (k : ℕ) : Seat s L r.Wire :=
  fun n => r.inside (t.cut k n)

lemma wing_first : t.wing 0 = t.bench .PI :=
  funext fun n => by rw [wing, cut_first]; exact r.slice_top _

lemma wing_last : t.wing (span s) = t.bench .I :=
  funext fun n => by rw [wing, cut_last]; exact r.slice_bot _

/-- Values at menu tests (arc or common according to test). -/
def pay (a : Test) : ℝ := (t.bench a).score (t.see a.arc)

lemma pay_common {a : Test} (ha : a.arc = false) :
    t.pay a = (t.bench a).score (t.see false) := by rw [pay, ha]

def value (p : Seat s L r.Wire) : ℝ := p.score (t.see false)

/-- Loss from deletion of one dart in a single slice. -/
def loss (k : ℕ) (α : r.shape.Pin) : ℝ := t.value (t.wing k) - t.value (t.del k α)

/-! ### Interpolation -/

def joint (k : ℕ) := t.wing k ⊓ Finset.univ.inf (t.del k)

lemma joint_le_del (k α) : t.joint k ≤ t.del k α :=
  inf_le_right.trans (Finset.inf_le (Finset.mem_univ α))

lemma le_joint (k) : t.wing (k+1) ≤ t.joint k := by
  refine le_inf (fun n => r.slice_mono (t.cut_desc k n)) ?_
  exact Finset.le_inf fun α _ n => r.le_deletion _ α (t.cut_desc k n)

lemma stride_small :
    j.d.clock.Sub (r.stride ∘ t.u) := by
  rw [GrowthScale.sub_iff]
  exact MomentPacking.sampleMatrix_det_sub _ _ ((j.d.clock.sub_iff _).mp t.small)

section

variable [Fact L.Prime] [HasSubmoduleCharts]

lemma joint_value (k) : t.value (t.joint k) ≤ t.value (t.wing (k+1)) :=
  DeletionFiltration.bill_dilate _ _ _ (t.le_joint k)
    (r.stride ∘ t.u) (fun n => MomentPacking.sampleMatrix_ne _ _ (t.ne n)) t.stride_small
    (fun n z hz => r.to_slice _ z fun α => t.joint_le_del k α n hz)

lemma interpolate (k) :
    t.value (t.wing k) - t.value (t.wing (k+1)) ≤ ∑ α, t.loss k α :=
  (sub_le_sub_left (t.joint_value k) _).trans
    (DeletionFiltration.bill_deletions _ _ _ (fun α _ => r.deletion_le _ α) _)

lemma interpolate_all :
    t.pay .PI - t.pay .I ≤
      ∑ α, ∑ k ∈ Finset.range (span s), t.loss k α := by
  rw [Finset.sum_comm]
  calc
    _ = t.value (t.wing 0) - t.value (t.wing (span s)) := by rw [wing_first, wing_last]; rfl
    _ = ∑ k ∈ Finset.range (span s),
          (t.value (t.wing k) - t.value (t.wing (k+1))) :=
        (Finset.sum_range_sub' (fun k => t.value (t.wing k)) _).symm
    _ ≤ _ := Finset.sum_le_sum fun k _ => t.interpolate k

end

/-! ### Merge certificate -/

/-- What we need from a pairing of static tests, for a given dart. -/
structure PreservesDeletionPairs (α : r.shape.Pin) (rel : Peer s L r.Wire) : Prop where
  moves : MixedScoreBound rel (t.see true) (t.see false)
  common (a : Test) (ha : a.arc = false) : rel (t.bench a) (t.bench a)
  slices (k : ℕ) : rel (t.wing k) (t.wing k)
  head (k : ℕ) : rel (t.stump k) (t.del k α)

/-- Budget at the beginning of the slice steps. -/
def basis : ℝ :=
  t.pay .G + (t.pay .VB - t.pay .B) + (t.pay .VQ - t.pay .V)

/-- Budget counter at depth k (the merges are performed in descending order). -/
def tab (α : r.shape.Pin) (k : ℕ) : ℝ :=
  t.basis +
    ((∑ i ∈ Finset.range (span s), t.loss i α) -
     ∑ i ∈ Finset.range k, t.loss i α)

/-- Target bound from the merge. -/
def cap : ℝ :=
  t.pay .Top + t.pay .B + t.pay .V + t.pay .Pc + t.pay .XTV -
    t.pay .G - t.pay .VB - t.pay .VQ - t.pay .PcTN - t.pay .XTVout

lemma pair_pointwise {a b c d : Seat s L r.Wire}
    (h : ∀ n, a n ⊔ b n = c n ∧ a n ⊓ b n = d n) :
    a ⊔ b = c ∧ a ⊓ b = d :=
  ⟨funext fun n => (h n).1, funext fun n => (h n).2⟩

namespace PreservesDeletionPairs

variable {t} {α : r.shape.Pin} {rel : Peer s L r.Wire} (w : t.PreservesDeletionPairs α rel)
include w

lemma ticket (a : Test) (ha : a.arc = false) :
    AdmissibleOutput rel (t.see false) (t.bench a) (t.pay a) :=
  ⟨_, w.common a ha, t.pay_common ha⟩

lemma offer (a : Test) :
    AdmissibleInput rel (t.see true) (t.see false) (t.bench a) (t.pay a) := by
  cases h : a.arc
  · exact (w.ticket a h).input _
  · rw [pay, h]; exact admissibleInput_arc ..

lemma seed :
    MergeChainScore rel (t.see true) (t.see false) (t.middle (span s)) t.basis := by
  have b := (w.offer .G).start.merge (W := fun _ => r.primed _)
    (w.offer .VB) (w.ticket .B rfl) (pair_pointwise fun _ => r.merge_one _)
  exact b.merge (w.offer .VQ) (w.ticket .V rfl) (pair_pointwise fun n => by
    rw [middle, cut_last]
    exact r.merge_two _)

lemma climb {k} (hk : k ≤ span s) :
    MergeChainScore rel (t.see true) (t.see false) (t.middle k) (t.tab α k) := by
  induction hk using Nat.decreasingInduction with
  | self =>
    rw [tab, sub_self, add_zero]
    exact w.seed
  | of_succ k _ ih =>
    have e : t.tab α k = t.tab α (k+1) + t.loss k α := by
      rw [tab, tab, Finset.sum_range_succ]
      abel
    have pick : AdmissibleOutput rel (t.see false) (t.wing k) (t.value (t.wing k)) :=
      ⟨_, w.slices k, rfl⟩
    have drop : AdmissibleOutput rel (t.see false) (t.stump k) (t.value (t.del k α)) :=
      ⟨_, w.head k, rfl⟩
    rw [e]
    exact ih.merge (pick.input _) drop
      (pair_pointwise fun n => r.merge_three (t.cut_desc k n))

lemma cash :
    t.tab α 0 + (t.pay .PcTN - t.pay .Pc) + (t.pay .XTVout - t.pay .XTV) ≤
      t.pay .Top := by
  have b := (w.climb (Nat.zero_le _)).merge (W := fun _ => r.loaded _)
    (w.offer .PcTN) (w.ticket .Pc rfl) (pair_pointwise fun n => by
      rw [middle, cut_first]
      exact r.merge_four _)
  exact w.moves.pay
    (b.merge (w.offer .XTVout) (w.ticket .XTV rfl)
      (pair_pointwise fun _ => r.merge_five _))
    (w.ticket .Top rfl)

lemma bound : (∑ k ∈ Finset.range (span s), t.loss k α) ≤ t.cap := by
  have h := w.cash
  rw [tab, basis, Finset.sum_range_zero] at h
  unfold cap
  linarith only [h]

end PreservesDeletionPairs

/-- Interpolation uses a common measurement, and each deletion pair
contributes its own bound. -/
theorem feasible [Fact L.Prime] [HasSubmoduleCharts]
    (winds : ∀ α, ∃ rel, t.PreservesDeletionPairs α rel) :
    r.Feasible t.pay := by
  refine t.interpolate_all.trans ((Finset.sum_le_sum (g := fun _ => t.cap) ?_).trans_eq ?_)
  · intro α _
    obtain ⟨_, w⟩ := winds α
    exact w.bound
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cap]

end DeletionFiltrationData
end OAI.NumberTheory.Transcendence.PadicSchanuel.FilteredTestSystem

/-! ### Applying the abstract argument

Apply the comparison realization to the lattice constraints for the rank tests.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel
open OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.Schanuel ModelComparison MergeBounds MatrixModels

namespace FilteredTestSystem.DeletionFiltration

section

variable (r : FilteredTestSystem) {a : FilteredTestSystem.Test} {A : Type} [CommRing A]

lemma not_graph (ha : a.arc = false) : a ≠ .G := by
  rintro rfl; cases ha

lemma no_extra (ha : a.arc = false) (ho : ¬ a.picks .Out)
    (s : FilteredTestSystem.Shade) (he : s.extra) : ¬ a.picks s := by
  simp [Shade.extra] at he
  rcases he with rfl|rfl <;> cases a <;> first | contradiction | decide

lemma safe_sub (ha : a.arc = false) (ho : ¬ a.picks .Out)
    {P : Submodule A (r.Wire → A)} (h : P ≤ r.seat a A) :
    r.encodingShape.Safe P := by
  refine Or.inr fun x hx => ?_
  have dvd := (r.mem_seat_simple a (not_graph ha) _).mp (h hx)
  refine ⟨fun i => dvd (.inl i) ho, fun i hi => dvd (.inr i) ?_⟩
  exact no_extra ha ho _ ((r.extra_eq i).trans hi)

lemma safe (ha : a.arc = false) : r.encodingShape.Safe (r.seat a A) := by
  by_cases ho : a.picks .Out
  · refine Or.inl fun x hx => (r.mem_seat_simple a (not_graph ha) _).mpr ?_
    rintro (j|i) h
    · exact (h ho).elim
    · exact hx i
  exact safe_sub r ha ho le_rfl

lemma safe_PI {P : Submodule A (r.Wire → A)} (h : P ≤ r.seat .PI A) :
    r.encodingShape.Safe P :=
  safe_sub r (a := .PI) rfl (by decide) h

end

lemma congr_mark {n L m u : ℕ} [NeZero n] {d : ℤ} {x : ZMod n}
    (h : (x.val : ZMod (L ^ m)) = u * (d : ZMod (L ^ m))) :
    x - (((u : ℕ) : ℤ) : ZMod n) * (d : ZMod n) ∈ Ideal.span {(L : ZMod n) ^ m} := by
  have dvd : ((L ^ m : ℕ) : ℤ) ∣ x.val - u * d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h, sub_self]
  apply Ideal.mem_span_singleton.mpr
  simpa using map_dvd (Int.castRingHom (ZMod n)) dvd

open Filter

variable [StateSpace.Facts] {p n L : ℕ} [Fact p.Prime]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Calibration.Base P}
variable {w d R : ℕ} {hd : 0 < d} {hdR : d < R}
local notation "ρ" => P.filteredTests w d R hd hdR
variable {g : TwoStageEncoding B (P.filteredTests w d R hd hdR).encodingShape} {s : MeasurementStage (P.job d)} (c : BalancedMeasurement g s)

def deletionFiltrationData : DeletionFiltrationData ρ s L where
  see := c.toMeasuredPair.scene
  u i := P.u i
  ne i := (Int.natCast_pos.mpr (P.u_pos i)).ne'
  small := fun e he => (P.u_small e he).mono fun i hi => by simpa using hi
  m := P.m
  lower := P.m_large

lemma volume_peer {α : (ρ).shape.Pin} {a b : Seat s L (ρ).Wire} (h : c.peer α a b) :
    volumeHt s.batch.toScale a.pull = volumeHt s.batch.toScale b.pull := by
  apply s.batch.toScale.eval_congr
  refine h.mono fun i hi => ?_
  have hm : Function.Injective (c.trans α i).val.mulVecLin :=
    Matrix.mulVec_injective_of_isUnit (c.trans α i).isUnit
  rw [← hi.2, ← Nat.card_congr (Submodule.equivMapOfInjective _ hm (b.pull i)).toEquiv]

lemma peer_bot (α : (ρ).shape.Pin) :
    c.peer α ⊥ ⊥ :=
  .of_forall fun _ => ⟨safe_PI ρ bot_le, Submodule.map_bot _⟩

variable [Fact L.Prime] [HasMatrixPermutationModels]

lemma preservesDeletionPairs (mv : MergeBoundFromBalance) (α : (ρ).shape.Pin) :
    (deletionFiltrationData c).PreservesDeletionPairs α (c.peer α) where
  moves := mv (c.balance α) (c.band true) (c.band false)
    (fun _ _ => volume_peer c) (peer_bot c α)
  common _ ha := .of_forall fun _ =>
    ⟨safe ρ ha, (ρ).map_trans_seat (fun e => (not_graph ha e).elim)⟩
  slices _ := .of_forall fun _ =>
    ⟨safe_PI ρ ((ρ).slice_le _), (ρ).map_trans_slice _ _⟩
  head k := by
    filter_upwards [(deletionFiltrationData c).grain_ae, c.short α] with i grain short
    have desc := (deletionFiltrationData c).cut_desc k (s.f.n i)
    refine ⟨safe_PI ρ (((ρ).rest_le desc).trans ((ρ).slice_le _)),
      (ρ).deletion_to_rest _ desc ((deletionFiltrationData c).cut_mul k _).le (fun j => ?_)⟩
    rw [grain]
    exact congr_mark (short j)

variable [HasSubmoduleCharts]

lemma pay_eq :
    (deletionFiltrationData c).pay = (ρ).measurements s L c.profile := by
  ext a
  let b := (deletionFiltrationData c).bench a
  have h := (width s).valAt_relabel (c.twist a.arc) (s.m.x (c.profile a.arc)) b.pull
  have fix : (fun i => (b.pull i).map (c.twist a.arc i).val.mulVecLin) = b.pull :=
    funext fun i => (ρ).map_twist_seat _ (by
      rintro rfl
      exact funext fun _ => c.offset_x i _)
  rw [fix] at h
  exact h

lemma feasible (mv : MergeBoundFromBalance) : (ρ).Feasible ((ρ).measurements s L c.profile) := by
  rw [← pay_eq c]
  exact (deletionFiltrationData c).feasible fun α => ⟨_, preservesDeletionPairs c mv α⟩

end FilteredTestSystem.DeletionFiltration

theorem rankObstructionSetup_of_comparison [HasMatrixPermutationModels] [HasSubmoduleCharts]
    (de : ComparisonRealization) (mv : MergeBoundFromBalance) : RankObstructionSetup := by
  intro _ _ p n L _ _ hp D z t tc P u v hv hc hs B w d R hd hdR r g
  obtain ⟨s, ⟨c⟩⟩ := de hp P u v hv hc hs g
  exact ⟨s, c, FilteredTestSystem.DeletionFiltration.feasible c mv⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel
