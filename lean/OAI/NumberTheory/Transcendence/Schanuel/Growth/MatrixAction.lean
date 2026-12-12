module
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.DiscOperations
public import OAI.NumberTheory.Transcendence.Schanuel.Register.PushPull
import OAI.NumberTheory.Transcendence.Schanuel.Growth.Adjunction

/-!
# Matrix actions on discs of digit registers
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Filter MovingFlags Growth
open scoped Alphabet Matrix

variable {ι α β : Type} [StateSpace.Facts] {M : DigitScale ι}
variable {K : Type*} {n : ι → ℕ}

theorem Growth.Disc.arrow_of_rim {B : ScaledFamily ι} [Finite α] [Finite β]
    {x : (ι → ClosedUnitDisc) → Register B n α} {y : (ι → ClosedUnitDisc) → Register B n β}
    (hx : Disc x) (hy : Disc y)
    {g : Matrix β α (UltraGerm B.U ℂ)}
    (hr : ∀ ζ, Register.Arrow g (x (rim ζ)) (y (rim ζ))) (z) :
    Register.Arrow g (x z) (y z) :=
  hy.map_of_rim hx hr z

theorem Growth.Disc.maxwell_of_rim [Finite α]
    {x : (ι → ClosedUnitDisc) → Register M.toScaledFamily n α}
    (hx : Disc x) (hr : ∀ ζ, Register.Maxwell M (x (rim ζ))) (z) :
    Register.Maxwell M (x z) :=
  fun w hw _ => hx.arrow_of_rim hx (fun ζ => hr ζ w hw) z

theorem Growth.Disc.boxed_of_rim [Finite α]
    {x : (ι → ClosedUnitDisc) → FullRegister M α} (hx : Disc x) {d}
    (hr : ∀ ζ, FullRegister.Boxed d (x (rim ζ))) (z) :
    FullRegister.Boxed d (x z) :=
  ⟨hx.lower_of_rim (fun ζ => (hr ζ).1) z, hx.upper_of_rim (fun ζ => (hr ζ).2) z⟩

variable [DigitScale.Facts]

section

variable [Finite α] [Finite β]

theorem Register.discContraction_push (g : Matrix β α (UltraGerm M.U ℂ)) :
    DiscContraction (Register.push g : Register M.toScaledFamily n α → _) :=
  LimitState.discContraction_back (M.quasi_q ..)

theorem Growth.HasContinuousRep.push [TopologicalSpace K]
    {x : (ι → K) → Register M.toScaledFamily n α} (hx : HasContinuousRep x)
    (g : Matrix β α (UltraGerm M.U ℂ)) :
    HasContinuousRep (fun z => Register.push g (x z)) :=
  hx.back (M.quasi_q ..)

variable {x : (ι → ClosedUnitDisc) → Register M.toScaledFamily n α}

theorem Growth.SubDisc.push (hx : SubDisc x) (g : Matrix β α (UltraGerm M.U ℂ)) :
    SubDisc (fun z => Register.push g (x z)) :=
  hx.back (M.quasi_q ..)

theorem Growth.Disc.push (hx : Disc x) (g : Matrix β α (UltraGerm M.U ℂ)) {a : RealGerm M.U}
    (hl : ∀ z, (Register.push g (x z)).length = a) :
    Disc (fun z => Register.push g (x z)) :=
  hx.back (M.quasi_q ..) hl

end

section

variable [Finite α] [Finite β]

theorem Register.discContraction_pull (g : Matrix β α (UltraGerm M.U ℂ)) :
    DiscContraction (Register.pull g : Register M.toScaledFamily n β → _) :=
  LimitState.discContraction_forward (M.quasi_q ..)

theorem Growth.HasContinuousRep.pull [TopologicalSpace K]
    {x : (ι → K) → Register M.toScaledFamily n β} (hx : HasContinuousRep x)
    (g : Matrix β α (UltraGerm M.U ℂ)) :
    HasContinuousRep (fun z => Register.pull g (x z)) :=
  hx.forward (M.quasi_q ..)

variable {x : (ι → ClosedUnitDisc) → Register M.toScaledFamily n β}

theorem Growth.SuperDisc.pull (hx : SuperDisc x) (g : Matrix β α (UltraGerm M.U ℂ)) :
    SuperDisc (fun z => Register.pull g (x z)) :=
  hx.forward (M.quasi_q ..)

theorem Growth.Disc.pull (hx : Disc x) (g : Matrix β α (UltraGerm M.U ℂ)) {a : RealGerm M.U}
    (hl : ∀ z, (Register.pull g (x z)).length = a) :
    Disc (fun z => Register.pull g (x z)) :=
  hx.forward (M.quasi_q ..) hl

end

section

variable [Finite α]

theorem Register.discContraction_strip (s : α → ι → ℕ) (b : ι → ℕ) :
    DiscContraction (Register.strip s b : Register M.toScaledFamily n α → _) :=
  LimitState.discContraction_forward (M.quasi_slice ..)

theorem Growth.HasContinuousRep.strip [TopologicalSpace K]
    {x : (ι → K) → Register M.toScaledFamily n α} (hx : HasContinuousRep x)
    (s : α → ι → ℕ) (b : ι → ℕ) :
    HasContinuousRep (fun z => Register.strip s b (x z)) :=
  hx.forward (M.quasi_slice ..)

variable {x : (ι → ClosedUnitDisc) → Register M.toScaledFamily n α}

theorem Growth.SuperDisc.strip (hx : SuperDisc x) (s : α → ι → ℕ) (b : ι → ℕ) :
    SuperDisc (fun z => Register.strip s b (x z)) :=
  hx.forward (M.quasi_slice ..)

theorem Growth.Disc.strip (hx : Disc x) (s : α → ι → ℕ) (b : ι → ℕ) {a : RealGerm M.U}
    (hl : ∀ z, (Register.strip s b (x z)).length = a) :
    Disc (fun z => Register.strip s b (x z)) :=
  hx.forward (M.quasi_slice ..) hl

end

section

variable [Finite α] [Finite β]

theorem Growth.HasContinuousRep.turn [TopologicalSpace K]
    {x : (ι → K) → FullRegister M α} (hx : HasContinuousRep x) (g : Matrix β α (UltraGerm M.U ℂ)) :
    HasContinuousRep (fun z => FullRegister.turn g (x z)) :=
  (hx.push g).sup (.const (Register.band_step ..))

variable {x : (ι → ClosedUnitDisc) → FullRegister M α}

theorem Growth.SubDisc.turn (hx : SubDisc x) (g : Matrix β α (UltraGerm M.U ℂ)) :
    SubDisc (fun z => FullRegister.turn g (x z)) :=
  (hx.push g).sup (Disc.const (Register.band_step ..)).subDisc

theorem FullRegister.discContraction_turn (g : Matrix β α (UltraGerm M.U ℂ)) :
    DiscContraction (FullRegister.turn g : FullRegister M α → _) where
  toIntervalContraction := (LimitState.intervalContraction_sup _).comp (Register.discContraction_push g).toIntervalContraction
  disks hx := .inl (hx.subDisc.turn g)

theorem Growth.Disc.turn (hx : Disc x) (g : Matrix β α (UltraGerm M.U ℂ)) {a : RealGerm M.U}
    (hl : ∀ z, (FullRegister.turn g (x z)).length = a) :
    Disc (fun z => FullRegister.turn g (x z)) :=
  (hx.subDisc.turn g).disc hl

end

/-! ## Small GL -/

namespace Growth

omit [DigitScale.Facts] in
/-- Disk preservation when there's a retraction on the image. -/
theorem DiscContraction.disc_of_retract {ι' : Type*} {B : ScaledFamily ι'} {X Y : ι' → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
    {F : LimitState B X → LimitState B Y} {G : LimitState B Y → LimitState B X}
    (h : DiscContraction F) (h' : DiscContraction G)
    {x} (hx : Disc x) (e : ∀ z, G (F (x z)) = x z) :
    Disc (fun z => F (x z)) := by
  have d (z w) : LimitState.D (F (x z)) (F (x w)) = LimitState.D (x z) (x w) :=
    le_antisymm (h.D_le ..) (by simpa [e] using h'.D_le (F (x z)) (F (x w)))
  refine h.disc_of_length hx
    (c := (F (x 0)).length - (x 0).length) (fun z => ?_)
  linarith [d z 0,d 0 z,LimitState.D_sub (x z) (x 0),LimitState.D_sub (F (x z)) (F (x 0))]

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix α β (UltraGerm M.U ℂ)}

theorem Disc.push_gl {x : (ι → ClosedUnitDisc) → Register M.toScaledFamily n α} (hx : Disc x)
    (hg : M.SmallGL g h) :
    Disc (fun z => Register.push g (x z)) :=
  (Register.discContraction_push g).disc_of_retract (Register.discContraction_push h) hx (fun z => by
    rw [← Register.push_mul hg.bwd hg.fwd,hg.left,Register.push_one (hx.band z).lower])

theorem Disc.pull_gl {x : (ι → ClosedUnitDisc) → Register M.toScaledFamily n β} (hx : Disc x)
    (hg : M.SmallGL g h) :
    Disc (fun z => Register.pull g (x z)) :=
  (Register.discContraction_pull g).disc_of_retract (Register.discContraction_pull h) hx (fun z => by
    rw [← Register.pull_mul hg.fwd hg.bwd,hg.right,Register.pull_one (hx.band z).upper])

end Growth

/-! ## Varying families -/

variable [PseudoMetricSpace K] [CompactSpace K] [Finite α]

section

variable [Fintype β] {g : ι → K → Matrix β α ℂ}

omit [StateSpace.Facts] [DigitScale.Facts] in
private theorem near_round (M : DigitScale ι) (n : ι → ℕ) (G : ι → Matrix β α ℂ) :
    M.Near (Register.q n (matrixGerm M.U G))
      (fun i => ComplexDigits.round (G i)ᵀ) :=
  .of_eventually ((Register.q_flicker ..).mono fun _ h => congrFun h)

omit [StateSpace.Facts] in
theorem DigitScale.locallyClose_round (n : ι → ℕ) (hg : ∀ᶠ i in M.U, Continuous (g i)) :
    M.LocallyClose (fun i z => ComplexDigits.round (n := n i) (g i z)ᵀ) where
  quasi z := (near_round M n (fun i => g i (z i))).quasi (M.quasi_q ..)
  small := by
    let := Fintype.ofFinite α
    let f (i : ι) (z : K) (a : β × α) := 2 ^ n i * g i z a.1 a.2
    have δ (i : ι) : ∃ d : ℝ, 0 < d ∧ (Continuous (g i) →
        ∀ ⦃z w⦄, dist z w < d → dist (f i z) (f i w) < 1) := by
      by_cases h : Continuous (g i)
      · have c : Continuous (f i) :=
          continuous_pi fun _ => continuous_const.mul (h.matrix_elem _ _)
        obtain ⟨d,r,e⟩ := Metric.uniformContinuous_iff.mp
          (CompactSpace.uniformContinuous_of_continuous c) 1 one_pos
        exact ⟨d,r, fun _ => e⟩
      · exact ⟨1,one_pos,fun h' => (h h').elim⟩
    choose d r e using δ
    refine ⟨d,r, fun z w h => ?_⟩
    refine (near_round M n (fun i => g i (z i))).symm.trans
      ((M.q_near ?_).trans (near_round M n (fun i => g i (w i))))
    intro a b
    change M.K.log.Sub (seqGerm M.U (fun i => 2 ^ n i * (g i (z i) a b - g i (w i) a b)))
    refine M.K.log.sub_of_bounded 1 ?_
    filter_upwards [hg] with i hi
    rw [mul_sub, ← dist_eq_norm]
    exact (dist_le_pi_dist (f i (z i)) (f i (w i)) (a,b)).trans (e i hi (h i)).le

end

namespace Growth

variable [Finite β]

theorem HasContinuousRep.push_vary {x : (ι → K) → Register M.toScaledFamily n α} (hx : HasContinuousRep x)
    {g : ι → K → Matrix β α ℂ}
    (hg : ∀ᶠ i in M.U, Continuous (g i)) :
    HasContinuousRep (fun z => Register.push (matrixGerm M.U fun i => g i (z i)) (x z)) := by
  let := Fintype.ofFinite β
  exact (hx.back_vary (DigitScale.locallyClose_round n hg)).congr (fun z =>
    (LimitState.back_near (M.quasi_q ..) (near_round M n (fun i => g i (z i))) 0 (x z)).symm)

theorem HasContinuousRep.pull_vary {x : (ι → K) → Register M.toScaledFamily n β} (hx : HasContinuousRep x)
    {g : ι → K → Matrix β α ℂ}
    (hg : ∀ᶠ i in M.U, Continuous (g i)) :
    HasContinuousRep (fun z => Register.pull (matrixGerm M.U fun i => g i (z i)) (x z)) := by
  let := Fintype.ofFinite β
  exact (hx.forward_vary (DigitScale.locallyClose_round n hg)).congr (fun z =>
    (LimitState.forward_near (M.quasi_q ..) (near_round M n (fun i => g i (z i))) 1 (x z)).symm)

theorem HasContinuousRep.turn_vary {x : (ι → K) → FullRegister M α} (hx : HasContinuousRep x)
    {g : ι → K → Matrix β α ℂ}
    (hg : ∀ᶠ i in M.U, Continuous (g i)) :
    HasContinuousRep (fun z => FullRegister.turn (matrixGerm M.U fun i => g i (z i)) (x z)) :=
  (hx.push_vary hg).sup (.const (Register.band_step ..))

end Growth
end OAI.NumberTheory.Transcendence.Schanuel
