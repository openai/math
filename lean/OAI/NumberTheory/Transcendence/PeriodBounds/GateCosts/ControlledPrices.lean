module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.LabelControls
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.OrbitProof
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PriceVectors
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.SiteGates
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PointwiseDrift
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.MatchVisibility

/-!
# Price under controls

Includes controlled ghost operation together with an arbitrary
label scalar (possibly using a different tap).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation CAT ComplexGL
open Filter Topology Metric
open scoped Matrix.Norms.L2Operator

section phase

variable {ι : Type} {b : ChargeScale ι} {X Y : Safe b.arch}
  {S : Safe b.arch → Type*} [Wires S]

lemma Guards.down {a : S (X ◇ Y)} {m m' : MaskRel X} (p : Guards a m) (le : m ≤ m') :
    Guards a m' :=
  fun _ t => p _ fun i x y h => t i x y (le _ _ _ h)

lemma ExactKeys.free {a : S (X ◇ Y)} (p : ExactKeys a)
    {g : ∀ i, X i → ComplexGL (Y i)} (u : ∀ i x, Uni (g i x)) :
    run (glide (Tube.blocks g)) a = a :=
  p _ (fun _ _ _ => congrArg _) u

lemma uni_blocks {g : ∀ i, X i → ComplexGL (Y i)} (u : ∀ i x, Uni (g i x)) (i) :
    Uni (Tube.blocks g i) := .block (u i)

lemma bend_add (p q : ∀ i, X i → ℂ) : bend (p+q) = bend p * bend q :=
  funext fun _ => wave_add ..

lemma uni_bend {p : ∀ i, X i → ℂ} (h : ∀ i j, (p i j).re = 0) (i) :
    Uni (bend p i) := .wave (h i)

lemma bend_blocks (p : ∀ i, X i × Y i → ℂ) :
    bend (X := X ◇ Y) p = Tube.blocks fun i x => wave (fun y => p i (x,y)) :=
  funext fun i => (block_wave (fun x y => p i (x,y))).symm

lemma bend_left (p : ∀ i, X i → ℂ) :
    bend (X := X ◇ Y) (fun i v => p i v.1) = Tube.par (bend p) 1 := by
  funext i
  rw [bend,Tube.par,bend,Pi.one_apply, ← wave_zero, wave_kron]
  simp

lemma FilteredBounds.shield {a : S X} (h : FilteredBounds a) (d) : Shields a d := by
  intro z hz
  exact h _ (by simp [hz])

lemma Haar.glaze {a : S X} (h : Haar a) : FilteredBounds a :=
  fun _ hp => h _ (uni_bend hp)

lemma ExactKeys.glaze {a : S (X ◇ Y)} (h : ExactKeys a) : FilteredBounds a := by
  intro p hp
  rw [bend_blocks]
  exact h.free fun _ _ => .wave fun _ => hp ..

lemma Guards.diag {a : S (X ◇ Y)} {m : MaskRel X} (h : Guards a m)
    {p : ∀ i, X i × Y i → ℂ} (t : Through m (fun i x y => p i (x,y)))
    (hp : ∀ i v, (p i v).re = 0) :
    run (glide (bend p)) a = a := by
  rw [bend_blocks]
  exact h _ (fun i x y g => congrArg wave (t i x y g)) (fun _ _ => .wave fun _ => hp ..)

namespace Pigment

private abbrev shade (p : ∀ i, X i → ℂ) :=
  fun i j => Complex.I * (p i j).im

private abbrev realField (p : ∀ i, X i → ℂ) : LogField X :=
  fun i j => (p i j).re

private lemma split (p : ∀ i, X i → ℂ) :
    bend p = bend (shade p) * power (realField p) 1 := by
  rw [power_one, ← bend_add]
  congr 1
  funext
  apply Complex.ext <;> simp [shade,realField]

private lemma scalarMatch (x : S X) (p : ∀ i, X i → ℂ)
    (fix : run (glide (bend (shade p))) x = x) (s : Shields x (realField p)) :
    Matched (bend p) x :=
  ⟨_, 1, uni_bend (p := shade p) (by simp [shade]), fun _ => .one, fix,
    by rw [glide_one, run_id], _, (split p).trans (mul_one _).symm, s⟩

private lemma scalar (x : S X) (h : FilteredBounds x) (p : ∀ i, X i → ℂ) : Matched (bend p) x :=
  scalarMatch x p (h _ (by simp [shade])) (h.shield _)

private lemma pow_sum (a d : LogField X) (z) :
    power (a+d) z = power a z * power d z := by
  simp only [power, ← bend_add, Pi.add_apply, Complex.ofReal_add, mul_add]
  rfl

private lemma inv_sum {x : S X} {a d} (h : Shields x a) (k : Shields x d) :
    Shields x (a+d) := by
  intro z hz
  have f (a : LogField X) : BoundedSurj (power a z) :=
    floats_uni (uni_bend (by simp [hz]))
  rw [pow_sum,(f a).run_mul (f d),k z hz,h z hz]

private abbrev pigment (s : ∀ i, X i → ℂ) :
    ∀ i, (X ◇ Y) i → ℂ := fun i j => s i j.1

private lemma pigment_blocks (s : ∀ i, X i → ℂ) (g : ∀ i, X i → ComplexGL (Y i)) :
    tinted s g = bend (pigment s) * Tube.blocks g := by
  rw [bend_blocks]
  funext i
  rw [tinted,Pi.mul_apply]
  unfold Tube.blocks
  rw [← map_mul]
  rfl

private lemma pigment_comm (s : ∀ i, X i → ℂ) (g : ∀ i, X i → ComplexGL (Y i)) :
    bend (pigment s) * Tube.blocks g = Tube.blocks g * bend (pigment s) := by
  rw [bend_blocks]
  funext i
  simp only [Tube.blocks,Pi.mul_apply, ← map_mul]
  congr 1
  ext
  simp [pigment, mul_comm]

variable {m : MaskRel X}

private lemma pose {x : S (X ◇ Y)} (h : Guards x m)
    {g : ∀ i, X i → ComplexGL (Y i)} (t : Through m g) :
    ∃ l : ∀ i, X i → ComplexGL (Y i), ∃ v : Tube (X ◇ Y),
      (∀ i, Uni (Tube.blocks l i)) ∧ (∀ i, Uni (v i)) ∧
      run (glide (Tube.blocks l)) x = x ∧ run (glide v) x = x ∧
      ∃ d, Tube.blocks g = Tube.blocks l * power d 1 * v ∧ Shields x d := by
  let l i y := stageLeft (g i y)
  let r i y := stageRight (g i y)
  have hl i y : Uni (l i y) := uni_stageLeft _
  have hr i y : Uni (r i y) := uni_stageRight _
  refine ⟨l,Tube.blocks r,uni_blocks hl,uni_blocks hr,
    h l (fun _ _ _ k => congrArg stageLeft (t _ _ _ k)) hl,
    h r (fun _ _ _ k => congrArg stageRight (t _ _ _ k)) hr,
    fun i j => pitch (g i j.1) j.2,?_,?_⟩
  · rw [power_one,bend_blocks]
    funext i
    simp only [Tube.blocks,Pi.mul_apply, ← map_mul]
    exact congrArg block (funext fun _ => svd _)
  intro z hz
  exact h.diag (fun i _ _ k => by funext; simp [t _ _ _ k]) (by simp [hz])

private lemma blocks {x : S (X ◇ Y)} (h : Guards x m)
    {g : ∀ i, X i → ComplexGL (Y i)} (t : Through m g) : Matched (Tube.blocks g) x :=
  let ⟨_,_,p⟩ := pose h t; ⟨_,_,p⟩

private lemma colors {x : S X} {y : S Y} (h : Guards (x ⊠ y) m) (gl : FilteredBounds x)
    {g : ∀ i, X i → ComplexGL (Y i)} (t : Through m g)
    (s : ∀ i, X i → ℂ) : Matched (tinted s g) (x ⊠ y) := by
  have fix (a : ∀ i, X i → ℂ) (u : ∀ i j, (a i j).re = 0) :
      run (glide (bend (pigment a))) (x ⊠ y) = x ⊠ y := by
    unfold pigment
    rw [bend_left a,glide_par (floats_uni (uni_bend u)) .one,
      run_par,gl a u,glide_one,run_id]
  obtain ⟨l,v,hl,hv,lf,vf,d,p,e⟩ := pose h t
  let c := pigment (Y := Y) s
  have hu := uni_bend (p := shade c) (by simp [shade])
  refine ⟨Tube.blocks l * bend (shade c),v,fun i => (hl i).mul (hu i),hv,
    ?_,vf,realField c + d,?_,inv_sum ?_ e⟩
  · rw [(floats_uni hl).run_mul (floats_uni hu),
      show run (glide (bend (shade c))) (x ⊠ y) = x ⊠ y from
        fix (shade s) (by simp [shade]),lf]
  · rw [pigment_blocks,p,← mul_assoc,← mul_assoc,pigment_comm,split c,pow_sum]
    simp only [mul_assoc]
  intro z hz
  exact fix (fun i j => z i * (s i j).re) (by simp [hz])

end Pigment

variable [∀ X, MetricSpace (S X)] [IsometricGates S]

lemma FilteredBounds.left {x : S X} {y : S Y} (h : FilteredBounds (x ⊠ y)) : FilteredBounds x := by
  intro p hp
  rw [← fare_zero, ← fare_left (floats_uni (uni_bend hp)) x y, ← bend_left, fare_zero]
  exact h _ fun _ _ => hp ..

variable [Nice S] [Calibrated S] [∀ X, WSpace (S X)] [Measured S]

lemma Haar.bill {x : S X} (h : Haar x) {g} (l : Light g) :
    fare x g ≤ peak g :=
  let u i := uni_stageLeft (g i)
  let v i := uni_stageRight (g i)
  (fare_matched u v (by rw [power_one]; exact funext fun _ => svd _) l
    (h _ u) (h _ v) (h.glaze.shield fun i => pitch (g i))).1

private lemma Matched.bill {x : S X} {g} (m : Matched g x) (l : Light g) :
    fare x g ≤ peak g :=
  let ⟨_,_,u,v,f,h,_,e,z⟩ := m
  (fare_matched u v e l f h z).1

lemma FilteredBounds.bill {x : S X} (h : FilteredBounds x) {p} (l : Light (bend p)) :
    fare x (bend p) ≤ peak (bend p) :=
  (Pigment.scalar x h p).bill l

lemma Guards.bill {a : S (X ◇ Y)} {m : MaskRel X} (h : Guards a m)
    {g : ∀ i, X i → ComplexGL (Y i)} (t : Through m g) :
    Light (Tube.blocks g) → fare a (Tube.blocks g) ≤ peak (Tube.blocks g) :=
  (Pigment.blocks h t).bill

lemma Guards.mix {x : S X} {y : S Y} {m : MaskRel X} (h : Guards (x ⊠ y) m)
    {g : ∀ i, X i → ComplexGL (Y i)} (t : Through m g)
    (gloss : FilteredBounds x) (s : ∀ i, X i → ℂ) :
    let f := Tube.blocks (fun i v => wave (fun _ => s i v) * g i v)
    Light f → fare (x ⊠ y) f ≤ peak f := by
  exact (Pigment.colors h gloss t s).bill

end phase

variable {F : ThermalInput} {n : ℕ}
  {S : Safe F.b.arch → Type*} [Wires S] [∀ X, MetricSpace (S X)] [IsometricGates S]

omit [IsometricGates S] in
lemma ExactKeys.paid {X : Safe F.b.arch}
    {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {x : S X} {y : S (F.page n Q)}
    (h : ExactKeys (x ⊠ y))
    {g : Lane F n X → ComplexGL Q} (u : ∀ z, Uni (g z)) :
    Paid x y g 0 :=
  Paid.free (float_mail_unitary u)
    (h.free (g := fun i x => spread F n i (fun j => g ⟨i,x,j⟩))
      (fun _ _ => uni_spread fun _ => u _))

lemma Haar.paid {X : Safe F.b.arch}
    {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {x : S X} {y : S (F.page n Q)}
    (h : Haar y)
    {g : Spot F n → ComplexGL Q} (u : ∀ i, Uni (g i)) :
    Paid x y (fun z => g (spot z)) 0 := by
  have k (i) : Uni (spotAir g i) := uni_spread fun _ => u _
  apply Paid.uncond
  rw [zero_mul]
  exact Voucher.fixed_in (floats_uni k) (h _ k)

variable {X Q : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype Q] [DecidableEq Q] [Nonempty Q]

local notation "PX" => F.page n X
local notation "PQ" => F.page n Q
local notation "zip" => F.zipG n X Q

def letter (z : Lane F n PX) : F.ι × X := (z.1,z.2.1 z.2.2)

lemma mail_array (g : F.ι → X → ComplexGL Q) :
    array n g = Tube.rewire (rowZip _ X Q)
      (mail (fun z : Lane F n PX => g z.1 (letter z).2)) := by
  unfold letter
  rw [mail_label g]
  funext
  unfold Tube.rewire
  rw [← wire_symm]
  exact (MulEquiv.apply_symm_apply _ _).symm

lemma Paid.array {x : S PX} {y : S PQ}
    {g : F.ι → X → ComplexGL Q} {p : ℝ}
    (h : Paid x y (fun z => g z.1 (letter z).2) p) :
    Voucher (run zip (x ⊠ y)) (array n g) (p * F.unit n) := by
  rw [mail_array]; exact h.wire _

lemma ExactKeys.tuned {x : S PX} {y : S PQ} (h : ExactKeys (x ⊠ y)) :
    Tuned (run zip (x ⊠ y)) := by
  intro g u
  have k := Paid.array (g := g) (h.paid (fun _ => u ..))
  rw [zero_mul] at k; exact k.fixed

lemma step_cost (F : ThermalInput) (n : ℕ) (v : ℝ) :
    √(2 ^ n) * v = (√2 / F.k * v) * F.unit n := by
  rw [ThermalInput.unit, show √(2 ^ n) = √2 ^ n by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ √2 ^ n),
      pow_right_comm,Real.sq_sqrt (by norm_num)]]
  have := F.k_pos
  field_simp

variable [Nice S] [Calibrated S] [∀ X, WSpace (S X)] [Measured S]

lemma FilteredBounds.center_slot (e : F.b.t = F.b.step) {A : Type} [Fintype A] [Nonempty A]
    {x : S (F.page n A)} (gl : FilteredBounds x) (y : S (F.page n Q))
    (p : Spot F n × A → ℂ) (t : ℝ) (ht : 0 ≤ t) (hp : ∀ z, ‖p z‖ ≤ t) :
    Paid x y (fun z => wave (fun _ => p (slot z))) (2*t) := by
  classical
  let v i j a := p (⟨i,j⟩,a)
  let g := bend (X := F.page n A) (fun i a => ∑ j, v i j (a j))
  have d (i) : drift g i ≤ 2*t * F.unit n := by
    refine le_trans (b := √(2^n) * t) ?_ ?_
    · rw [drift, show g i = _ from (spread_wave (v i)).symm]
      apply le_of_sq_le_sq _ (by positivity)
      rw [SpotPulse.weight e, mul_pow,Real.sq_sqrt (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have := SpotPulse.site_pos F n i
      apply Finset.expect_le Finset.univ_nonempty
      intro j _
      rw [sd_pitch_wave]
      exact pow_le_pow_left₀ (sd_nonneg _) (sd_le _ fun _ =>
        (Complex.abs_re_le_norm _).trans (hp _)) _
    · have := F.unit_pos n
      rw [step_cost F]
      gcongr
      rw [div_le_iff₀ F.k_pos]
      linarith [F.k_one,show √2 ≤ 2 by rw [Real.sqrt_le_iff]; norm_num]
  have h : Light g := ⟨_,.of_forall d⟩
  have e : mail (fun z : Lane F n _ => wave fun _ : Q => p (slot z)) = g.par 1 := by
    unfold g
    rw [← bend_left]
    funext i
    rw [mail_block]
    simp_rw [spread_wave (d := fun j (_ : Q) => p (slot ⟨i,_,j⟩)),block_wave]
    rfl
  rw [Paid,e]
  exact ⟨h.floats.par .one, (fare_left h.floats x y).trans_le
    ((gl.bill h).trans (le_of_tendsto' h.tendsto d))⟩

omit [DecidableEq X] in
lemma FilteredBounds.center (e : F.b.t = F.b.step) {x : S PX} (h : FilteredBounds x) (y : S PQ)
    (p : F.ι × X → ℂ) (t : ℝ) (_ht : 0 ≤ t) (hp : ∀ i, ‖p i‖ ≤ t) :
    Paid x y (fun z => wave (fun _ => p (letter z))) (2*t) := by
  exact h.center_slot e y (fun z => p (z.1.1,z.2)) t _ht (fun _ => hp _)

lemma Modest.from_swift (e : F.b.t = F.b.step)
    {A : Set (S (F.page n (X × Q)))} {r C D : ℝ} (r0 : 0 < r) (r1 : r ≤ 1)
    (c : 0 ≤ C) (d : 0 ≤ D)
    (coarse : ∀ a ∈ A, ∃ b, Tuned b ∧ dist a b ≤ D)
    (fast : ∀ a ∈ A, ∃ x y hot,
      a = run zip (x ⊠ y) ∧ FilteredBounds x ∧ GatePriceControl x y hot C r) :
    Modest A r := by
  obtain ⟨P⟩ := Pin.exists_chart (Q := Q)
  refine Modest.from_local (C := GatePriceControl.coeff P C r * F.unit n) e r0 (GatePriceControl.range_pos P)
    ?_ d coarse ?_
  · have := P.A_one
    have := F.unit_pos n
    unfold GatePriceControl.coeff; positivity
  · intro a ha s hs h g w
    obtain ⟨x,y,hot,rfl,k,T⟩ := fast a ha
    rw [mul_right_comm]
    exact (Paid.array (g := g) (T.holder r1 P hs h letter (k.center e y)
      (g := fun p => g p.1 p.2) (fun p => w p.1 p.2))).le

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
