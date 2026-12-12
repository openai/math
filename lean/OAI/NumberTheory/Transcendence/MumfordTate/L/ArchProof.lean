module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Arch
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Energy
import OAI.NumberTheory.Transcendence.Compiler.Samples
import OAI.NumberTheory.Transcendence.MatrixApprox.Basic

/-!
# The archimedean protocol obstruction

Use a singleton slot at fixed timing. If March succeeds, the game
suffers a loss over the tube. This is by induction on the number
of bridges remaining:

* With no bridges the terminal clause applies often, forcing loss
  by transfer.
* With one more bridge, loss after a small label shift forces a
  stumble. Since this happens often, again transfer yields loss.

Only the terminal load must be reflected in the alphabet threshold.
The bridge load is taken proportional to the number of steps times
the inverse density, giving the required polynomial dependence in
the log sensitivity. No effectiveness is needed on N (e.g., the
tolerance on the tube perturbation).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.L.Arch

open Compiler Slots MatrixApprox Filter Matrix
open Real (exp)
open Fintype (card)
open Costs (clock)
open scoped Matrix.Norms.Operator

variable {T : Type} [Fintype T] [DecidableEq T]

/-! ## Tube geometry for one trial -/

/-- Room to make all perturbations. `E` sets the precision needed
when realizing a label drift; `h` is the allowed log size. -/
structure Room (P : GL T ℂ) (D E h m : ℝ) (M M' : Matrix T T ℂ) : Prop where
  nonneg : 0 ≤ h
  bound : h ≤ m
  forward : 1 + ‖P.val‖ ≤ exp h
  back : ‖P⁻¹.val‖ ≤ exp h
  safe {x : T → ℂ} (hx : ‖x‖ ≤ exp h) :
    ‖M *ᵥ x‖ + 1 ≤ exp (m/D)
  close {x : T → ℂ} (hx : ‖x‖ ≤ exp h) :
    ‖(M - M') *ᵥ x‖ ≤ exp (-(E*m))

namespace Room

lemma eventually (P : GL T ℂ) {D : ℝ} (hD : 0 < D) (E : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ᶠ m : ℕ in atTop,
      ∀ M M', (∀ i j, ‖M i j‖ ≤ exp (m/N)) →
        (∀ i j, ‖M i j - M' i j‖ ≤ exp (-(N*m))) →
        Room P D E (m/N) m M M' := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (3*D), eventually_ge_atTop (E+2)]
    with N hN hND hNE
  have ht : Tendsto (fun m : ℕ => exp (m/N)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by positivity))
  filter_upwards [ht.eventually (eventually_ge_atTop (1 + ‖P.val‖)),
    ht.eventually (eventually_ge_atTop ‖P⁻¹.val‖),
    ht.eventually (eventually_ge_atTop ((card T : ℝ) + 1))]
    with m forward back hc M M' hM hM'
  have hm := div_le_self (Nat.cast_nonneg m) hN
  have mv {A : Matrix T T ℂ} {r : ℝ} (hr : ∀ i j, ‖A i j‖ ≤ exp r)
      {x : T → ℂ} (hx : ‖x‖ ≤ exp (m/N)) :
      ‖A *ᵥ x‖ ≤ card T * exp (r + m/N) := by
    rw [Real.exp_add, ← mul_assoc]
    exact (linfty_opNorm_mulVec ..).trans (mul_le_mul
      (opNorm_le_card (Real.exp_nonneg _) hr) hx (norm_nonneg _) (by positivity))
  refine ⟨by positivity, hm, forward, back, fun {x} hx => ?_, fun {x} hx => ?_⟩
  · refine (add_le_add (mv hM hx) (Real.one_le_exp (by positivity : 0 ≤ m/N + m/N))).trans ?_
    rw [← add_one_mul]
    refine (mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have : (m:ℝ) / N ≤ m / (3 * D) := by gcongr
    rw [mul_comm, ← div_div] at this
    linarith only [this]
  · refine (mv hM' hx).trans ((mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right zero_le_one).trans hc) (Real.exp_nonneg _)).trans ?_)
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hm, mul_le_mul_of_nonneg_right hNE (Nat.cast_nonneg m)]

variable {P : GL T ℂ} {D E h m : ℝ} {M M' : Matrix T T ℂ}
  (r : Room P D E h m M M') {x : T → ℂ}

include r

lemma one : 1 ≤ exp h := Real.one_le_exp r.nonneg

lemma at_x (hx : ‖x‖ ≤ exp h) : ‖M *ᵥ x‖ ≤ exp (m/D) :=
  (le_add_of_nonneg_right zero_le_one).trans (r.safe hx)

lemma at_unit (hx : ‖x‖ ≤ 1) : ‖M *ᵥ x‖ ≤ exp (m/D) :=
  r.at_x (hx.trans r.one)

/-- Terminal tolerance. -/
lemma sample_close (hE : 2 ≤ E) {B : ℝ} (hB : 1 ≤ B) (l : T → ℚ) (hx : ‖x‖ ≤ 1) :
    ‖samplePt P l (M *ᵥ x) - samplePt P l (M' *ᵥ x)‖ ≤ exp (-m/B) := by
  have hm := r.nonneg.trans r.bound
  rw [samplePt, samplePt, add_sub_add_left_eq_sub, ← mulVec_sub, ← sub_mulVec]
  refine (linfty_opNorm_mulVec ..).trans ((mul_le_mul r.back (r.close (hx.trans r.one))
    (norm_nonneg _) (Real.exp_nonneg _)).trans ?_)
  rw [← Real.exp_add, Real.exp_le_exp, neg_div]
  linarith only [div_le_self hm hB, mul_le_mul_of_nonneg_right hE hm, r.bound]

omit r
variable {F : Type} [Fintype F] [DecidableEq F] {C : Core T F} {n q : ℕ} [NeZero n]

/-- Realize a label shift by a drift between a tiny perturbation of
`M *ᵥ x` and another point in the tube. -/
lemma realize (r : Room C.P D E h m M M') (hE : 2 ≤ E)
    {δ ε : ℝ} (hδ : δ ≤ ε) (hε : ε ≤ 1) {u u' : T → ZMod n}
    (near : Nearby C.P q δ M' (QZ.ofZMod n ∘ u) (QZ.ofZMod n ∘ u'))
    (hx : ‖x‖ ≤ 1) :
    ∃ y z, ‖M *ᵥ y‖ ≤ exp (m/D) ∧ ‖z‖ ≤ exp (m/D) ∧
      ‖M *ᵥ x - z‖ ≤ exp (-(E*m)) ∧ Slot.Drift C q ε u u' z (M *ᵥ y) := by
  obtain ⟨v, eq, hv, fix⟩ := near
  have hv' := hv.trans hδ
  by_cases hq : q = 0
  swap
  · exact ⟨x, _, r.at_unit hx, r.at_unit hx, by rw [sub_self, norm_zero]; positivity,
      v, eq, hv', (ite_eq_right hq).symm⟩
  let w := C.P.val *ᵥ fun j => (v j : ℂ)
  have hw' : ‖w‖ ≤ ‖C.P.val‖ := by
    refine (linfty_opNorm_mulVec ..).trans (mul_le_of_le_one_right (norm_nonneg _)
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_))
    rw [Complex.norm_ratCast, ← Real.norm_eq_abs, Rat.norm_cast_real]
    exact (norm_le_pi_norm v j).trans (hv'.trans hε)
  have close := r.close (hw'.trans ((le_add_of_nonneg_left zero_le_one).trans r.forward))
  refine ⟨x - w, (M *ᵥ x) - (M - M') *ᵥ w,
    r.at_x ((norm_sub_le ..).trans ((add_le_add hx hw').trans r.forward)),
    ?_, by rw [sub_sub_cancel]; exact close, v, eq, hv', ?_⟩
  · have small : exp (-(E*m)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg
        (by positivity) (r.nonneg.trans r.bound)))
    exact (norm_sub_le ..).trans ((add_le_add le_rfl (close.trans small)).trans
      (r.safe (hx.trans r.one)))
  · rw [ite_eq_left hq, sub_mulVec, show M' *ᵥ w = w from fix hq, mulVec_sub, sub_sub]
    rw [sub_add_cancel]

end Room

/-! ## Definitive trial -/

variable {F I : Type} [Fintype F] [DecidableEq F] [Fintype I]
  {C : Core T F} {ρ : GQ →* GL T ZHat} {c : Costs} {n q k m : ℕ} [NeZero n]

def plain (m : ℕ) := Timing.start m (fun _ : Unit => 1)

def finalLoad (c : Costs) := 2 * (c.B : ℝ)

def bridgeLoad (t : ℕ) (r : ℝ) := 2 * (((t:ℝ)+1) * r)

def precision (c : Costs) (X : ℝ) := 1 + c.K X + c.H

local notation "here" => algebraMap qbar ℂ

structure Armed (p : Kit C c) (b : Block C ρ n) (q : ℕ)
    (e : Engine T F Unit c k m)
    (I : Type) [Fintype I] (a δ X D h : ℝ)
    (Λ : Matrix T T qbar) (Λ' : Matrix T T ℂ) : Prop where
  valid : e.Valid n (plain m) 1
  count : card I ≤ k ^ (card T * card Unit)
  a_ge : 1 ≤ a
  admits : a ≤ c.B
  radius : δ ≤ Slot.driftBound c.H (c.K X) (c.rho X) q
  threshold : c.threshold (finalLoad c) ≤ k
  final : p.Stock b q k (finalLoad c) D m
  bridge : p.Stock b q k X D m
  light : p.Light b q k m (.solid Λ)
  room : Room C.P D (precision c X) h m (Λ.map qbar.val) Λ'

def labels (u : I → T → ZMod n) (i : I) : T → QZ := QZ.ofZMod n ∘ u i

omit [Fintype T] [DecidableEq T] [Fintype I] in
lemma exists_labels {v : I → T → QZ} (h : n • v = 0) : ∃ u : I → T → ZMod n, labels u = v := by
  choose u hu using fun i => QZ.exists_ofZMod_vec (x:=v i) (congrFun h i)
  exact ⟨u, funext hu⟩

namespace Armed

variable {p : Kit C c} {b : Block C ρ n} {e : Engine T F Unit c k m}
  {a δ X D h r t t' : ℝ} {Λ : Matrix T T qbar} {Λ' : Matrix T T ℂ}
  (A : Armed p b q e I a δ X D h Λ Λ') {u v : I → T → ZMod n}
include A

local notation "tube" => Tube.solid Λ
local notation "M" => Λ.map qbar.val

lemma prec : 2 ≤ precision c X := by
  unfold precision
  linarith only [A.bridge.load.trans (c.K_ge A.bridge.load), c.H_nonneg]

variable [DecidableEq I]

lemma open_game (good : Good C.P a q k (labels u) M h) (ht : 0 ≤ t) :
    ¬e.Loss p b q (plain m) t (fun i _ => u i) Prod.fst tube := by
  obtain ⟨l,x,hl,hx,res⟩ := good
  exact e.not_loss ht A.valid A.count A.final Λ (l:=fun i _ => l i)
    (fun i _ j => (hl i j).mono A.admits) x (fun i _ => A.room.at_x (hx i))
    ((res.mono A.room.bound).reindex (Equiv.prodPUnit T).symm)

lemma finish (step : Costs.Step 1 t t' r (finalLoad c))
    (term : Terminal C.P a q k (labels u) Λ') :
    e.Slip p b q (plain m) t t' (finalLoad c) (fun i _ => u i) Prod.fst tube here := by
  obtain ⟨l,hl,thin⟩ := term
  intro σ Y _ x hx _ ha
  have thin' := ((thin x).mono e.kp (lt_of_lt_of_le zero_lt_one A.a_ge)
    (A.admits.trans c.B_le)).reindex (Equiv.prodPUnit T).symm
  refine e.terminal step A.valid A.count A.threshold (fun _ => A.final)
    (l:=fun i _ => l i) (fun i _ j => (hl i j).mono A.admits)
    (fun i _ => A.room.at_unit (hx i)) ?_ thin' σ ha
  exact fun i _ => A.room.sample_close A.prec c.B_ge (l i) (hx i)

lemma advance (step : Costs.Step 1 t t' r X)
    (near : ∀ i, Nearby C.P q δ Λ' (labels u i) (labels v i))
    (loss : e.Loss p b q (plain m) t' (fun i _ => v i) Prod.fst tube) :
    e.Slip p b q (plain m) t t' X (fun i _ => u i) Prod.fst tube here := by
  intro σ Y _ x hx paint ha
  choose y z hy hz close drift using fun i =>
    A.room.realize A.prec A.radius (c.driftBound_le_one ..) (near i) (hx i)
  refine e.bridge step A.valid A.count (loss here σ Y y paint)
    (fun i s key => A.bridge.small _ _ (A.room.at_unit (hx i)) (ha s key)) ?_
  intro i s key
  have hm : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr e.mp
  have pert := A.bridge.perturb (σ s) (u i) (A.room.safe ((hx i).trans A.room.one))
    (mul_pos ((by norm_num : (0:ℝ) < 2).trans_le A.prec) (by positivity))
    (close i) (ha s key)
  have slot := A.bridge.bridge (σ s) (hz i) (hy i) (ha s key) (drift i)
  refine (CloseFrom.stack (fun _ : Fin 1 => slot.of_near_left pert.near)).mono ?_ ?_
  · simp
  · rw [add_le_add_iff_right, max_le_iff, precision]
    exact ⟨by linarith only [hm], le_rfl⟩

lemma loss (hr : 1 ≤ r) {t j : ℕ} (hX : X = bridgeLoad t r) (hj : j ≤ t)
    (march : March C.P ρ a q k n δ r Λ Λ' j (labels u)) :
    e.Loss p b q (plain m) (clock t j) (fun i _ => u i) Prod.fst tube := by
  induction j generalizing u with
  | zero =>
    have step : Costs.Step 1 (clock t 0) 1 a (finalLoad c) := by
      simpa only [finalLoad, mul_one] using
        c.half le_rfl (Costs.clock_nonneg hj) le_rfl
          (by rw [Costs.clock_zero]; norm_num) A.a_ge A.admits
    rw [March] at march
    apply e.transfer step A.valid (fun _ => A.light) none here
    refine march.mono le_rfl fun g ⟨fix, term⟩ => ⟨fix, A.finish step ?_⟩
    unfold labels
    simp_rw [map_labAct]
    exact term
  | succ j ih =>
    have step : Costs.Step 1 (clock t (j+1)) (clock t j) r X := hX.symm ▸ Costs.clock_step hj hr
    rw [March] at march
    apply e.transfer step A.valid (fun _ => A.light) none here
    refine march.mono le_rfl fun g ⟨fix, w, hw, near, next⟩ => ⟨fix, ?_⟩
    obtain ⟨v,rfl⟩ := exists_labels hw
    refine A.advance step (fun i => ?_) (ih (Nat.le_of_succ_le hj) next)
    rw [labels, map_labAct]
    exact near i

lemma rules_out (hr : 1 ≤ r) {t : ℕ} (hX : X = bridgeLoad t r)
    {w : I → T → QZ} (hw : n • w = 0) (good : Good C.P a q k w M h) :
    ¬March C.P ρ a q k n δ r Λ Λ' t w := by
  obtain ⟨u, rfl⟩ := exists_labels hw
  exact fun march => A.open_game good (Costs.clock_nonneg le_rfl)
    (A.loss hr hX le_rfl march)

end Armed

/-! ## Asymptotics and conclusion -/

theorem bound [Nonempty T] [PackingPrinciple] [BlockTheorem]
    (levels : AllLevels C ρ) (p : Kit C c)
    {a cost : ℝ} (ha : 1 ≤ a) (hab : a ≤ c.B) (hc : c.minimum ≤ cost) :
    Bound C.P ρ 2000 a cost := by
  intro k hk q n t r hn hr
  have hk' := c.threshold_le_minimum.trans (hc.trans hk)
  have hkA := (c.le_threshold _).trans hk'
  have kp := c.k_pos hkA
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨l⟩ := levels n
  obtain ⟨s⟩ := BlockTheorem.supply l
  let b := s.toBlock
  have hX : 1 ≤ bridgeLoad t r :=
    one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _)) hr)
  have hY : 1 ≤ finalLoad c := one_le_mul_of_one_le_of_one_le (by norm_num) c.B_ge
  obtain ⟨D,hD,bridge,final⟩ := ((eventually_gt_atTop 0).and
    ((p.stocks b q kp hX).and (p.stocks b q kp hY))).exists
  obtain ⟨R,hR,light,room⟩ := ((eventually_gt_atTop 0).and
    ((p.eventually_light b T T q kp).and
      (Room.eventually C.P hD (precision c (bridgeLoad t r))))).exists
  have slots : card Unit ≤ c.B := by simpa using Nat.one_le_cast.mp c.B_ge
  have engines := p.engines n slots hkA (d:=fun _ => 1) (fun _ => Nat.one_pos)
  obtain ⟨N,next⟩ := eventually_atTop.1
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)).and
      (engines.and (bridge.and (final.and (light.and room)))))
  have hN : R ≤ N := (next N le_rfl).1
  refine ⟨N, Nat.cast_pos.mp (hR.trans_le hN), ?_⟩
  intro m hm I _ count u Λ Λ' hu height size close good
  obtain ⟨_,⟨e,valid⟩,bri,fin,light',room'⟩ := next m hm
  have hh : (m:ℝ) / N ≤ m / R := by gcongr
  classical
  have A : Armed p b q e I a (radius 2000 cost q t r)
      (bridgeLoad t r) D (m/R) Λ Λ' :=
    ⟨valid, by simpa, ha, hab, c.radius hc _ _ _, hk', fin, bri,
      light' _ (height.trans hh), room' _ _
        (fun i j => (size i j).trans (Real.exp_le_exp.mpr hh))
        (fun i j => (close i j).trans (by gcongr))⟩
  exact A.rules_out hr rfl hu (good.mono hh)

theorem Claim.assemblyStep [PackingPrinciple] [BlockTheorem] [SlotTheorem] : Claim := by
  obtain ⟨h,allow⟩ := Costs.allowance
  refine ⟨2000,h,by decide,?_⟩
  intro T F _ _ _ _ _ C ρ levels B complex a cost ha hc
  obtain ⟨c,hB,hab,min⟩ := allow B a complex.ge ha
  obtain ⟨p⟩ := nonempty_kit (c:=c) (complex.mono hB)
  exact bound levels p ha hab (min.trans hc)

end OAI.NumberTheory.Transcendence.MumfordTate.L.Arch
