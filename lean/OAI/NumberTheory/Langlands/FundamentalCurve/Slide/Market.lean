module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.Charged
public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.Cond.Condition
public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.Uncap

/-!
# The game attached to the graded market
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Slide

open Filter Topology MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def bil [FiniteDimensional ℝ E] (m : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Quad E :=
  ⟨LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp m)⟩

structure Market (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Type*) [CompleteLattice L] [Ranked L] [CutOK L]
    (L' : Type*) [CompleteLattice L'] [Ranked L'] [CutOK L'] (n : ℕ) where
  C : FlagChain L n
  H : E → Degree L
  K : FlagChain L' n
  V : ∀ i, Degree (K.Cell i)
  hc : ∀ x i, H x (C.cut i) ≠ ⊥
  mass : ∀ i, C.mass i = K.mass i
  m : Fin n → Quad E
  means : ∀ x i, (piece C (H x) (hc x) i).total = C.mass i * m i x
  fin : ∀ i, (V i).energy ≠ ⊤
  D : Quad E
  e : Quad E
  B : ℝ
  hB : 0 ≤ B
  support_pos : ∀ x, (H x).profit (B * ‖x‖^2) = 0
  support_neg : ∀ x, (H x).profit (-(B * ‖x‖^2)) =
    (H x).total + (B * ‖x‖^2) * rk (⊤ : L)
  M : ℝ
  hM : 0 ≤ M
  c : Price n
  y : Price n
  totals : ∀ i, (V i).total = y i + M * c i
  pin : Fin n → E → ℝ → ℝ → ℝ
  cont : ∀ (i) (ℓ : ℝ), 0 < ℓ → Continuous (fun z : E × ℝ => pin i z.1 z.2 ℓ)
  mp : ∀ i x (s t ℓ : ℝ), 0 < ℓ → 2 * pin i x s ℓ ≤
    pin i x (s+t) ℓ + pin i x (s-t) ℓ
  cert : Certificate (fun x => C.pressure (H x)) D e y (fun i => (V i).profit) B
    (pinPenalty (fun x => C.pressure (H x)) C.mass (fun i x => m i x) M c pin)

namespace Market

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {L' : Type*} [CompleteLattice L'] [Ranked L'] [CutOK L']
  {n : ℕ} (m : Market E L L' n)

def Y (i : Fin n) : Quad E := ⟨m.C.mass i • (m.m i).b⟩

lemma Y_val (i x) : m.Y i x = m.C.mass i * m.m i x := rfl

lemma Y_cross (i x y) : (m.Y i).cross x y = m.C.mass i * (m.m i).cross x y :=
  (mul_add ..).symm

lemma prepay_eq (i x p) :
    prepay m.C.mass m.Y i x p =
      ∑ j, if j < i then m.C.mass j * (m.m j x - p j) else 0 := by
  simp only [prepay,Y_val,mul_sub]

abbrev hor (x i) := piece m.C (m.H x) (m.hc x) i

def game : Game E n where
  m := m.C.mass
  hm := m.C.mass_nonneg
  Y := m.Y
  H i x := Uncap.book (m.hor x i)
  parity i x t := by rw [Uncap.parity,hor,m.means,m.C.rk_top_cell,Y_val]
  tails i x := Uncap.tails _
  W x := m.C.pressure (m.H x)
  B := m.B
  high x _ := Cond.high _ _ _ (m.support_pos x)
  low x p hp := by
    have l : (m.H x).profit (-(m.B*‖x‖^2)) =
        (m.H x).total - -(m.B*‖x‖^2)*rk (⊤ : L) := by
      rw [m.support_neg]; ring
    rw [Cond.low _ _ (m.hc x) _ l hp]
    simp only [m.means,Y_val]
  hB := m.hB
  upper x p := m.C.pressure_le_slices (m.H x) p (m.hc x)
  lower i x p := by
    refine le_trans (add_le_add (Eq.le ?_) le_rfl) (m.C.slice_le_pressure _ p (m.hc x) i)
    unfold prepay
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [Y_val,← m.means,mul_comm _ (p j)]
    · rfl
  step _ := Cond.step _ _
  K j x := Cond.gain m.C (m.H x) (m.C.cut j)
  kc _ _ := Cond.continuous ..
  k0 := by funext x p; exact Cond.first ..
  kend _ _ := Cond.last ..
  knext i x _ := Cond.next_gain _ _ (m.hc x) i
  kstep j _ := Cond.change_gain _ _ j
  D := m.D
  e := m.e
  M := m.M
  hM := m.hM
  c := m.c
  pin := m.pin
  pin_cont i := m.cont i _
  pin_mid i x s t := m.mp i x s t _
  P := pinPenalty _ _ _ _ _ _
  penalty _ _ _ _ _ := by rw [m.prepay_eq]; rfl
  y := m.y
  V i := Uncap.book (m.V i)
  vpar i t := by rw [Uncap.parity,m.totals,m.K.rk_top_cell,m.mass]
  budget i := Uncap.cap (m.V i)
  enough i g _ _ := Uncap.le_cap _ (m.fin i) g _
  cert := m.cert
