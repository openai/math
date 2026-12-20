module
public import OAI.NumberTheory.RankCircuits.Grid.SPD
public import OAI.NumberTheory.RankCircuits.SPD.Binary
public import OAI.NumberTheory.RankCircuits.Igneous.Numbers

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA Igneous

abbrev Legs := fixed (Fin 2)
abbrev Turns := HGL Legs ℝ
abbrev Clocks := ℝˢ ×ᵢ ℝˢ

lemma legs_cases (i : Legs) : i = 0 ∨ i = 1 := by standardize; omega

@[internal] def shape (c : Clocks) (z : ℝˢ) : HSPD Legs := ★(SPD.hv c.1 c.2 z)

@[internal] def slide (c : Clocks) (t : ℝˢ) : Clocks :=
  ipair (t + ifst c) (t + isnd c)

@[internal] def tick (c : Clocks) (i : Legs) : ℝˢ := ★(![c.1,c.2] i)

@[simp] lemma tick_h (c : Clocks) : tick c 0 = ifst c := by standardize; rfl
@[simp] lemma tick_v (c : Clocks) : tick c 1 = isnd c := by standardize; rfl

lemma shape_slide (c : Clocks) (t z : ℝˢ) :
    shape (slide c t) z = pscale (shape c z) t := by
  standardize
  exact (SPD.scale_hv ..).symm

@[internal] def Room (c : Clocks) (z : ℝˢ) : Prop :=
  (|ifst c| ≤ clockCap ∧ |isnd c| ≤ clockCap) ∧ |z| ≤ expU 4095

lemma Room.bound {c z} (h : Room c z) (i) : |tick c i| ≤ clockCap := by
  rcases legs_cases i with rfl|rfl
  · rw [tick_h]; exact h.1.1
  · rw [tick_v]; exact h.1.2

open Matrix

inductive Step
| main (L : GL (Fin 2) ℝ)
| localize
| returnMain

abbrev Foot := fixed Step

@[internal] def via (L : Turns) : Foot := ★(Step.main L)
@[internal] def outwards : Foot := std .localize
@[internal] def inwards : Foot := std .returnMain

lemma foot_cases (f : Foot) :
    (∃ L, f = via L) ∨ f = outwards ∨ f = inwards := by
  standardize
  cases f with
  | main L => exact .inl ⟨L, rfl⟩
  | localize => exact .inr (.inl rfl)
  | returnMain => exact .inr (.inr rfl)

def Step.src : Step → Bool
| .returnMain => true
| _ => false

def Step.dst : Step → Bool
| .localize => true
| _ => false

def Step.turn : Step → GL (Fin 2) ℝ
| .main L => L
| _ => 1

@[internal] def src (f : Foot) : Hy Bool := ★(f.src)
@[internal] def dst (f : Foot) : Hy Bool := ★(f.dst)
@[internal] def turn (f : Foot) : Turns := ★(f.turn)
@[simp] lemma src_via (L) : src (via L) = std false := by standardize; rfl
@[simp] lemma src_outwards : src outwards = std false := by standardize; rfl
@[simp] lemma src_inwards : src inwards = std true := by standardize; rfl

@[simp] lemma dst_via (L) : dst (via L) = std false := by standardize; rfl
@[simp] lemma dst_outwards : dst outwards = std true := by standardize; rfl
@[simp] lemma dst_inwards : dst inwards = std false := by standardize; rfl

@[simp] lemma turn_via (L) : turn (via L) = L := by standardize; rfl
@[simp] lemma turn_outwards : turn outwards = 1 := by standardize; rfl
@[simp] lemma turn_inwards : turn inwards = 1 := by standardize; rfl

/-- Condition for the (sheared) comparison. -/
@[internal] def Fits (f : Foot) (c : Clocks) (z : ℝˢ) (d : Clocks) (w : ℝˢ) : Prop :=
  hdet (hm (turn f)) = 1 ∧ ppull (shape c z) (turn f) = shape d w

lemma shape_inj {c z d w} : shape c z = shape d w ↔ c = d ∧ z = w := by
  standardize
  constructor
  · intro h
    have a := congrArg SPD.logH h
    have b := congrArg SPD.logV h
    have t := congrArg SPD.theta h
    simp only [SPD.logH_hv, SPD.logV_hv, SPD.theta_hv] at a b t
    exact ⟨Prod.ext a b, t⟩
  · rintro ⟨rfl,rfl⟩; rfl

@[simp] lemma fits_via {L c z d w} :
    Fits (via L) c z d w ↔ hdet (hm L) = 1 ∧ ppull (shape c z) L = shape d w := by
  simp [Fits]

lemma fits_one {f c z d w} (h : turn f = 1) :
    Fits f c z d w ↔ c = d ∧ z = w := by
  rw [Fits, h, ← shape_inj]
  standardize
  simp

@[simp] lemma fits_outwards {c z d w} :
    Fits outwards c z d w ↔ c = d ∧ z = w := fits_one turn_outwards
@[simp] lemma fits_inwards {c z d w} :
    Fits inwards c z d w ↔ c = d ∧ z = w := fits_one turn_inwards

variable {f : Foot} {c d : Clocks} {z w : ℝˢ}

lemma Fits.slide (h : Fits f c z d w) (t) :
    Fits f (slide c t) z (slide d t) w := by
  refine ⟨h.1, ?_⟩
  rw [shape_slide, shape_slide, ← h.2]
  standardize
  exact SPD.pull_scale ..

lemma Fits.sum_eq (h : Fits f c z d w) :
    ifst c + isnd c = ifst d + isnd d := by
  standardize with h
  have e := congrArg SPD.logdet h.2
  simpa [SPD.logdet_pull, SPD.logdet_hv, h.1] using e

lemma Fits.back {L} (h : Fits (via L) c z d w) :
    Fits (via L⁻¹) d w c z := by
  rw [fits_via] at h ⊢
  standardize with h
  refine ⟨by simp [h.1], ?_⟩
  rw [← h.2, SPD.pull_inv_cancel]

/-- Maneuver for clock shift (t,-t). -/
@[internal] def tiltTurn (t : ℝˢ) : Turns :=
  ★((SPD.diagE ((1/2 : ℝ) • ![t,-t])).gl)

lemma fits_tilt (c : Clocks) (t) :
    Fits (via (tiltTurn t)) c 0 (ipair (ifst c + t) (isnd c - t)) 0 := by
  rw [fits_via]
  standardize
  constructor
  · simp [SPD.mat_diagE, Fin.prod_univ_two, ← Real.exp_add]
  · rw [SPD.hv_zero, SPD.hv_zero]
    have h := SPD.flat_shift 1 ![t,-t] ![c.1,c.2]
    rw [mul_one, SPD.flat_one, SPD.flat] at h
    rw [h]; congr 1
    ext i; fin_cases i <;> simp <;> ring

@[internal] def shearAmount (u z : ℝˢ) : ℤˢ :=
  hfloor (z * (shearBase * hsqrt u))

@[simp] lemma shearAmount_zero (u) : shearAmount u 0 = 0 := by
  standardize; simp

lemma shearAmount_exact (k : ℤˢ) {u} (hu : 0 < u) :
    shearAmount u ((k:ℝˢ) / (shearBase * hsqrt u)) = k := by
  have h : 0 < shearBase := by trop
  standardize with hu h
  rw [div_mul_cancel₀ _ (by positivity), Int.floor_intCast]

end OAI.NumberTheory.RankCircuits.Crystal.Deck
