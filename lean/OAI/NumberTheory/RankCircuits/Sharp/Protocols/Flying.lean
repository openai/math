module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Shift
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Wings

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

namespace Wing
variable (t : Wing) (K : Type) [Field K] [NumberField K] (N : Type) [Fintype N]

/-- Unit per nat over the lane set. -/
def eu := 1 / (lanes N * dimℚ K * t.L)

/-- Height unit over the lane set. -/
def hu := t.a / (lanes N * t.L)

/-- Target entropy in working units at log-width w. -/
def fuel (w : ℝ) := (w - rdLog K / 2 - t.m * t.b.ell / dimℚ K) / t.L

variable {K}

/-- Scaled entropy. -/
def e (x : Batch P K) := x.e / (dimℚ K * t.L)

/-- Scaled height. -/
def h (x : Batch P K) := t.a * x.h / t.L

/-- Scaled excess. -/
def cost (x : Batch P K) := t.h x - t.q * t.e x

def deficit (w : ℝ) (x : Batch P K) := t.fuel K w - t.e x

def pair (w : ℝ) (x : Batch P K) : LP.Pair :=
  ⟨t.cost x,t.deficit w x⟩

abbrev Fly (ι : K →+* F) := Sealed (P := P) ι t.high t.m

variable (P) in
def lot (ι : K →+* F) (w : ℝ) : Set LP.Pair :=
  { r | ∃ x : Batch P K, t.Fly ι w x ∧ t.pair w x = r }


theorem fuel_sub (v w : ℝ) :
    t.fuel K v - t.fuel K w = (v - w) / t.L := by unfold fuel; ring

theorem fuel_bounds (w : ℝ) :
    w/t.L - rdLog K / 2 - 1 ≤ t.fuel K w ∧ t.fuel K w ≤ w/t.L := by
  have l : t.b.ell ≤ 1 := by unfold Band.ell; lcash only [span t]
  have e : t.fuel K w = w/t.L - rdLog K/2/t.L - (t.m * t.b.ell / dimℚ K)/t.L := by
    unfold fuel; ring
  have i : rdLog K/2/t.L ≤ rdLog K/2 := by lcash only
  have j : (t.m * t.b.ell / dimℚ K)/t.L ≤ 1 := by lcash only [l]
  constructor <;> lcash only [i,j,e]

theorem fuel_upper (w : ℝ) :
    t.fuel K w ≤ (w - rdLog K / 2) / t.L :=
  div_le_div_of_nonneg_right (sub_le_self _ (by lcash)) (by positivity)

theorem fuel_gap (w : ℝ) :
    (w - rdLog K / 2) / t.L ≤ t.fuel K w + t.b.ell := by
  unfold fuel
  rw [sub_div (w - _)]
  lcash only [show t.m * t.b.ell / dimℚ K / t.L ≤ t.b.ell by lcash]

theorem cost_eq (x : Batch P K) :
    t.cost x = t.a * x.excess t.high t.m / t.L := by
  rw [cost,e,h,←t.payment,Batch.excess]
  ring

theorem copy {x y : Batch P K} (c : x.Copy y) :
    t.e y = t.e x ∧ t.h y ≤ t.h x ∧ t.cost y ≤ t.cost x := by
  have e : t.e y = t.e x := by rw [Wing.e,Wing.e,c.e]
  have h : t.h y ≤ t.h x := by
    rw [Wing.h,Wing.h]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left c.h (by lcash)) (by positivity)
  exact ⟨e,h,sub_le_sub h (by rw [e])⟩

theorem units : t.hu N / t.a = t.eu K N * dimℚ K := by
  unfold eu hu
  have p : 0 < t.a := by lcash
  have d : 0 < dimℚ K := by lcash
  field_simp

variable [Nonempty N]

theorem per_lane :
    (t.eu K N * lanes N = 1 / (dimℚ K * t.L)) ∧
    (t.hu N * lanes N = t.a / t.L) := by unfold eu hu; constructor <;> field_simp

theorem eu_pos : 0 < t.eu K N := by unfold eu; lcash
theorem hu_pos : 0 < t.hu N := by unfold hu; lcash

variable {N}

theorem energy (x : Batch.On P K N) :
    t.eu K N * x.desk.e = t.e x.batch := by
  rw [←lanes_e,←mul_assoc,(t.per_lane N).1,e]; ring

theorem height (x : Batch.On P K N) :
    t.hu N * x.desk.ht = t.h x.batch := by
  rw [←lanes_h,←mul_assoc,(t.per_lane (K := K) N).2,h]; ring

variable {t} {ι : K →+* F} {v w : ℝ}

theorem cash_out [Spectrum.WAPI] [IsGalois ℚ K]
    {x : Desk P α} {X : α → N → 𝓞 K}
    (m : Mark ι t.high t.m x X) (c : Cubic w X) (r : Reveal x X)
    {ε : ℝ} (p : 0 < ε) :
    ∃ y : Batch P K, t.Fly ι w y ∧ t.e y = t.eu K N * x.H X ∧
      t.h y ≤ t.hu N * r.r + ε := by
  obtain ⟨y,h,e,c⟩ := m.batch c r (div_pos p (t.hu_pos N))
  refine ⟨y,h,?_,?_⟩
  · rw [Wing.e,←e,←mul_assoc,(t.per_lane N).1]; ring
  · have b := mul_le_mul_of_nonneg_left c (t.hu_pos N).le
    rw [←mul_assoc,(t.per_lane (K := K) N).2,mul_add,mul_div_cancel₀ _ (t.hu_pos N).ne'] at b
    rwa [Wing.h,mul_div_right_comm]

variable [Laws P] [IsGalois ℚ K] [Harvest P] {x : Batch P K}

theorem Fly.nonneg (h : t.Fly ι w x) : 0 ≤ t.cost x := by
  rw [cost_eq]
  exact div_nonneg (mul_nonneg (by lcash) h.harvest) (by positivity)


theorem Fly.descend [Spectrum.WAPI] (h : t.Fly ι w x)
    (le : v ≤ w) (big : 4 * HR.rad K ≤ exp v) :
    ∃ y : Batch P K, t.Fly ι v y ∧ t.cost y ≤ t.cost x ∧
      t.deficit v y ≤ t.deficit w x + (4 * HR.rad K / exp v + 3 * exp (v-w))/t.L := by
  obtain ⟨y,i,c,e⟩ := Sealed.descend h le big
  refine ⟨y,i,?_,?_⟩
  · rw [cost_eq,cost_eq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left c (by lcash)) (by positivity)
  · generalize 4 * HR.rad K / exp v + 3 * exp (v-w) = l at *
    have g : t.e x ≤ t.e y + ((w-v) + l)/t.L := by
      have q := div_le_div_of_nonneg_right e (show 0 ≤ dimℚ K * t.L by positivity)
      rw [add_div,mul_div_mul_left _ _ (by lcash)] at q
      exact q
    unfold deficit
    cash only [g,t.fuel_sub (K := K) w v]

end Wing

attribute [scoped cash_rule rhs] Wing.eu_pos Wing.hu_pos

/-- Working region for the LP on a kite. -/
def Kite.region (t : Kite) (P : Setup F S) {K : Type} [Field K] [NumberField K]
    (ι : K →+* F) : LP.Region :=
  fun u => (t.wing u).lot P ι

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
