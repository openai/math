module

public import OAI.NumberTheory.Langlands.Tensor.Branching.Deck.Error
public import OAI.NumberTheory.Langlands.Tensor.Branching.TwistBounds
public import OAI.NumberTheory.Langlands.Tensor.GaugeAPI
import OAI.NumberTheory.Langlands.Tensor.Branching.Packet

/-!
# The envelope gauge

Read asymptotic prices via affine estimates with arbitrary nonnegative penalty
coefficient. This avoids sequences and uniformity issues with short subdecks.
Use separation via power stabilization rather than rounding lengths.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Branching

open Classical Finset

/-- Geometry of a folding problem. -/
structure Atlas (X : Type) where
  J : Type
  [existsChart : Nonempty J]
  I : J → Type
  [finite : ∀ j, Fintype (I j)]
  [existsIndex : ∀ j, Nonempty (I j)]
  Y : J → Type
  f : ∀ j, Fold (I j) X (Y j)
  radius : X → ℝ

attribute [instance] Atlas.existsChart Atlas.finite Atlas.existsIndex

variable {X K : Type} [Field K]

/-- A family of prices used in the envelope. -/
structure Reservoir (a : Atlas X) (τ : Tariff K) where
  admits : ∀ j, Price (a.Y j) K → Prop
  exists_price : ∀ j, ∃ q, admits j q
  law : ∀ {j q}, admits j q → q.Law τ
  na : τ.side = 0
  bound : ∀ {j q}, admits j q → ∀ i x,
    q.gap τ (a.f j).origin ((a.f j).atSite i x) ≤ a.radius x

namespace Reservoir

variable {a : Atlas X} {τ : Tariff K}
  (s : Reservoir a τ)

/-- An admissible rate. -/
def Rate (z : Test X K) (r : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (j) (d : Deck (a.I j)) q, s.admits j q →
    q (d.twist (a.f j) z) ≤ ↑(d.mass*r + C*d.err)

def env : Price X K :=
  fun z => sInf {b | ∃ r, s.Rate z r ∧ b = (↑r : WithBot ℝ)}

include s in
theorem radius_nonneg (x : X) : 0 ≤ a.radius x := by
  obtain ⟨j⟩ := a.existsChart
  obtain ⟨q,hq⟩ := s.exists_price j
  obtain ⟨i⟩ := a.existsIndex j
  exact ((s.law hq).gap_nonneg ..).trans (s.bound hq i x)

theorem Rate.mono {s : Reservoir a τ} {z : Test X K} {r t : ℝ}
    (hr : s.Rate z r) (h : r ≤ t) : s.Rate z t := by
  obtain ⟨C,hC,h'⟩ := hr
  exact ⟨C,hC,fun j d q hq => (h' j d q hq).trans <|
    WithBot.coe_le_coe.mpr (by gcongr; exact d.mass_nonneg)⟩

private theorem log_nonneg (n : ℕ) : 0 ≤ Real.log n := by
  cases n with
  | zero => simp
  | succ n => exact Real.log_nonneg (by simp)

/-- Uniform bound; also used to bound gaps for compactness. -/
theorem rate_mk {α : Type} [Finite α] (A : Format X α) (t : α → K)
    (r : ℝ) (h : τ.vec t ≤ ↑r) :
    s.Rate (Test.mk A t)
      (r + ∑ x ∈ A.support, a.radius x * Real.log (Nat.card (A.Key x))) := by
  refine ⟨0, le_rfl, fun j d q hq => ?_⟩
  refine (d.twist_bound (a.f j) (s.law hq) s.na (a.f j).origin A t).trans ?_
  rw [(s.law hq).gap_self, zero_mul, zero_add, zero_mul,add_zero,Deck.mass,mul_add,
    WithBot.coe_add,←nsmul_eq_mul,WithBot.coe_nsmul]
  apply add_le_add (nsmul_le_nsmul_right h _)
  rw [WithBot.coe_le_coe, ←nsmul_eq_mul,←card_univ,←sum_const]
  exact sum_le_sum fun _ _ => sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_right (s.bound hq _ x) (log_nonneg _)

theorem exists_rate (z : Test X K) : ∃ r, s.Rate z r := by
  induction z using Test.ind with | _ A t =>
  refine ⟨_, s.rate_mk A t ((τ.vec t).unbotD 0) ?_⟩
  cases τ.vec t <;> simp

theorem Rate.env_le {s : Reservoir a τ} {z : Test X K} {r : ℝ}
    (hr : s.Rate z r) : s.env z ≤ ↑r :=
  csInf_le (OrderBot.bddBelow _) ⟨r,hr,rfl⟩

theorem rate_of_lt {z : Test X K} {r : ℝ}
    (h : s.env z < ↑r) : s.Rate z r := by
  obtain ⟨t,ht⟩ := s.exists_rate z
  obtain ⟨_,⟨t',ht',rfl⟩,hlt⟩ := exists_lt_of_csInf_lt (by exact ⟨_,t,ht,rfl⟩) h
  exact ht'.mono (WithBot.coe_le_coe.mp hlt.le)

theorem le_of_all {x y : WithBot ℝ} (h : ∀ r : ℝ, y < ↑r → x ≤ ↑r) : x ≤ y := by
  by_contra! he
  obtain ⟨z,hz,k⟩ := exists_between he
  cases z with
  | bot => exact (not_lt_bot hz)
  | coe z => exact k.not_ge (h z hz)

theorem le_add_real {x y : WithBot ℝ} {c : ℝ}
    (h : ∀ r : ℝ, y < ↑r → x ≤ ↑(r+c)) : x ≤ y + ↑c := by
  refine le_of_all (fun r hr => ?_)
  have k : y < ↑(r-c) :=
    (WithBot.add_lt_add_iff_right (z := (↑c : WithBot ℝ)) (by simp)).mp
      (by rwa [←WithBot.coe_add, sub_add_cancel])
  simpa only [sub_add_cancel] using h _ k

theorem le_add {x y z : WithBot ℝ}
    (h : ∀ r t : ℝ, y < ↑r → z < ↑t → x ≤ ↑(r+t)) : x ≤ y + z := by
  have hy (t : ℝ) (ht : z < ↑t) : x ≤ y + ↑t := le_add_real (fun r hr => h r t hr ht)
  cases y with
  | bot =>
    simp only [WithBot.bot_add]
    obtain ⟨t,ht⟩ := exists_gt z
    cases t with
    | bot => exact (not_lt_bot ht).elim
    | coe t => simpa using hy _ ht
  | coe y =>
    rw [add_comm]
    refine le_add_real (fun t ht => ?_)
    rw [add_comm,WithBot.coe_add]
    exact hy _ ht

theorem subadd : s.env.Subadd := by
  intro u v
  refine le_add (fun r t hr ht => Rate.env_le ?_)
  obtain ⟨C,hC,h⟩ := s.rate_of_lt hr
  obtain ⟨D,hD,k⟩ := s.rate_of_lt ht
  refine ⟨C+D, add_nonneg hC hD, fun j d q hq => ?_⟩
  refine (d.twist_subadd _ (s.law hq).toWeakLaw u v).trans ?_
  refine (add_le_add (h j d q hq) (k j d q hq)).trans ?_
  rw [←WithBot.coe_add, WithBot.coe_le_coe]
  exact le_of_eq (by ring)

theorem matrix : s.env.MatrixLaw τ where
  matrix x M := by
    intro _ _ A u
    refine le_add (fun r t hr ht => Rate.env_le ?_)
    obtain ⟨C,hC,h⟩ := s.rate_of_lt hr
    refine ⟨C,hC,fun j d q hq => ?_⟩
    refine (d.twist_matrix _ (s.law hq).toMatrixLaw x M A u).trans ?_
    refine (add_le_add (h j d q hq) (nsmul_le_nsmul_right ht.le _)).trans ?_
    rw [←WithBot.coe_nsmul,←WithBot.coe_add, WithBot.coe_le_coe,
      nsmul_eq_mul,Deck.mass]
    exact le_of_eq (by ring)

private theorem one (j) (d : Deck (a.I j)) (q) (hq : s.admits j q) :
    q (d.twist (a.f j) 1) = 0 := by
  rw [d.twist_one]
  change q.eval _ _ = _
  rw [(s.law hq).single, τ.vec_eq,s.na,
    soft_const le_rfl,τ.charge_one,zero_mul,WithBot.coe_zero,add_zero]

private def flatDeck {ι : Type} (i : ι) (n : ℕ) : Deck ι where
  P := Fin n
  B := Unit
  Letter := Unit
  length := n
  bundle _ := ()
  slot := id
  sep _ _ _ h := h
  index _ := i
  perm _ := Equiv.refl _
  perm_slot _ _ := rfl
  perm_bundle _ _ _ := Iff.rfl
  perm_index _ _ := rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem env_one : s.env 1 = 0 := by
  apply le_antisymm
  · exact Rate.env_le (r:=0) ⟨0,le_rfl,fun j d q hq => by rw [s.one j d q hq]; simp⟩
  · refine le_of_all (fun r hr => ?_)
    rw [←WithBot.coe_zero,WithBot.coe_le_coe]
    by_contra! hn
    obtain ⟨C,-,h⟩ := s.rate_of_lt hr
    obtain ⟨j⟩ := a.existsChart
    obtain ⟨q,hq⟩ := s.exists_price j
    obtain ⟨i⟩ := a.existsIndex j
    obtain ⟨n,he⟩ := (smallLog (C*Fintype.card (a.I j)) (-r) (neg_pos.mpr hn)).exists
    have k := h j (flatDeck i n) q hq
    rw [s.one _ _ _ hq,←WithBot.coe_zero,WithBot.coe_le_coe] at k
    have em : (flatDeck i n).mass = n := by
      change (Fintype.card (Fin n):ℝ) = _; simp
    rw [em] at k
    simp [Deck.err,flatDeck] at k
    linarith

end Reservoir
end OAI.NumberTheory.Langlands.Tensor.Branching
