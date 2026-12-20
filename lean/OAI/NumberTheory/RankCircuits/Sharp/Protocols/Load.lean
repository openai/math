module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Cut
public import OAI.NumberTheory.RankCircuits.Sharp.Target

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

variable {K : Type} [Field K] [NumberField K] {N : Type}

/-- Height per unit tagged mass. -/
def load (K : Type) [Field K] [NumberField K] (D ℓ : ℝ) (m : ℕ) (w g : ℝ) :=
  w + m * (discFactor m * (rdLog K / 2) + D * log (2 / ℓ)) + D * g^6 / ℓ

theorem load_slack {D C ℓ w g : ℝ} {m : ℕ} (c : D ≤ C) (l : 0 < ℓ) (r : ℓ ≤ 1) (h : 1 ≤ g) :
    load K D ℓ m w g + (C-D) ≤ load K C ℓ m w g := by
  let z := m * log (2 / ℓ) + g^6 / ℓ
  have i : 1 ≤ z := by
    have a : 0 ≤ log (2/ℓ) := by lcash only [l,r]
    have b : 1 ≤ g^6/ℓ := by lcash only [l,r,h]
    cash only [a,b]
  have n : C-D ≤ (C-D)*z := by cash -zeta only [c,i]
  unfold load
  cash only [n]

@[scoped cash_rule rhs]
theorem disc (m) : 1 ≤ discFactor m ∧ discFactor m ≤ 4 := by
  unfold discFactor; split <;> norm_num

theorem dyad (m : ℕ) (h : 0 < m) :
    ∃ L : ℕ, (∃ k : ℕ, L = 2^k) ∧ m ≤ L ∧ L ≤ 2*m ∧
      (L:ℝ)^2 ≤ (m:ℝ)^2 * discFactor m := by
  by_cases p : ∃ k : ℕ, m = 2^k
  · exact ⟨m,p,le_rfl,by omega,by simp [discFactor,p]⟩
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near (show 1 ≤ m from h) (by decide : 1 < 2)
  have l : 2^(n+1) ≤ 2*m := by rw [pow_succ']; exact Nat.mul_le_mul_left _ lo
  refine ⟨_,⟨_,rfl⟩,hi.le,l,?_⟩
  rw [discFactor,ite_eq_right p]
  lcash only [l]

def paint (D : ℝ) := 100000000 * D

namespace Wing

variable (t : Wing) (x : Batch P K)

theorem height_cost :
    x.h = t.m * t.high.mu * (t.L * t.e x + (t.L/t.q)*t.cost x) := by
  rw [cost,h,show t.m * t.high.mu = t.q/t.a by rw [←payment]; lcash only]
  have a : 0 < t.a := by lcash only
  have q : 0 < t.q := by lcash only
  have l : 0 < (t.L:ℝ) := by lcash only
  field_simp; ring

theorem pricing :
    (t.L/t.q) * t.p = t.L^2 / (t.m:ℝ) := by
  rw [q_eq]
  lcash only

theorem pay {D g w ℓ : ℝ} (d : 1 ≤ D) (h : 1 ≤ g)
    (l : 0 < ℓ) (r : ℓ ≤ 1) (b : ℓ ≤ 16*t.high.ell)
    (dy : t.L^2 ≤ (t.m:ℝ)^2 * discFactor t.m)
    (e : t.e x ≤ (w+12*g+1)/t.L)
    (c : t.cost x ≤ t.p * (rdLog K/2) + D * (t.p * log (3/t.p) + (8*g)^6/t.L)) :
    x.h ≤ t.m * t.high.mu * load K (paint D) ℓ t.m w g := by
  rw [high_ell] at b
  have ep : ℓ ≤ 32*t.p := by cash only [b,t.p]
  have eq : ℓ ≤ 64*t.q := by rw [q_eq]; lcash only [ep]
  have lp : log (3/t.p) ≤ 10 * log (2/ℓ) := by lcash only [ep,l,r]
  have val : (t.L/t.q) * t.p ≤ t.m * discFactor t.m := by rw [pricing]; lcash only [dy]
  rw [t.height_cost]
  apply mul_le_mul_of_nonneg_left _ (by lcash only)
  apply (add_le_add ((le_div_iff₀' (by lcash only)).mp e)
    (mul_le_mul_of_nonneg_left c (by lcash only))).trans
  rw [load,mul_add D,mul_add (t.L/t.q),mul_add (t.L/t.q),mul_add (t.m:ℝ)]
  have rd : (t.L/t.q)*(t.p * (rdLog K/2)) ≤
      t.m * (discFactor t.m * (rdLog K/2)) := by
    rw [←mul_assoc,←mul_assoc (t.m:ℝ)]
    exact mul_le_mul_of_nonneg_right val (by lcash only)
  have lg : (t.L/t.q)*(D * (t.p * log (3/t.p))) ≤
      t.m * (paint D * log (2/ℓ)) := by
    unfold paint
    lcash only [val,lp,l,r,d]
  have tail : (t.L/t.q)*(D * ((8*g)^6/t.L)) + (12*g+1) ≤ paint D * g^6 / ℓ := by
    have m : (t.L/t.q)*(D * ((8*g)^6/t.L)) ≤ paint D * g^6 / ℓ / 2 := by
      unfold paint; lcash only [eq,h,d,l]
    have n : 13*g ≤ paint D * g^6 / ℓ / 2 := by unfold paint; lcash only [h,d,l,r]
    cash only [m,n,h]
  cash only [rd,lg,tail]

end Wing

/-- Fresh mask for payload. -/
structure Mask (ι : K →+* F) (D : ℝ) (b : Band) (ℓ : ℝ) (m : ℕ) (w g : ℝ)
    (x : Batch P K) : Prop where
  sealed : Sealed ι b m (w+12*g) x
  entropy :
    dimℚ K * (w + 12*g - rdLog K/2 - m*exp (-g)/10) - m*b.ell ≤ x.e
  height : x.h ≤ m * b.mu * load K D ℓ m w g

theorem Cut.mask [Laws P] {ι : K →+* F} {D : ℝ}
    (cut : Cut P ι D) (d : 1 ≤ D)
    (b : Band) (short : b.b ≤ (3/2)*b.a)
    (ℓ : ℝ) (l : 0 < ℓ) (r : ℓ ≤ 1) (be : ℓ ≤ 16*b.ell)
    {m : ℕ} (pos : 0 < m) {w g : ℝ} (wide : HR.rad K ≤ exp w) (h : 1 ≤ g) :
    ∃ x : Batch P K, Mask ι (paint D) b ℓ m w g x := by
  obtain ⟨L,dy,lo,hi,bnd⟩ := dyad m pos
  obtain ⟨t,n,rfl,rfl,rfl⟩ := Wing.make b short pos dy lo hi
  obtain ⟨x,f,e,c⟩ := cut t n (8*g) (by cash only [h]) (w+12*g)
    (by lcash only [wide,h])
  refine ⟨x,f,?_, t.pay x d h l r be bnd (entropy_bound f (by lcash only [wide,h])) c⟩
  have z : t.L * (4 * exp (-(8*g))) ≤ t.m * exp (-g)/10 := by lcash only [h]
  cash only [z,t.recover_e e]

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
