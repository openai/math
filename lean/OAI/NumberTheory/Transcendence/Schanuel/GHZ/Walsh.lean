module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalSystem.Basic

/-!
# Binary structure, controlled swap and Walsh involution

For template interpolation we work with registers coordinatized by
bits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Circuit Presentation

/-- A bit-string identification of a finite label set. -/
structure Config (X : Type) where
  n : ℕ
  encode : X ≃ (Fin n → Bool)

namespace Config

variable {X Y : Type} (c : Config X)

/-- Bitwise addition modulo two. -/
def xor (x y : X) : X :=
  c.encode.symm fun i => (c.encode x i) ^^ (c.encode y i)

@[simp]
theorem encode_xor (x y : X) :
    c.encode (c.xor x y) = fun i => (c.encode x i) ^^ (c.encode y i) :=
  c.encode.apply_symm_apply _

theorem xor_comm (x y : X) : c.xor x y = c.xor y x := by
  apply c.encode.injective
  ext i
  simp [Bool.xor_comm]

@[simp]
theorem xor_xor (x y : X) : c.xor x (c.xor x y) = y := by
  apply c.encode.injective
  ext i
  simp

/-- Add the first label onto the second. -/
def shear : X × X ≃ X × X :=
  let f (p : X × X) := (p.1, c.xor p.1 p.2)
  have h : Function.Involutive f := by rintro ⟨x,y⟩; simp [f]
  ⟨f, f, h, h⟩

@[simp]
theorem shear_pair (x y : X) : c.shear (x, y) = (x, c.xor x y) := rfl

@[simp] theorem symm_shear : c.shear.symm = c.shear := rfl

/-- The character table. -/
def phase (x y : X) : ℂ :=
  ∏ i, if c.encode x i && c.encode y i then -1 else 1

theorem phase_comm (x y : X) : c.phase x y = c.phase y x := by
  simp_rw [phase, Bool.and_comm]

@[simp]
theorem phase_xor (x y z : X) : c.phase (c.xor x y) z = c.phase x z * c.phase y z := by
  rw [phase, phase, phase, ← Finset.prod_mul_distrib, encode_xor]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (show ∀ a b c : Bool, (if ((a ^^ b) && c) then (-1 : ℂ) else 1) =
    (if a && c then -1 else 1) * (if b && c then -1 else 1) from by
    rintro (_|_) (_|_) (_|_) <;> simp) _ _ _

@[simp]
theorem phase_xor' (x y z : X) : c.phase x (c.xor y z) = c.phase x y * c.phase x z := by
  rw [c.phase_comm x (c.xor y z), c.phase_comm x y, c.phase_comm x z, phase_xor]

@[simp]
theorem phase_mul_self (x y : X) : c.phase x y * c.phase x y = 1 := by
  rw [phase, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  split <;> simp

theorem phase_sign (x y : X) : c.phase x y = 1 ∨ c.phase x y = -1 :=
  (sq_eq_one_iff).mp <| by rw [pow_two, phase_mul_self]

theorem phase_ne (x y : X) : c.phase x y ≠ 0 := by
  rcases c.phase_sign x y with h|h <;> rw [h] <;> simp

variable [Fintype X]

omit [Fintype X] in
private theorem phase_single (x : X) (i : Fin c.n) :
    c.phase x (c.encode.symm fun j => i == j) =
      if c.encode x i then -1 else 1 := by
  rw [phase, c.encode.apply_symm_apply]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp

theorem autocorrelation [DecidableEq X] (x y : X) :
    ∑ z, c.phase x z * c.phase y z = if x = y then (Fintype.card X : ℂ) else 0 := by
  split
  · rename_i h
    simp [h]
  · rename_i h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (c.encode.injective.ne h)
    let a := c.encode.symm fun j => i == j
    have ha : c.phase x a * c.phase y a = -1 := by
      rw [phase_single, phase_single]
      revert hi
      cases c.encode x i <;> cases c.encode y i <;> simp
    let f (z : X) := c.phase x z * c.phase y z
    have hh : ∑ z, f z = -∑ z, f z := by
      conv_lhs =>
        rw [← Equiv.sum_comp ((show Function.Involutive (c.xor a) from c.xor_xor a).toPerm) f]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      change f (c.xor a z) = _
      unfold f
      rw [phase_xor', phase_xor', mul_mul_mul_comm, ha, neg_one_mul]
    exact neg_eq_self.mp hh.symm

open Matrix

/-- The normalized Walsh matrix. -/
def walsh : Matrix X X ℂ :=
  Matrix.of fun x y => c.phase x y / Real.sqrt (Fintype.card X)

theorem walsh_apply (x y : X) :
    c.walsh x y = c.phase x y / Real.sqrt (Fintype.card X) := rfl

@[simp]
theorem conjTranspose_walsh : c.walshᴴ = c.walsh := by
  ext x y
  rw [conjTranspose_apply, walsh_apply, walsh_apply, c.phase_comm x]
  rcases c.phase_sign y x with h|h <;> simp [h]

variable [DecidableEq X]

@[simp]
theorem walsh_mul : c.walsh * c.walsh = 1 := by
  ext x y
  rw [mul_apply, one_apply]
  simp_rw [walsh_apply]
  have e : (Real.sqrt (Fintype.card X) : ℂ) * Real.sqrt (Fintype.card X) =
      Fintype.card X := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
  have : Nonempty X := ⟨x⟩
  simp_rw [div_mul_div_comm, e, show ∀ z, c.phase z y = c.phase y z from fun z => c.phase_comm z y]
  rw [← Finset.sum_div, autocorrelation]
  split <;> simp

open scoped Matrix.Norms.L2Operator

theorem walsh_norm_le : ‖c.walsh‖ ≤ 1 := by
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow]
  rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, conjTranspose_walsh, walsh_mul]
  exact Matrix.l2_opNorm_one_le

end Config

variable {ι : Type}

/-- Walsh gate on a register coordinatized by bits. -/
def wing {w : ThermalScale ι} (X : ThermalReg w) (c : ∀ i, Config (X i)) : X ⇝ X :=
  let tight : MatrixIso.Tight w.U w.temp (X:=X.toFrame) (Y:=X.toFrame) (fun i => (c i).walsh) :=
    MatrixIso.Tight.of_norm_le (fun i => (w.temp_pos i).le)
      (.of_forall fun i => (c i).walsh_norm_le)
  ⟨_, _, .tight (fun i => (c i).walsh_mul) (fun i => (c i).walsh_mul) tight tight⟩

section
variable {w : ThermalScale ι} (X : ThermalReg w) (c : ∀ i, Config (X i))

@[simp]
theorem mat_wing (i : ι) : (wing X c).mat i = (c i).walsh := rfl

theorem invG_wing : invG (wing X c) = wing X c := rfl

end

namespace Config

/-- Standard bit string encoding. -/
def bits (n : ℕ) : Config (Fin n → Bool) := ⟨n, .refl _⟩

variable {X Y : Type} (c : Config X) (d : Config Y)

/-- Concatenate bit strings. -/
@[implicit_reducible] def prod : Config (X × Y) :=
  ⟨c.n + d.n, (c.encode.prodCongr d.encode).trans (Fin.appendEquiv ..)⟩

theorem encode_prod (p : X × Y) :
    (c.prod d).encode p = Fin.append (c.encode p.1) (d.encode p.2) := rfl

@[simp]
theorem phase_prod (p q : X × Y) :
    (c.prod d).phase p q = c.phase p.1 q.1 * d.phase p.2 q.2 := by
  unfold phase
  change (∏ i, if Fin.append (c.encode p.1) (d.encode p.2) i &&
    Fin.append (c.encode q.1) (d.encode q.2) i then (-1 : ℂ) else 1) = _
  rw [Fin.prod_univ_add]
  simp

variable [Fintype X] [Fintype Y]

open scoped Kronecker in
@[simp]
theorem walsh_prod : (c.prod d).walsh = c.walsh ⊗ₖ d.walsh := by
  ext p q
  rw [Matrix.kroneckerMap_apply, walsh_apply, walsh_apply, walsh_apply, phase_prod,
    Fintype.card_prod, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Complex.ofReal_mul, div_mul_div_comm]

theorem walsh_bits (x y : X) :
    (bits c.n).walsh (c.encode x) (c.encode y) = c.walsh x y := by
  rw [walsh_apply, walsh_apply, Fintype.card_congr c.encode]; rfl

theorem card_eq : Fintype.card X = 2 ^ c.n := by
  rw [Fintype.card_congr c.encode]
  simp

theorem nonempty (h : ∃ n : ℕ, Fintype.card X = 2 ^ n) : Nonempty (Config X) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨⟨n, Fintype.equivOfCardEq (by simp [hn])⟩⟩

end Config

end GHZ

theorem Presentation.Reg.Dyadic.nonempty_config {ι : Type} {X : Presentation.Reg ι}
    (h : X.Dyadic) (i : ι) : Nonempty (GHZ.Config (X i)) :=
  GHZ.Config.nonempty (h i)

/-! Another binary-register specification used in the engine. -/

open Circuit Presentation

/-- A template can control a unitary action on a wire. -/
def ThermalSystem.UnitCtrl {ι : Type} {w : ThermalScale ι} (E : ThermalSystem w) : Prop :=
  ∀ {X Y : ThermalReg w} (_hX : X.Warm) (_hY : Y.Warm)
    {a b c : ℝ} (_ha : a ≤ b) (_hb : b ≤ c)
    (g : X ◇ Y ⇝ X ◇ Y),
    (∀ i, (g.mat i).conjTranspose * g.mat i = 1) →
    (∀ i (p q : X i × Y i), p.1 ≠ q.1 → g.mat i p q = 0) →
    run g (E.ghz X a c ⊠ E.ghz Y b b) = E.ghz X a c ⊠ E.ghz Y b b
