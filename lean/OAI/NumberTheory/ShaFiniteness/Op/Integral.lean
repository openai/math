module
public import OAI.NumberTheory.ShaFiniteness.Op.Support
public import OAI.NumberTheory.RankCircuits.Place.Basic

/-! # Integrality of operators -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.ShaFiniteness.Op
open OAI.NumberTheory.RankCircuits NSA Growth

variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
variable {A B : Op S K G}

variable {p : Nat.Primes} {v : FinEmb K p}

/-- Entries are 0 or appear in the other operator. -/
@[internal] def From {S' : NSA.Obj.{0}} {G' : Type} (A : Op S K G) (B : Op S' K G') : Prop :=
  ∀ i j g, A.coeff i j g = 0 ∨ ∃ i' j' g', A.coeff i j g = B.coeff i' j' g'

theorem piece_from (A : Op S K G) (g : G) : (A.piece g).From A := by
  intro i j h; rw [coeff_piece]; split
  · exact Or.inr ⟨_, _, _, rfl⟩
  · exact Or.inl rfl

theorem From.integral {S' : NSA.Obj.{0}} {G' : Type} {C : Op S' K G'}
    (h : A.From C) (k : C.Integral) : A.Integral := by
  standardize with h k
  intro i j g
  rcases h i j g with e|⟨_,_,_,e⟩ <;> rw [e]
  · exact isIntegral_zero
  · exact k ..

theorem From.integralAt {S' : NSA.Obj.{0}} {G' : Type} {C : Op S' K G'}
    (h : A.From C) (k : C.IntegralAt v) : A.IntegralAt v := by
  standardize with h k
  intro i j g
  rcases h i j g with e|⟨_,_,_,e⟩ <;> rw [e]
  · simp
  · exact k ..

@[internal] def Binary (A : Op S K G) : Prop := ∀ i j g, A.coeff i j g = 0 ∨ A.coeff i j g = 1

theorem binary_zero : (0 : Op S K G).Binary := fun _ _ _ => .inl (coeff_zero ..)
theorem binary_one : (1 : Op S K G).Binary :=
  fun _ _ _ => by rw [coeff_one]; split <;> simp
theorem binary_mask (f : IPred S) : (mask f : Op S K G).Binary :=
  fun _ _ _ => by rw [coeff_mask]; split <;> simp
theorem binary_gate (g : G) : (gate g : Op S K G).Binary :=
  fun _ _ _ => by rw [coeff_gate]; split <;> simp

private theorem mul_mem_aux {I : Type} [Fintype I] (R : Subring K)
    (A B : Matrix I I (MonoidAlgebra K G))
    (h : ∀ i j g, (A i j).coeff g ∈ R) (k : ∀ i j g, (B i j).coeff g ∈ R) :
    ∀ i j g, ((A * B) i j).coeff g ∈ R := by
  intro i j g
  rw [Matrix.mul_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine sum_mem fun l _ => ?_
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  exact sum_mem fun _ _ => mul_mem (h ..) (k ..)

theorem Binary.integral (h : A.Binary) : A.Integral := by
  unfold Binary at h
  standardize with h
  intro i j g
  rcases h i j g with e|e <;> rw [e]
  · exact isIntegral_zero
  · exact isIntegral_one

@[simp] theorem integral_zero : (0 : Op S K G).Integral := binary_zero.integral
@[simp] theorem integral_one : (1 : Op S K G).Integral := binary_one.integral
@[simp] theorem integral_mask (f : IPred S) : (mask f : Op S K G).Integral :=
  (binary_mask f).integral
@[simp] theorem integral_gate (g : G) : (gate g : Op S K G).Integral := (binary_gate g).integral

theorem Integral.add (h : A.Integral) (k : B.Integral) : (A+B).Integral := by
  standardize with h k; exact fun i j g => (h i j g).add (k i j g)

theorem Integral.neg (h : A.Integral) : (-A).Integral := by
  standardize with h; exact fun i j g => (h i j g).neg

theorem Integral.sub (h : A.Integral) (k : B.Integral) : (A-B).Integral :=
  sub_eq_add_neg A B ▸ h.add k.neg

theorem Integral.mul (h : A.Integral) (k : B.Integral) : (A*B).Integral := by
  standardize with h k
  exact mul_mem_aux (integralClosure ℤ K).toSubring A B h k

theorem Integral.integralAt (h : A.Integral) (v : FinEmb K p) : A.IntegralAt v := by
  standardize with h
  exact fun i j g => finEmb_norm_le_one v ⟨_, h i j g⟩

@[simp] theorem integralAt_zero : (0 : Op S K G).IntegralAt v := integral_zero.integralAt v
@[simp] theorem integralAt_one : (1 : Op S K G).IntegralAt v := integral_one.integralAt v

theorem IntegralAt.add (h : A.IntegralAt v) (k : B.IntegralAt v) : (A+B).IntegralAt v := by
  standardize with h k
  intro i j g
  simp only [Matrix.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h ..) (k ..))

theorem IntegralAt.neg (h : A.IntegralAt v) : (-A).IntegralAt v := by
  standardize with h
  simpa

theorem IntegralAt.sub (h : A.IntegralAt v) (k : B.IntegralAt v) : (A-B).IntegralAt v :=
  sub_eq_add_neg A B ▸ h.add k.neg

theorem IntegralAt.mul (h : A.IntegralAt v) (k : B.IntegralAt v) : (A*B).IntegralAt v := by
  standardize with h k
  exact mul_mem_aux ((cpInt p).toSubring.comap v) A B h k

theorem Local.add (h : A.Local v) (k : B.Local v) : (A+B).Local v :=
  ⟨h.supp.add k.supp, h.integral.add k.integral⟩

theorem Local.neg (h : A.Local v) : (-A).Local v := ⟨h.supp.neg, h.integral.neg⟩

theorem Local.sub (h : A.Local v) (k : B.Local v) : (A-B).Local v :=
  ⟨h.supp.sub k.supp, h.integral.sub k.integral⟩

theorem Local.mul (h : A.Local v) (k : B.Local v) : (A*B).Local v :=
  ⟨h.supp.mul k.supp, h.integral.mul k.integral⟩

@[internal] def hIntegral (x : Hy K) : Prop := ★(IsIntegral ℤ x)

@[internal] def vn (v : FinEmb K p) (x : Hy K) : ℝˢ := ★(‖v x‖)

theorem integral_iff : A.Integral ↔ ∀ i j g, hIntegral (A.coeff i j g) := by standardize; rfl

theorem integralAt_iff : A.IntegralAt v ↔ ∀ i j g, vn v (A.coeff i j g) ≤ 1 := by
  standardize; rfl

theorem integral_scalar {x : Hy K} (hx : hIntegral x) : (scalar x : Op S K G).Integral :=
  integral_iff.mpr fun _ _ _ => by
    rw [coeff_scalar]; split
    · exact hx
    · standardize; exact isIntegral_zero

theorem integralAt_scalar {x : Hy K} (hx : vn v x ≤ 1) : (scalar x : Op S K G).IntegralAt v :=
  integralAt_iff.mpr fun _ _ _ => by
    rw [coeff_scalar]; split
    · exact hx
    · standardize; simp

theorem integral_scalar_iff [Nonempty S] {x : Hy K} :
    (scalar x : Op S K G).Integral ↔ hIntegral x := by
  inhabit S.El
  exact ⟨fun h => by simpa [coeff_scalar] using integral_iff.mp h default default 1,
    integral_scalar⟩

theorem integralAt_scalar_iff [Nonempty S] {x : Hy K} :
    (scalar x : Op S K G).IntegralAt v ↔ vn v x ≤ 1 := by
  inhabit S.El
  exact ⟨fun h => by simpa [coeff_scalar] using integralAt_iff.mp h default default 1,
    integralAt_scalar⟩

theorem Good.integralAt {n : ℕˢ} (h : A.Good n) (v : FinEmb K p) : A.IntegralAt v :=
  h.integral.integralAt v

theorem Good.local {n : ℕˢ} (h : A.Good n) (v : FinEmb K p) : A.Local v :=
  ⟨h.supp, h.integralAt v⟩

end OAI.NumberTheory.ShaFiniteness.Op
