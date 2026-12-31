module

public import OAI.NumberTheory.Langlands.WD.String
public import OAI.NumberTheory.Langlands.WDTate

/-!
# String coordinates
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (X : FRep k W) (hx : X.OpenKer) (m : ℕ)

theorem dim_string : (string X hx m).r.dim = (m + 1) * X.dim := by simp

theorem ρ_string (g : W) (x : string X hx m) (j : Fin (m + 1)) :
    (string X hx m).r.ρ g x j =
      ((q W : k) ^ deg g) ^ j.val • X.ρ g (x j) := by
  change (X.tateWeil j.val).ρ g (x j) = _
  rw [FRep.tateWeil_apply, zpow_natCast]

theorem N_string_zero (x : string X hx m) :
    (string X hx m).N x 0 = 0 := by
  simp [N_string, shift]

theorem N_string_succ (x : string X hx m) (i : Fin m) :
    (string X hx m).N x i.succ = x i.castSucc := by
  simp [N_string, shift]

/-- Generator at position `i`, understood as zero if `i > m`. -/
def gen (i : ℕ) : X →ₗ[k] string X hx m where
  toFun x j := if j.val = i then x else 0
  map_add' x y := by
    funext j
    change (if j.val = i then x + y else 0) =
      (if j.val = i then x else 0) + (if j.val = i then y else 0)
    split <;> simp
  map_smul' a x := by
    funext j
    change (if j.val = i then a • x else 0) = a • (if j.val = i then x else 0)
    split <;> simp

theorem gen_apply (i : ℕ) (x : X) (j : Fin (m + 1)) :
    gen X hx m i x j = if j.val = i then x else 0 := rfl

theorem gen_of_lt {i : ℕ} (hi : m < i) (x : X) :
    gen X hx m i x = 0 := by
  funext j
  rw [gen_apply, ite_eq_right (by omega)]
  rfl

theorem gen_injective {i : ℕ} (hi : i ≤ m) :
    Function.Injective (gen X hx m i) := by
  intro x y he
  have := congrFun he ⟨i, Nat.lt_succ_of_le hi⟩
  rw [gen_apply, gen_apply, ite_eq_left rfl, ite_eq_left rfl] at this
  exact this

theorem N_gen (i : ℕ) (x : X) :
    (string X hx m).N (gen X hx m i x) = gen X hx m (i + 1) x := by
  funext j
  cases j using Fin.cases
  · rw [N_string_zero, gen_apply]; simp
  · rw [N_string_succ, gen_apply, gen_apply]; simp

theorem N_pow_gen (n i : ℕ) (x : X) :
    ((string X hx m).N ^ n) (gen X hx m i x) = gen X hx m (i + n) x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, N_gen, add_assoc]

theorem gen_eq (i : ℕ) (x : X) :
    gen X hx m i x = ((string X hx m).N ^ i) (gen X hx m 0 x) := by
  rw [N_pow_gen, zero_add]

theorem ρ_gen (g : W) (i : ℕ) (x : X) :
    (string X hx m).r.ρ g (gen X hx m i x) =
      gen X hx m i (((q W : k) ^ deg g) ^ i • X.ρ g x) := by
  funext j
  rw [ρ_string, gen_apply, gen_apply]
  split
  · subst i; rfl
  · rw [map_zero, smul_zero]

/-- Generator as a Weil map. -/
def genHom (i : ℕ) : (X.tateWeil i).Hom (string X hx m).r :=
  FRep.Hom.mk' _ _ (gen X hx m i) fun g x => by
    rw [ρ_gen, FRep.tateWeil_apply, zpow_natCast]

@[simp] theorem genHom_apply (i : ℕ) (x : X) :
    genHom X hx m i x = gen X hx m i x := rfl

/-- First generator. -/
def head : X.Hom (string X hx m).r :=
  FRep.Hom.mk' _ _ (gen X hx m 0) fun g x => by rw [ρ_gen, pow_zero, one_smul]

@[simp] theorem head_apply (x : X) : head X hx m x = gen X hx m 0 x := rfl

/-- Coordinate as a Weil map. -/
def coord (i : Fin (m + 1)) : (string X hx m).r.Hom (X.tateWeil i.val) :=
  FRep.Hom.mk' _ _ (LinearMap.proj i) fun _ _ => rfl

@[simp] theorem coord_apply (i : Fin (m + 1)) (x : string X hx m) :
    coord X hx m i x = x i := rfl

/-- First projection. -/
def projHead : (string X hx m).r.Hom X :=
  FRep.Hom.mk' _ _ (LinearMap.proj 0) fun g x => by
    change (string X hx m).r.ρ g x 0 = _
    rw [ρ_string, Fin.val_zero, pow_zero, one_smul]
    rfl

@[simp] theorem projHead_apply (x : string X hx m) : projHead X hx m x = x 0 := rfl

/-! ### Spanning -/

theorem sum_gen (x : string X hx m) :
    (∑ i : Fin (m + 1), gen X hx m i (x i)) = x := by
  funext j
  change coord X hx m j (∑ i : Fin (m + 1), gen X hx m i (x i)) = x j
  rw [map_sum, Finset.sum_eq_single j]
  · rw [coord_apply, gen_apply, ite_eq_left rfl]
  · intro i _ h
    rw [coord_apply, gen_apply, ite_eq_right (fun he => h (Fin.ext he.symm))]
  · simp

@[elab_as_elim]
theorem string_induction {motive : string X hx m → Prop} (x : string X hx m)
    (zero : motive 0)
    (add : ∀ y z, motive y → motive z → motive (y + z))
    (gen : ∀ i ≤ m, ∀ v, motive (gen X hx m i v)) : motive x := by
  rw [← sum_gen X hx m x]
  exact Finset.sum_induction _ _ add zero fun i _ => gen i (by omega) _

theorem N_string_pow : (string X hx m).N ^ (m + 1) = 0 := by
  apply LinearMap.ext
  intro x
  change ((string X hx m).N ^ (m + 1)) x = 0
  induction x using string_induction with
  | zero => exact map_zero _
  | add _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
  | gen i _ v => rw [N_pow_gen, gen_of_lt _ _ _ (by omega)]

/-- The coordinate of a monodromy power in position j+n. -/
theorem N_pow_string_at (n : ℕ) (x : string X hx m) (i j : Fin (m + 1))
    (he : i.val = j.val + n) :
    ((string X hx m).N ^ n) x i = x j := by
  induction n generalizing i with
  | zero =>
    obtain rfl : i = j := Fin.ext (by omega)
    rw [pow_zero]; rfl
  | succ n ih =>
    cases i using Fin.cases
    · simp at he
    · rw [pow_succ', Module.End.mul_apply, N_string_succ]
      apply ih
      simp only [Fin.val_succ] at he
      simp only [Fin.val_castSucc]
      omega

theorem N_pow_string_lt (n : ℕ) (x : string X hx m) (i : Fin (m + 1)) (hi : i.val < n) :
    ((string X hx m).N ^ n) x i = 0 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    cases i using Fin.cases
    · rw [N_string_zero]
    · rw [N_string_succ]
      apply ih
      simpa using hi

theorem N_pow_string_eq_zero (n : ℕ) (x : string X hx m) :
    ((string X hx m).N ^ n) x = 0 ↔
      ∀ j : Fin (m + 1), j.val + n ≤ m → x j = 0 := by
  constructor
  · intro he j hj
    rw [← N_pow_string_at X hx m n x ⟨_, Nat.lt_succ_of_le hj⟩ j rfl, he]
    rfl
  · intro he
    funext i
    by_cases hi : i.val < n
    · exact N_pow_string_lt _ _ _ _ _ _ hi
    let j : Fin (m + 1) := ⟨i.val - n, by omega⟩
    have heq : i.val = j.val + n := by dsimp [j]; omega
    rw [N_pow_string_at X hx m n x i j heq, he j (by omega)]
    rfl

theorem N_pow_string_range (n : ℕ) (x : string X hx m) :
    x ∈ LinearMap.range ((string X hx m).N ^ n) ↔
      ∀ i : Fin (m + 1), i.val < n → x i = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ i hi
    exact N_pow_string_lt _ _ _ _ _ _ hi
  · intro h
    rw [← sum_gen X hx m x]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i.val < n
    · rw [h i hi, map_zero]
      exact Submodule.zero_mem _
    · exact ⟨gen X hx m (i.val - n) (x i), by
        rw [N_pow_gen, Nat.sub_add_cancel (by omega)]⟩

end OAI.NumberTheory.Langlands.WD
