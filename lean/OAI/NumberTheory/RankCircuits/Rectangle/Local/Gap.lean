module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Rix
public import OAI.NumberTheory.RankCircuits.Prism

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

variable {R : Type} [CommRing R] {M N : Type}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {X Y Z : Submodule R M}

/-- Commensurable submodules -/
def Linked (X Y : Submodule R M) : Prop := rix X Y ≠ 0 ∧ rix Y X ≠ 0

@[refl] lemma Linked.refl (X : Submodule R M) : Linked X X := by
  simp [Linked, rix_of_le]

@[symm] lemma Linked.symm (h : Linked X Y) : Linked Y X := ⟨h.2,h.1⟩

lemma Linked.trans (h : Linked X Y) (k : Linked Y Z) : Linked X Z :=
  ⟨rix_ne_zero_trans h.1 k.1, rix_ne_zero_trans k.2 h.2⟩

lemma linked_of_le (h : X ≤ Y) (k : rix X Y ≠ 0) : Linked X Y :=
  ⟨k,rix_of_le h ▸ one_ne_zero⟩

lemma Linked.sub {A B : Submodule R M} (h : Linked X Y) (xa : X ≤ A) (ay : A ≤ Y)
    (xb : X ≤ B) (by' : B ≤ Y) : Linked A B :=
  ⟨rix_ne_zero h.1 xa by', rix_ne_zero h.1 xb ay⟩

lemma Linked.map (h : Linked X Y) (f : M →ₗ[R] N) (hf : Function.Injective f) :
    Linked (X.map f) (Y.map f) := by
  simpa only [Linked, rix_map f hf]

lemma Linked.sup (h : Linked X Y) : Linked X (X ⊔ Y) := by
  apply linked_of_le le_sup_left
  rw [rix_sup]
  exact h.1

def factor : ℝ := P.μ / Real.log P.q

lemma log_q_pos : 0 < Real.log P.q := Real.log_pos (by exact_mod_cast P.q_gt)

lemma factor_pos : 0 < P.factor := div_pos P.μ_pos P.log_q_pos

/-- Length of new part of Y relative X -/
def len (X Y : Submodule R M) := Real.log (rix X Y) * P.factor

lemma len_nonneg (X Y : Submodule R M) : 0 ≤ P.len X Y := by
  refine mul_nonneg ?_ P.factor_pos.le
  rcases Nat.eq_zero_or_pos (rix X Y) with h|h
  · simp [h]
  · exact Real.log_nonneg (by exact_mod_cast h)

lemma len_zero (h : Y ≤ X) : P.len X Y = 0 := by simp [len, rix_of_le h]

lemma len_pow {n : ℕ} (h : rix X Y = P.q ^ n) : P.len X Y = n * P.μ := by
  rw [len,h,Nat.cast_pow,Real.log_pow,factor,mul_assoc,mul_div_cancel₀ _ P.log_q_pos.ne']

lemma len_add (k : rix X Z ≠ 0) (h : X ≤ Y) (i : Y ≤ Z) :
    P.len X Y + P.len Y Z = P.len X Z := by
  rw [← rix_mul h i, mul_ne_zero_iff] at k
  unfold len
  rw [← rix_mul h i, Nat.cast_mul, Real.log_mul (by exact_mod_cast k.1)
    (by exact_mod_cast k.2), add_mul]

lemma len_le {A B : Submodule R M} (k : rix X Y ≠ 0) (a : X ≤ A) (b : B ≤ Y) :
    P.len A B ≤ P.len X Y :=
  mul_le_mul_of_nonneg_right (Real.log_le_log
    (by exact_mod_cast Nat.pos_of_ne_zero (rix_ne_zero k a b))
    (by exact_mod_cast rix_le k a b)) P.factor_pos.le

lemma len_lanes (ι : Type) [Finite ι] (X Y : Submodule R M) :
    P.len (lanes ι X) (lanes ι Y) = Nat.card ι * P.len X Y := by
  rw [len, rix_lanes, Nat.cast_pow, Real.log_pow, mul_assoc, len]


/-- Signed gap; additive between linked submodules. -/
def gap (X Y : Submodule R M) := P.len X Y - P.len Y X

lemma gap_eq (h : X ≤ Y) : P.gap X Y = P.len X Y := by
  simp [gap, P.len_zero h]

lemma gap_symm (X Y : Submodule R M) : P.gap X Y = -P.gap Y X := by simp [gap]

lemma gap_self (X : Submodule R M) : P.gap X X = 0 := sub_self _

lemma gap_map (f : M →ₗ[R] N) (hf : Function.Injective f) (X Y : Submodule R M) :
    P.gap (X.map f) (Y.map f) = P.gap X Y := by simp [gap, len, rix_map f hf]

lemma gap_common (h : rix X Z ≠ 0) (k : rix Y Z ≠ 0) (xz : X ≤ Z) (yz : Y ≤ Z) :
    P.gap X Y = P.len X Z - P.len Y Z := by
  have e : X ⊔ Y ≤ Z := sup_le xz yz
  rw [gap, ← P.len_add h le_sup_left e, ← P.len_add k le_sup_right e, add_sub_add_right_eq_sub]
  simp only [len, rix_sup]
  rw [sup_comm, rix_sup]

lemma gap_add (h : Linked X Y) (k : Linked Y Z) :
    P.gap X Y + P.gap Y Z = P.gap X Z := by
  let U := X ⊔ Y ⊔ Z
  have x : X ≤ U := le_sup_of_le_left le_sup_left
  have y : Y ≤ U := le_sup_of_le_left le_sup_right
  have z : Z ≤ U := le_sup_right
  have l : Linked X U := h.sup.trans ((h.sup.symm.trans h).trans k).sup
  have m : Linked Y U := h.symm.trans l
  have n : Linked Z U := k.symm.trans m
  rw [P.gap_common l.1 m.1 x y, P.gap_common m.1 n.1 y z, P.gap_common l.1 n.1 x z]
  ring

end OAI.NumberTheory.RankCircuits.WPrism
