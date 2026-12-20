module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Principal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

open scoped Pointwise

abbrev Lattice := Submodule P.T P.F

variable {P} {L M : P.Lattice} {a z : P.F}

def scale (a : P.F) (L : P.Lattice) : P.Lattice := a • L

def move (u : P.Fˣ) (L : P.Lattice) : P.Lattice := u • L

scoped infixr:73 " ⊡ " => scale
scoped infixr:73 " ◉ " => move

lemma mem_scale : z ∈ a ⊡ L ↔ ∃ x ∈ L, a*x = z :=
  Submodule.mem_smul_pointwise_iff_exists ..

lemma in_scale (a : P.F) (h : z ∈ L) : a*z ∈ a ⊡ L :=
  mem_scale.mpr ⟨_,h,rfl⟩

lemma scale_le : a ⊡ L ≤ M ↔ ∀ x ∈ L, a*x ∈ M := by
  refine ⟨fun h _ k => h (in_scale a k),fun h x k => ?_⟩
  obtain ⟨_,hz,rfl⟩ := mem_scale.mp k
  exact h _ hz

lemma mem_mul_ι (x : P.T) (h : z ∈ L) : P.ι x * z ∈ L := by
  rw [ι, ← Algebra.smul_def]
  exact L.smul_mem _ h

lemma scale_ι (x : P.T) (L : P.Lattice) : P.ι x ⊡ L ≤ L :=
  scale_le.mpr fun _ => mem_mul_ι x

lemma unit_scale (u : P.Fˣ) (L : P.Lattice) : (u : P.F) ⊡ L = u ◉ L := rfl

lemma mem_shift {u : P.Fˣ} : z ∈ u ◉ L ↔ ∃ x ∈ L, (u:P.F)*x = z :=
  mem_scale

lemma in_shift (u : P.Fˣ) (h : z ∈ L) : (u:P.F)*z ∈ u ◉ L := in_scale _ h

lemma shift_le {u : P.Fˣ} : u ◉ L ≤ M ↔ ∀ x ∈ L, (u:P.F)*x ∈ M := scale_le

section
variable {X Y : P.Lattice}

lemma scale_mono (a : P.F) (h : X ≤ Y) : a ⊡ X ≤ a ⊡ Y :=
  Submodule.map_mono h

lemma shift_mono (u : P.Fˣ) (h : X ≤ Y) : u ◉ X ≤ u ◉ Y :=
  scale_mono _ h

lemma shift_mul (u v' : P.Fˣ) (X : P.Lattice) :
    (u*v') ◉ X = u ◉ v' ◉ X := mul_smul u v' X

lemma shift_one (X : P.Lattice) : (1:P.Fˣ) ◉ X = X := one_smul P.Fˣ X

lemma shift_inv (u : P.Fˣ) (X : P.Lattice) : u⁻¹ ◉ u ◉ X = X :=
  inv_smul_smul u X

lemma scale_mul (a b : P.F) (X : P.Lattice) :
    (a*b) ⊡ X = a ⊡ b ⊡ X := mul_smul a b X

lemma shift_comm (u v' : P.Fˣ) (X : P.Lattice) :
    u ◉ v' ◉ X = v' ◉ u ◉ X := by rw [← shift_mul,mul_comm,shift_mul]

lemma scale_shift (a : P.F) (u : P.Fˣ) (X : P.Lattice) :
    a ⊡ u ◉ X = u ◉ a ⊡ X := by
  change a ⊡ (u:P.F) ⊡ X = (u:P.F) ⊡ a ⊡ X
  rw [← scale_mul,mul_comm,scale_mul]

lemma shift_le_shift (u : P.Fˣ) : u ◉ X ≤ u ◉ Y ↔ X ≤ Y :=
  ⟨fun h => by simpa only [shift_inv] using shift_mono u⁻¹ h, shift_mono _⟩

lemma shift_inf (u : P.Fˣ) (X Y : P.Lattice) :
    u ◉ (X ⊓ Y) = u ◉ X ⊓ u ◉ Y := by
  let e : P.Lattice ≃o P.Lattice :=
    ⟨MulAction.toPerm u, shift_le_shift _⟩
  exact e.map_inf X Y

lemma scale_sup (a : P.F) (X Y : P.Lattice) :
    a ⊡ (X ⊔ Y) = a ⊡ X ⊔ a ⊡ Y :=
  Submodule.smul_sup' _ _ _

lemma scale_iSup {I : Type} (a : P.F) (X : I → P.Lattice) :
    a ⊡ (⨆ i, X i) = ⨆ i, a ⊡ X i :=
  Submodule.smul_iSup' _ _

lemma shift_sup (u : P.Fˣ) (X Y : P.Lattice) :
    u ◉ (X ⊔ Y) = u ◉ X ⊔ u ◉ Y :=
  scale_sup _ _ _

lemma cancel_shift (u : P.Fˣ) : (u:P.F)*z ∈ u ◉ X ↔ z ∈ X := by
  refine ⟨fun h => ?_, in_shift _⟩
  obtain ⟨x,k,e⟩ := mem_shift.mp h
  exact u.isRegular.left e ▸ k

lemma scale_one (X : P.Lattice) : (1:P.F) ⊡ X = X := one_smul P.F X

lemma rix_shift (u : P.Fˣ) (X Y : P.Lattice) :
    rix (u ◉ X) (u ◉ Y) = rix X Y :=
  rix_map _ (MulAction.injective u) X Y

lemma Linked.shift (h : Linked X Y) (u : P.Fˣ) : Linked (u ◉ X) (u ◉ Y) := by
  simpa only [Linked,rix_shift] using h

variable (P)

lemma len_shift (u : P.Fˣ) (X Y : P.Lattice) :
    P.len (u ◉ X) (u ◉ Y) = P.len X Y := by simp [len,rix_shift]

lemma gap_shift (u : P.Fˣ) (X Y : P.Lattice) :
    P.gap (u ◉ X) (u ◉ Y) = P.gap X Y := by simp [gap,len_shift]

end

/-- This unit acts within the commensurability class and a step costs t. -/
def StepCost (u : P.Fˣ) (L : P.Lattice) (t : ℝ) : Prop :=
  Linked (u ◉ L) L ∧ P.gap (u ◉ L) L = t

namespace StepCost
variable {u v' : P.Fˣ} {t s : ℝ}

lemma of_link (h : StepCost u L t) (e : Linked L M) : StepCost u M t := by
  refine ⟨(e.symm.shift u).trans (h.1.trans e), ?_⟩
  rw [← P.gap_add (e.symm.shift u) (h.1.trans e), ← P.gap_add h.1 e, h.2,
    P.gap_shift, P.gap_symm M L]
  ring

lemma one (L : P.Lattice) : StepCost 1 L 0 := by
  rw [StepCost,shift_one]
  exact ⟨.refl _,P.gap_self _⟩

lemma mul (h : StepCost u L t) (k : StepCost v' L s) : StepCost (u*v') L (t+s) := by
  rw [StepCost,shift_mul, ← P.gap_add (k.1.shift u) h.1,P.gap_shift,h.2,k.2,add_comm]
  exact ⟨(k.1.shift u).trans h.1,rfl⟩

lemma inv (h : StepCost u L t) : StepCost u⁻¹ L (-t) := by
  rw [StepCost,P.gap_symm, ← P.gap_shift u, ← shift_mul,mul_inv_cancel,shift_one,h.2]
  exact ⟨by simpa only [shift_inv] using h.1.symm.shift u⁻¹,rfl⟩

lemma pow (h : StepCost u L t) (n : ℕ) : StepCost (u^n) L (n*t) := by
  induction n with
  | zero => simpa using one L
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h

lemma zpow (h : StepCost u L t) (n : ℤ) : StepCost (u^n) L (n*t) := by
  cases n with
  | ofNat n => simpa using h.pow n
  | negSucc n =>
    change StepCost (u^(-((n+1:ℕ):ℤ))) L (((-((n+1:ℕ):ℤ):ℤ):ℝ)*t)
    rw [zpow_neg,zpow_natCast,Int.cast_neg,neg_mul,Int.cast_natCast]
    exact (h.pow (n+1)).inv

end StepCost


variable (P)

def pp : P.Fˣ := P.pi_unit.unit

def uu : P.Fˣ := P.U_unit.unit

lemma pp_val : (P.pp:P.F) = P.ι P.pi := rfl

lemma uu_val : (P.uu:P.F) = P.ι P.U := rfl

lemma pp_pow (n : ℕ) : (↑(P.pp^n):P.F) = P.ι (P.pi^n) := (map_pow ..).symm

lemma uu_pow (n : ℕ) : (↑(P.uu^n):P.F) = P.ι (P.U^n) := (map_pow ..).symm

lemma pp_le (L : P.Lattice) (n : ℕ) : (P.pp^n) ◉ L ≤ L := by
  rw [← unit_scale,P.pp_pow]
  exact scale_ι _ _

lemma uu_le (L : P.Lattice) (n : ℕ) : (P.uu^n) ◉ L ≤ L := by
  rw [← unit_scale,P.uu_pow]
  exact scale_ι _ _

end OAI.NumberTheory.RankCircuits.WPrism
