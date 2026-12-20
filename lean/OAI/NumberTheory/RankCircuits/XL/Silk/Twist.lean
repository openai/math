module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Lace

/-! # Monomial twists -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K M N I J P Q m : Span F} {x y z f g t : F} {n : ℕ}

structure Twist where
  count : ℕ
  index : ℕ → ℕ

def Twist.run (w : Twist) (σ : F ≃+* F) (x : F) : F :=
  ∏ i ∈ Finset.range w.count, (σ ^ (w.index i)) x

/--
Defect-removal problem:
if f and the twist of f both admit Laces, then the latter defect
ideal is nonvanishing locally.
-/
def Unlaces (R m : Span F) (σ : F ≃+* F) (n : ℕ) (w : Twist) : Prop :=
  ∀ ⦃x y f⦄, Lace R n (1 + ⌜x⌝) f → Lace R n (1 + ⌜y⌝) (w.run σ f) →
    ¬dart R n (1 + ⌜y⌝) (w.run σ f) ≤ m

/-- Sending residue classes to powers. -/
def Burns (R : Span F) (σ : F ≃+* F) (n : ℕ) (w : Twist) : Prop :=
  ∀ ⦃f⦄, f ∈ R → f ≠ 0 → CutPower R n f →
    ∃ x ∈ R, x ^ n = w.run σ f

namespace Twist
variable {H : Type*} [Field H]
variable {b : H} {σ : F ≃+* F} {τ : H ≃+* H}

def norm (r : ℕ) : Twist := ⟨r,id⟩
def scalar (n : ℕ) : Twist := ⟨n,fun i => if i=0 then 1 else 0⟩

lemma scalar_eq (hn : 0 < n) (σ : F ≃+* F) (nx : x ≠ 0) :
    (scalar n).run σ x = (σ x / x) * x ^ n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [scalar,run,Finset.prod_range_succ',pow_succ',←mul_assoc, nx]
  rw [mul_comm]

lemma burns_scalar (hn : 0 < n) (h : ∀ x ∈ R, σ x = x) :
    Burns R σ n (scalar n) :=
  fun f hf nf _ => ⟨f,hf,by rw [scalar_eq hn σ nf,h f hf,div_self nf,one_mul]⟩

variable (w : Twist)

lemma rel (D : F → H → Prop)
    (one : D 1 1) (mul : ∀ ⦃x b y c⦄, D x b → D y c → D (x*y) (b*c))
    (act : ∀ ⦃x b⦄, D x b → D (σ x) (τ b))
    (h : D x b) : D (w.run σ x) (w.run τ b) := by
  have iterate (k : ℕ) : D ((σ ^ k) x) ((τ ^ k) b) := by
    induction k with
    | zero => simpa
    | succ k ih => rw [pow_succ',pow_succ']; exact act ih
  unfold run
  induction w.count with
  | zero => simpa
  | succ i ih =>
    rw [Finset.prod_range_succ,Finset.prod_range_succ]
    exact mul ih (iterate _)

lemma mem (r : Box R) (act : ∀ x ∈ R, σ x ∈ R) (hx : x ∈ R) :
    w.run σ x ∈ R :=
  w.rel (τ := σ) (b := x) (fun y _ => y ∈ R) r.one_mem
    (fun _ _ _ _ => r.mul_mem) (fun _ _ => act _) hx

lemma ne (σ : F ≃+* F) (nx : x ≠ 0) : w.run σ x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => (map_ne_zero _).mpr nx

lemma shift (σ : F ≃+* F) (x y : F) (n : ℕ) :
    w.run σ (x * y ^ n) = w.run σ x * w.run σ y ^ n := by
  simp only [run,map_mul,map_pow,Finset.prod_mul_distrib,Finset.prod_pow]

lemma map (φ : F →+* H) (e : ∀ x, φ (σ x) = τ (φ x)) (x : F) :
    φ (w.run σ x) = w.run τ (φ x) :=
  w.rel (fun y b => φ y = b)
    (map_one φ) (fun _ _ _ _ a b => by rw [map_mul,a,b]) (fun _ _ a => by rw [e,a]) rfl

end Twist

end OAI.NumberTheory.RankCircuits.XL.Silk
