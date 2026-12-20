module

public import OAI.NumberTheory.RankCircuits.Freeze.Thin
public import OAI.NumberTheory.RankCircuits.Flags.Iso

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square Arena
open scoped Surf

variable {E : Env}
variable {g : Scale} {A : Arena g} {V : A.Obj}

structure Reef (E : Env) (V : A.Obj) where
  act : Wave E → V.Aut
  thru : Wave E → V.Pt → V.Pt → g.R
  legal : Legal act
  one : act 1 = 1
  mul {u v} : Buoy u → Buoy v → act (u*v) = act u * act v
  cost {u} : Buoy u → ∀ X Y, thru u X Y = (act u X).owe Y 0
  zero (X Y) : thru 0 X Y = 0
  sum {u v} : Thin u → Thin v → ∀ X Y, thru (u+v) X Y ≤ thru u X Y + thru v X Y
  comp {u v} : Thin u → Thin v → ∀ X Y Z, thru (u*v) X Z ≤ thru v X Y + thru u Y Z

attribute [legal] Reef.legal

namespace Reef

variable (R : Reef E V) (X : V.Pt)

def spray (u v : Wave E) := (R.act u X).owe (R.act v X) 0
def splash (u : Wave E) := R.spray X u 1

@[legal] theorem legal_spray : Legal R.spray := by unfold spray; legal
@[legal] theorem legal_splash : Legal R.splash := by unfold splash; legal

variable (u v w : Wave E)

theorem spray_nonneg : 0 ≤ R.spray X u v := Pt.owe_nonneg ..

theorem spray_comm : R.spray X u v = R.spray X v u := by
  apply sub_eq_zero.mp
  unfold spray
  simpa using (R.act u X).owe_neg (R.act v X) 0

theorem spray_self : R.spray X u u = 0 := by simp [spray]

theorem triangle : R.spray X u w ≤ R.spray X u v + R.spray X v w :=
  by simpa [spray] using Pt.owe_triangle (R.act u X) (R.act v X) (R.act w X) 0 0

theorem splash_eq : R.splash X u = (R.act u X).owe X 0 := by simp [splash,spray,R.one]
theorem splash_nonneg : 0 ≤ R.splash X u := R.spray_nonneg ..
theorem splash_one : R.splash X 1 = 0 := R.spray_self ..

theorem d₁_eq : (R.act u X).d₁ (R.act v X) = 2 * R.spray X u v := by
  change R.spray X _ _ + R.spray X _ _ = _
  rw [R.spray_comm _ v, two_mul]

variable {u v w}

theorem cancel (hw : Buoy w) (hu : Buoy u) (hv : Buoy v) :
    R.spray X (w*u) (w*v) = R.spray X u v := by
  unfold spray; rw [R.mul hw hu, R.mul hw hv, Obj.Iso.mul_apply, Obj.Iso.mul_apply, Obj.Iso.owe]

theorem replace {a b} (hu : Buoy u) (hv : Buoy v) (ha : Buoy a) (hb : Buoy b)
    (e : u*a = v*b) :
    R.spray X u v = R.spray X b a := by
  rw [← R.cancel X ha hu hv,mul_comm a u,e,mul_comm a v,R.cancel X hv hb ha]

theorem spray_mul {a b} (hu : Buoy u) (hv : Buoy v) (ha : Buoy a) (hb : Buoy b) :
    R.spray X (u*v) (a*b) ≤ R.spray X u a + R.spray X v b := by
  refine (R.triangle X _ (a*v) _).trans_eq ?_
  rw [R.cancel X ha hv hb,mul_comm a v,mul_comm u v,R.cancel X hv hu ha]

theorem splash_mul (hu : Buoy u) (hv : Buoy v) :
    R.splash X (u*v) ≤ R.splash X u + R.splash X v := by
  unfold splash
  simpa using R.spray_mul X hu hv .one .one

theorem spray_prod {I : Type*} {f g : I → Wave E} (hf : ∀ i, Buoy (f i)) (hg : ∀ i, Buoy (g i))
    (s : Finset I) :
    R.spray X (∏ i ∈ s, f i) (∏ i ∈ s, g i) ≤ ∑ i ∈ s, R.spray X (f i) (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [spray_self]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact (R.spray_mul X (hf _) (.prod hf _) (hg _) (.prod hg _)).trans (add_le_add le_rfl ih)

theorem pow (hu : Buoy u) (n : ℕ) : R.act (u^n) = (R.act u)^n := by
  induction n with
  | zero => simpa using R.one
  | succ n ih => rw [pow_succ,R.mul (hu.pow _) hu,ih,pow_succ]

theorem splash_pow (hu : Buoy u) (n : ℕ) : R.splash X (u^n) ≤ n * R.splash X u := by
  induction n with
  | zero => simp [splash_one]
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (R.splash_mul X (hu.pow _) hu).trans (add_le_add ih le_rfl)

theorem thru_self (hu : Buoy u) : R.thru u X X = R.splash X u := by
  rw [R.cost hu,splash_eq]

theorem thru_sum {I : Type*} {f : I → Wave E} (hf : ∀ i, Thin (f i)) (s : Finset I) (Y) :
    R.thru (∑ i ∈ s, f i) X Y ≤ ∑ i ∈ s, R.thru (f i) X Y := by
  classical
  induction s using Finset.induction with
  | empty => simp [R.zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (R.sum (hf _) (.sum hf _) X Y).trans (add_le_add le_rfl ih)

/-- Approximate scalar invariance. -/
def Calm (δ : g.R) :=
  ∀ a, Light a → R.thru (foam a) X X ≤ δ

theorem Calm.nonneg {R : Reef E V} {X} {δ : g.R} (h : R.Calm X δ) : 0 ≤ δ := by
  simpa [foam_zero,R.zero] using h 0 .zero

theorem calm_iff {δ : g.R} : R.Calm X δ ↔
    ∀ a, Light a → a ≠ 0 → R.splash X (foam a) ≤ δ := by
  constructor
  · intro h a l n
    rw [← R.thru_self X (.salt l n)]
    exact h a l
  · intro h a l
    by_cases n : a = 0
    · rw [n,foam_zero,R.zero]
      have nz : (1 : (field E).K) ≠ 0 := by standardize; exact one_ne_zero
      simpa [foam_one,splash_one] using h 1 .one nz
    rw [R.thru_self X (.salt l n)]
    exact h _ l n

theorem spray_le_of_scalar {δ : g.R} (h : R.Calm X δ) (hu : Buoy u) (hv : Buoy v)
    (e : ∃ b : (field E).K, u = v * foam b) :
    R.spray X u v ≤ δ := by
  obtain ⟨b,e⟩ := e
  have up := hu.lit 0; have vp := hv.lit 0
  have eb : b = u 0 / v 0 := by
    rw [e,NF.row_mul,foam,iconst_apply]
    standardize with vp
    field_simp
  have nz : b ≠ 0 := by rw [eb]; standardize with up vp; exact div_ne_zero up vp
  have l : Light b := by rw [eb]; exact (hu.thin.light _).div (hv.thin.light _)
  rw [R.replace X hu hv .one (.salt l nz) ((mul_one _).trans e)]
  exact (R.calm_iff X).mp h _ l nz

end Reef
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
