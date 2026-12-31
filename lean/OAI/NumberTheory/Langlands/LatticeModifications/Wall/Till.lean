module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.WallCrop
public import Mathlib.Order.Filter.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Resolving prices eventually on a wall

Interface used for insertion, Paper 4 saturation.
Offers are numbers in a common currency (account unit `money` in
vertical coordinates); world prices may be rescaled afterwards.

`Till.Paid`: the height is rationally resolved on all sufficiently
fine stages. The vertical divisor `fee` is made linear *even on
unresolved heights* so that one needn't track resolutions through
every linear combination. Only use claims about its **values**
on resolved prices or their linear span.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open Filter AG

universe u

/-- A filtered till for prices evaluated at positions in `Z`.
Typically `Z` is valuation readings on an original wall
and later visits are its refinements. -/
structure Till {R : Roster} (S : Shape R) (Z : Type*) where
  money : ℝ
  Stage : Type u
  filter : Filter Stage
  O : Stage → Layer S
  farm : (i : Stage) → Farm (O i)
  look : (i : Stage) → (farm i).param.Touch → Z
  /-- Prices uniform enough to permit clip refinement.
  This extra condition is needed because positions in look are arbitrary.
  Demanding only eventual resolution wouldn't ensure this uniformity,
  e.g. if a price encoded different schedules depending on the stage. -/
  traded : Submodule ℚ (Z → ℝ)

namespace Till

variable {R : Roster} {S : Shape R} {Z : Type*} (D : Till S Z)

abbrev Fee (i : D.Stage) := VDivR (D.farm i).param
abbrev Arc (i : D.Stage) := (D.farm i).param.Touch
abbrev H (i : D.Stage) := EPicR (D.farm i).special.gd
abbrev Horizon := (i : D.Stage) → D.H i

/-- The per-stage hypotheses. -/
structure Fine (i : D.Stage) : Prop where
  good : (D.farm i).param.Good
  rows : Nonempty (D.farm i).param.Rows
  shelter {d : D.Fee i} : VDivR.Eff d →
    ∀ x : (D.farm i).special.space.Pt,
      Space.ptMap (D.farm i).spIncl x ∉ VDivR.supp d →
      (D.farm i).cl d ∈ (D.farm i).special.gd.weakAt x
  shade {d w : D.Fee i} : VDivR.Eff d → VDivR.Eff w →
    (∀ x : (D.farm i).special.space.Pt,
      Space.ptMap (D.farm i).spIncl x ∈ VDivR.supp w →
      Space.ptMap (D.farm i).spIncl x ∉ VDivR.supp d) →
    ∀ x : (D.farm i).special.space.Pt,
      Space.ptMap (D.farm i).spIncl x ∈ VDivR.supp w →
      -(D.farm i).cl d ∈ (D.farm i).special.gd.weakAt x
  total (x : (D.farm i).space.Pt) : x ∈ (D.farm i).param.sec.zeroSet →
    ∃ y : D.Arc i, y.center = x
  seen (x : (D.farm i).special.space.Pt) :
    ∃ y : D.Arc i, y.center = Space.ptMap (D.farm i).spIncl x

def Fits (i : D.Stage) (f : Z → ℝ) (d : D.Fee i) : Prop :=
  ∀ y : D.Arc i, y.eval d = D.money * f (D.look i y)

def Resolved (i : D.Stage) (f : Z → ℝ) : Prop :=
  ∃ d, RealCoeff.Rational d ∧ D.Fits i f d

def Paid (f : Z → ℝ) : Prop :=
  f ∈ D.traded ∧ ∀ᶠ i in D.filter, D.Resolved i f

structure Good : Prop where
  one : (1 : Z → ℝ) ∈ D.traded
  cash : ∃ q : ℚ, 0 < q ∧ D.money = q
  fine : ∀ᶠ i in D.filter, D.Fine i
  clip : ∀ {f g}, D.Paid f → D.Paid g → D.Paid (f ⊓ g)

lemma hasFee (i : D.Stage) :
    ∃ a : (Z → ℝ) →ₗ[ℝ] D.Fee i, D.Fine i → ∀ f d, D.Fits i f d → a f = d := by
  by_cases h : D.Fine i
  · let e : D.Fee i →ₗ[ℝ] (D.Arc i → ℝ) :=
      LinearMap.pi fun y => y.eval
    have he : Function.Injective e := by
      intro d d' g
      obtain ⟨A⟩ := h.rows
      exact A.ext h.good (fun j => congr_fun g (A.row j))
    obtain ⟨g, hg⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
    let v : (Z → ℝ) →ₗ[ℝ] (D.Arc i → ℝ) :=
      D.money • LinearMap.pi (fun y => LinearMap.proj (D.look i y))
    refine ⟨g ∘ₗ v, fun _ f d hd => ?_⟩
    have eq : e d = v f := funext hd
    rw [LinearMap.comp_apply, ← eq, ← LinearMap.comp_apply, hg]; rfl
  · exact ⟨0,fun h' => (h h').elim⟩

def fee (i : D.Stage) : (Z → ℝ) →ₗ[ℝ] D.Fee i := (D.hasFee i).choose

/-- Specialization of the fee class. -/
def fc (i : D.Stage) : (Z → ℝ) →ₗ[ℝ] D.H i :=
  (D.farm i).cl ∘ₗ D.fee i

lemma fc_def (i : D.Stage) (f) :
    D.fc i f = (D.farm i).cl (D.fee i f) := rfl

variable {D} {i : D.Stage} {f g : Z → ℝ} {d : D.Fee i}

lemma Fits.fee_eq (h : D.Fits i f d) (fine : D.Fine i) :
    D.fee i f = d :=
  (D.hasFee i).choose_spec fine f d h

lemma Good.money_pos (h : D.Good) : 0 < D.money := by
  obtain ⟨q,hq,e⟩ := h.cash
  rw [e]; exact_mod_cast hq

lemma Resolved.fee (hf : D.Resolved i f) (h : D.Fine i) :
    RealCoeff.Rational (D.fee i f) ∧ D.Fits i f (D.fee i f) := by
  obtain ⟨d,rat,eq⟩ := hf
  rw [eq.fee_eq h]
  exact ⟨rat,eq⟩

lemma Paid.ev (hf : D.Paid f) : ∀ᶠ i in D.filter, D.Resolved i f := hf.2

lemma Paid.fee (hf : D.Paid f) (h : D.Good) :
    ∀ᶠ i in D.filter, RealCoeff.Rational (D.fee i f) ∧ D.Fits i f (D.fee i f) :=
  (hf.ev.and h.fine).mono fun _ hi => hi.1.fee hi.2

lemma Fine.eff (h : D.Fine i) (rat : RealCoeff.Rational d)
    (nn : ∀ y : D.Arc i, 0 ≤ y.eval d) :
    VDivR.Eff d :=
  h.rows.some.eff rat fun _ => nn _

lemma Resolved.eff (hf : D.Resolved i f) (h : D.Fine i)
    (m : 0 ≤ D.money) (nn : ∀ y : D.Arc i, 0 ≤ f (D.look i y)) :
    VDivR.Eff (D.fee i f) := by
  obtain ⟨rat,eq⟩ := hf.fee h
  refine h.eff rat fun y => ?_
  rw [eq]
  exact mul_nonneg m (nn y)

def Cash (x : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = x

namespace Cash
variable {x y : ℝ}

lemma cast (q : ℚ) : Cash q := ⟨q,rfl⟩
lemma nat (n : ℕ) : Cash n := ⟨n, by norm_cast⟩
lemma zero : Cash 0 := ⟨0, by norm_cast⟩
lemma one : Cash 1 := ⟨1, by norm_cast⟩

lemma neg : Cash x → Cash (-x) := by
  rintro ⟨x,rfl⟩
  exact ⟨-x, by norm_cast⟩

lemma inv : Cash x → Cash (x⁻¹) := by
  rintro ⟨x,rfl⟩
  exact ⟨x⁻¹, by norm_cast⟩

lemma add : Cash x → Cash y → Cash (x + y) := by
  rintro ⟨x,rfl⟩ ⟨y,rfl⟩
  exact ⟨x + y, by norm_cast⟩

lemma sub : Cash x → Cash y → Cash (x - y) := by
  rintro ⟨x,rfl⟩ ⟨y,rfl⟩
  exact ⟨x - y, by norm_cast⟩

lemma mul : Cash x → Cash y → Cash (x * y) := by
  rintro ⟨x,rfl⟩ ⟨y,rfl⟩
  exact ⟨x * y, by norm_cast⟩

lemma div : Cash x → Cash y → Cash (x / y) := by
  rintro ⟨x,rfl⟩ ⟨y,rfl⟩
  exact ⟨x / y, by norm_cast⟩

end Cash

lemma Good.cash_money (h : D.Good) : Cash D.money := by
  obtain ⟨q,_,eq⟩ := h.cash
  exact ⟨q,eq.symm⟩

lemma fits_zero : D.Fits i 0 0 := by intro y; simp

lemma Fits.add {e} (hf : D.Fits i f d) (hg : D.Fits i g e) :
    D.Fits i (f + g) (d + e) := by
  intro y; rw [map_add, hf, hg, Pi.add_apply, mul_add]

lemma Fits.neg (hf : D.Fits i f d) : D.Fits i (-f) (-d) := by
  intro y; rw [map_neg, hf, Pi.neg_apply, mul_neg]

lemma Fits.smul (hf : D.Fits i f d) (r : ℝ) :
    D.Fits i (r • f) (r • d) := by
  intro y
  rw [map_smul, hf, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

lemma resolved_zero : D.Resolved i 0 := ⟨0,RealCoeff.rational_zero,fits_zero⟩

lemma Resolved.add (hf : D.Resolved i f) (hg : D.Resolved i g) :
    D.Resolved i (f + g) := by
  obtain ⟨_,r,F⟩ := hf
  obtain ⟨_,s,G⟩ := hg
  exact ⟨_,r.add s,F.add G⟩

lemma Resolved.neg (hf : D.Resolved i f) : D.Resolved i (-f) := by
  obtain ⟨_,r,F⟩ := hf
  exact ⟨_,r.neg,F.neg⟩

lemma Resolved.sub (hf : D.Resolved i f) (hg : D.Resolved i g) :
    D.Resolved i (f - g) := hf.add hg.neg

lemma Resolved.smul (hf : D.Resolved i f) {c : ℝ} (hc : Cash c) :
    D.Resolved i (c • f) := by
  obtain ⟨q,rfl⟩ := hc
  obtain ⟨d,r,F⟩ := hf
  refine ⟨(q : ℝ) • d,?_,F.smul _⟩
  rw [Rat.cast_smul_eq_qsmul]
  exact r.smul q

lemma fits_const (c : ℝ) :
    D.Fits i (fun _ => c) ((D.money * c) • VDivR.scalar _) := by
  intro y; rw [map_smul, y.eval_scalar, smul_eq_mul, mul_one]

lemma Fine.fc_const (h : D.Fine i) (c : ℝ) :
    D.fc i (fun _ => c) = 0 := by
  rw [fc_def, (fits_const c).fee_eq h, map_smul, Farm.cl_scalar, smul_zero]

lemma Good.resolved_const (h : D.Good) {c : ℝ} (hc : Cash c) :
    D.Resolved i (fun _ => c) := by
  refine ⟨_,?_,fits_const c⟩
  obtain ⟨q,e⟩ := h.cash_money.mul hc
  rw [← e]
  rw [Rat.cast_smul_eq_qsmul]
  exact (VDivR.eff_scalar (D.farm i).param).rational.smul q

lemma paid_zero : D.Paid 0 := ⟨D.traded.zero_mem, .of_forall fun _ => resolved_zero⟩

lemma Good.paid_const (h : D.Good) {c : ℝ} (hc : Cash c) :
    D.Paid (fun _ => c) := by
  refine ⟨?_,.of_forall fun _ => h.resolved_const hc⟩
  obtain ⟨q,rfl⟩ := hc
  convert D.traded.smul_mem q h.one using 1
  funext z
  rw [Pi.smul_apply,Pi.one_apply,Rat.smul_def,mul_one]

lemma Paid.add (hf : D.Paid f) (hg : D.Paid g) : D.Paid (f + g) :=
  ⟨D.traded.add_mem hf.1 hg.1, (hf.ev.and hg.ev).mono fun _ a => a.1.add a.2⟩

lemma Paid.neg (hf : D.Paid f) : D.Paid (-f) := ⟨D.traded.neg_mem hf.1,hf.ev.mono fun _ a => a.neg⟩

lemma Paid.sub (hf : D.Paid f) (hg : D.Paid g) : D.Paid (f - g) := hf.add hg.neg

lemma Paid.smul (hf : D.Paid f) {c : ℝ} (hc : Cash c) : D.Paid (c • f) :=
  ⟨by
    obtain ⟨q,rfl⟩ := hc
    rw [Rat.cast_smul_eq_qsmul]
    exact D.traded.smul_mem q hf.1,
   hf.ev.mono fun _ a => a.smul hc⟩

lemma Paid.inf (hf : D.Paid f) (hg : D.Paid g) (h : D.Good) : D.Paid (f ⊓ g) :=
  h.clip hf hg

lemma Paid.sup (hf : D.Paid f) (hg : D.Paid g) (h : D.Good) : D.Paid (f ⊔ g) := by
  simpa only [neg_inf, neg_neg] using (h.clip hf.neg hg.neg).neg

lemma paid_sum {α : Type*} {s : Finset α} {v : α → Z → ℝ}
    (h : ∀ a ∈ s, D.Paid (v a)) : D.Paid (∑ a ∈ s, v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact paid_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma Good.paid_inf' {α : Type*} {s : Finset α} {v : α → Z → ℝ}
    (h : D.Good) (hs : s.Nonempty) (hv : ∀ a ∈ s, D.Paid (v a)) :
    D.Paid (s.inf' hs v) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => rw [Finset.inf'_singleton]; exact hv _ (Finset.mem_singleton_self _)
  | @cons a s ha hs ih =>
    rw [Finset.inf'_cons hs]
    exact h.clip (hv _ (Finset.mem_cons_self ..)) (ih fun b hb => hv b (Finset.mem_cons_of_mem hb))

end Till
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
