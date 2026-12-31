module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Compare
public import OAI.NumberTheory.Langlands.LatticeModifications.Economy
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Swell.Tied
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Honors
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Meal

/-!
# Still waters

Moving the start at fixed marker: no Async required. Use the horizontal
windlass after loading, with the complementary bank.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Cube
open scoped Ac

variable {I : Type} {M : Machine I}

structure FloatsLoads (M : Machine I) (s : Station I) : Prop where
  floats : FloatsBox M s
  loads {n} {φ : Flight M n} {u} : φ.Valid s u →
    ∀ j, Sack.Load s φ.all (level j • u) (φ.load j)

def Clearance (U : UFrame I) (v : Viewer M) :=
  ∀ {n} (φ : Flight M n), ∃ r : Region M, BankZone U r ∧
    ∀ {a b} (f : Tape M a b), f.Uses U r → ∀ i j (e : Edge i j),
    (((φ.box v a).edge i j e).seq (f.wr (φ.load j))).Same U
      ((f.wr (φ.load i)).seq ((φ.box v b).edge i j e))

private lemma wind_iff {s : Station I} {x : Qty} {c : ℝ} {Y r P}
    (Q : Sack M → Prop) {a b}
    (p : Sack.Windlass s x c Y r P a b)
    (edge : ∀ {i j : Sack M}, i.Valid s x c → i.Fit s Y → P i →
      j.Valid s x c → j.Fit s Y → P j →
      ∀ f, Sack.Lulls s x Y r i j f → (Q i ↔ Q j)) :
    Q a ↔ Q b := by
  induction p with
  | step f a b c d e g h => exact edge a b c d e g f h
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
variable [Serre.Available.{0}]

def Calibrated (s : Station I) (p : Lamps M) :=
  ∀ {a b}, (plank s.U p).ok (glow p a) → (plank s.U p).ok (glow p b) →
    ∀ (f : Tape M a b), f.Neutral s p → (mealMap s.U p f).IsIso

structure Still (s : Station I) (v : Viewer M) : Prop extends FloatsLoads M s where
  aboard : Aboard s v.lamp
  law : HorizontalLaw s M
  clearance : Clearance s.U v
  calibrated : Calibrated s v.lamp

namespace Wage.Seats

variable {Z : Type} [GeneralizedBooleanAlgebra Z] {s : Station I} [s.U.CI]
variable {v : Viewer M} {w : Wage s.U v.lamp Z} {n : ℕ} {φ : Flight M n}
variable {x u : Qty} {b g : ℚ}

lemma placed_iff (h : Seats s w) (even : Even s w) (still : Still s v)
    (valid : φ.Valid s u) (step : w.Stride u g) (pose : w.pose x b)
    {m c} (hc : 0 < c) {a a'}
    (ha : Placed s φ m x c a) (ha' : Placed s φ m x c a') :
    w.Works s v u g φ x b a ↔ w.Works s v u g φ x b a' := by
  obtain ⟨⟨y,A⟩,d,bef⟩ := ha
  obtain ⟨⟨y',B⟩,d',_⟩ := ha'
  obtain ⟨r,bank,clear⟩ := still.clearance φ
  have usa := valid.setup.usage
  have path := (still.law _ usa.toAllowed ⟨usa.spare.roleSpare,usa.regular⟩ r bank _ _
    A.tied_valid B.tied_valid m m (A.tied_fits hc d bef) (B.tied_fits hc d' bef)).1 rfl
  have at_pose (j : Vtx n) : w.pose (rates x u j) (rates b g j) :=
    step.repeat_pose pose _
  let P (q : Sack M) := w.Works s v u g φ x b q.box

  refine wind_iff P path ?_
  intro i j iv fit pin jv fit' pin' f calm
  have l := still.floats valid (A.retie iv pin.1
      (pin.2 A.tall A.tied_serene B.tied_serene))
    (fit.mono fun _ h => h.1) bef
  have r := still.floats valid (A.retie jv pin'.1
      (pin'.2 A.tall A.tied_serene B.tied_serene))
    (fit'.mono fun _ h => h.1) bef
  refine honors_iff (i := fun t => mealMap s.U v.lamp (f.wr (φ.load t)))
    (x := rates x u) (b := rates b g) (fun t => ?_) (fun k t e => ?_)
  · refine even (at_pose t) (l t) (r t) ?_ ?_

    · refine (h.same (at_pose t) (l t) (r t) ?_ _).accord
        (h.full (at_pose t) (l t)) (h.full (at_pose t) (r t))
      exact calm.fees.mono fun _ e c => add_le_add_left (e c) _
    · exact still.calibrated (h.fits (l t)) (h.fits (r t)) _
        (calm.keeps still.aboard (still.loads valid t) (h.white (at_pose t))).1
  · rw [← mealMap_seq _ _ (h.fits (l t)), ← mealMap_seq _ _ (h.fits (r k))]
    exact mealMap_congr _ (clear f calm.uses k t e)

omit [Serre.Available] in
private lemma le_zero {C : Ac} [Abel C] {X : C} (h : IsZeroA X) (U V : Sb X) :
    U ≤ V := by
  rw [← Mor.aid_push U]
  rw [show aid X = 0 from h]
  simp

omit [Serre.Available] in
private lemma noGap_zero {C : Ac} [Abel C] {X : Vtx n → C} {f}
    (h : ∀ t, IsZeroA (X t)) : NoGap X f := by
  intro k
  rw [show (fun t => (⊤ : Sb (X t))) = (fun t => ⊥) by
    funext t; exact bot_unique (le_zero (h t) _ _)]
  refine le_trans inf_le_left ?_
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_sup_left

lemma works_zero (h : Seats s w) (floats : FloatsBox M s)
    (valid : φ.Valid s u) (step : w.Stride u g) (pose : w.pose x b)
    {a m} (ha : Placed s φ m x 0 a) :
    w.Works s v u g φ x b a := by
  obtain ⟨⟨y,A⟩,d,bef⟩ := ha
  have l := floats valid A d bef
  have zero t : IsZeroA (meal s.U v.lamp ((φ.box v a).obj t)) :=
    len_faithful _ _ ((h.worth.choose_spec.price (l t)).trans (zero_mul _))
  refine ⟨fun i j e => ⟨fun _ => le_zero (zero j) _ _, le_zero (zero j) _ _⟩,
    fun z => noGap_zero fun t => ?_⟩
  have f := h.full (step.repeat_pose pose _) (l t)
  exact (f.transfer_id z _).symm.trans ((Accord.id f _).transfer_zero z (zero t))

lemma license (h : Seats s w) (even : Even s w) (still : Still s v)
    (valid : φ.Valid s u) (step : w.Stride u g)
    {m} (test : w.Test s v u g φ m) :
    w.License s v u g φ m := by
  intro x b pose c a ha
  rcases ha.1.choose_spec.mass_nn.eq_or_lt with e | e
  · subst c
    exact h.works_zero still.floats valid step pose ha
  obtain ⟨_,hp,g⟩ := test x b pose c e
  exact (h.placed_iff even still valid step pose e ha hp).mpr g

end Wage.Seats
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
