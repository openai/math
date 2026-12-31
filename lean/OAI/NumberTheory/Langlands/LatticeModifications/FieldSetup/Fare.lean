module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Pad
import OAI.NumberTheory.Langlands.Fr.Valuation
import OAI.NumberTheory.Langlands.Fr.Height

/-!
# Integrated distance via scalar margins
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Fr Digit Coil Matrix _root_.MeasureTheory

variable {p : Nat.Primes}
  {ι : Type} [Fintype ι] [DecidableEq ι] {x y z : Fr p ι} {r s : ℝ}

local notation "sc" => GeneralLinearGroup.scalar

def Fare (x y : Fr p ι) (r : ℝ) : Prop :=
  ∃ a n, Shellac a n ∧ (∀ d, Duo d a x y) ∧ n ≤ r

namespace Fare

lemma symm (h : Fare x y r) : Fare y x r := by
  obtain ⟨_,_,ha,hh,hn⟩ := h
  exact ⟨_,_,ha,fun d => (hh d).symm,hn⟩

lemma mono (h : Fare x y r) (le : r ≤ s) : Fare x y s := by
  obtain ⟨_,_,ha,hh,hn⟩ := h
  exact ⟨_,_,ha,hh,hn.trans le⟩

lemma left (h : Fare x y r) (g) : Fare (g*x) (g*y) r := by
  obtain ⟨_,_,ha,hh,hn⟩ := h
  exact ⟨_,_,ha,fun d => (hh d).left _,hn⟩

lemma trans (h : Fare x y r) (g : Fare y z s) : Fare x z (r+s) := by
  obtain ⟨_,_,ha,hh,hn⟩ := h
  obtain ⟨_,_,hb,hg,hm⟩ := g

  exact ⟨_,_,ha.mul hb,fun d => (hh d).trans (hg d),by rw [Nat.cast_add]; gcongr⟩

lemma of_mate (h : ∀ d, Mate d x y) : Fare x y 0 :=
  ⟨_,_,.one,fun d => duo_one.mpr (h d),by simp⟩

lemma refl (x : Fr p ι) : Fare x x 0 := of_mate (fun _ => .refl _)

lemma walk (f : ℤ → Fr p ι) (h : ∀ k, Fare (f k) (f (k+1)) r) (i j) :
    Fare (f i) (f j) (r * |(i : ℝ)-j|) := by
  wlog le : i ≤ j generalizing i j
  · rw [abs_sub_comm]
    exact (this _ _ (le_of_not_ge le)).symm
  induction j,le using Int.leInduction with
  | base => simpa using refl _
  | succ j le ih =>
    have le' : (i:ℝ) ≤ j := by exact_mod_cast le
    refine (ih.trans (h j)).mono (le_of_eq ?_)
    push_cast
    rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
    ring

lemma turn (h : Fare x y r) (k) : Fare (twist p k x) (twist p k y) r := by
  obtain ⟨_,_,ha,hh,hn⟩ := h
  refine ⟨_,_,ha.twist k, fun d => ?_,hn⟩
  rw [← mul_div_cancel₀ d (zpow_pos (by exact_mod_cast p.prop.pos : 0 < (p.val : ℝ)) k).ne']
  exact duo_twist (hh _) k

attribute [local instance] degreeAPI

private lemma mask_min (x y : Fr p ι) :
    ∃ z, ∀ r, Fare x y r →
      (∀ d, SubAt d z x) ∧ (∀ d, SubAt d z y) ∧
      (deg z : ℝ) ≤ deg x + (2 * Fintype.card ι) * r ∧
      (deg z : ℝ) ≤ deg y + (2 * Fintype.card ι) * r := by
  let S := {n | ∃ a, Shellac a n ∧ (∀ d, Duo d a x y)}
  by_cases h : S.Nonempty
  swap
  · refine ⟨x,fun r g => ?_⟩
    obtain ⟨_,n,ha,g,_⟩ := g
    exact (h ⟨n,_,ha,g⟩).elim
  obtain ⟨n,⟨a,ha,g⟩,hm⟩ := wellFounded_lt.has_min S h
  refine ⟨sc _ a * x,fun r f => ?_⟩
  obtain ⟨_,m,hb,g',hr⟩ := f
  have hn : n ≤ m := le_of_not_gt (hm _ ⟨_,hb,g'⟩)
  have hr' : (n : ℝ) ≤ r := le_trans (by exact_mod_cast hn) hr
  refine ⟨fun d => (duo_self (ha.whole d) _).1, fun d => (g d).1, ?_⟩
  have h := (g 1).2.deg_le one_pos
  rw [deg_mul,ha.deg_scalar] at h ⊢
  push_cast
  have h' : (deg x : ℝ) ≤ n * Fintype.card ι + deg y := by exact_mod_cast h
  have b : 0 ≤ (Fintype.card ι : ℝ) := by positivity
  constructor <;> nlinarith

private lemma mono_tot {M : ℝ → Fr p ι} (h : StepOn M (slit p))
    {b} (hb : Totals p b r)
    (hle : ∀ u, (deg (M u) : ℝ) ≤ b u) :
    height M ≤ r := by
  rw [← hb.eq]
  exact setIntegral_mono_on (integrable_deg h) hb.int measurableSet_Ioc (fun _ _ => hle _)

lemma strip {M N : ℝ → Fr p ι} (h : StepOn M (slit p)) (g : StepOn N (slit p))
    {b} (hb : Totals p b r) (hf : ∀ u, Fare (M u) (N u) (b u))
    {ε} (he : (2 * Fintype.card ι) * r ≤ ε) :
    ∃ Z, StepOn Z (slit p) ∧ (∀ D, SubTo D Z M) ∧ (∀ D, SubTo D Z N) ∧
      height Z ≤ height M + ε ∧ height Z ≤ height N + ε := by
  choose z hz using mask_min (p:=p) (ι:=ι)
  have H u := hz _ _ _ (hf u)
  have hs := h.map₂ g z
  refine ⟨_,hs,fun _ u _ => (H u).1 _, fun _ u _ => (H u).2.1 _,?_,?_⟩
  · exact (mono_tot hs (Totals.add ⟨integrable_deg h,rfl⟩ (hb.mul _)) (fun u => (H u).2.2.1)).trans
      (add_le_add le_rfl he)
  · exact (mono_tot hs (Totals.add ⟨integrable_deg g,rfl⟩ (hb.mul _)) (fun u => (H u).2.2.2)).trans
      (add_le_add le_rfl he)
end Fare


variable (ι)

def Coach (a b : (FrameC p)ˣ) (r : ℝ) :=
  Fare (sc ι a) (sc ι b) r

namespace Coach

variable {ι} {a b c d : (FrameC p)ˣ}

lemma refl : Coach ι a a 0 := Fare.refl _

lemma ride (h : Coach ι a b r) (g : Fare x y s) :
    Fare (sc _ a * x) (sc _ b * y) (r+s) := by
  apply Fare.trans _ (g.left (sc ι b))
  rw [GeneralLinearGroup.scalar_commute,GeneralLinearGroup.scalar_commute _ x]
  exact Fare.left h x

lemma mul (h : Coach ι a b r) (g : Coach ι c d s) : Coach ι (a*c) (b*d) (r+s) := by
  rw [Coach,map_mul,map_mul]
  exact h.ride g

lemma pow (h : Coach ι a b r) (n : ℕ) : Coach ι (a^n) (b^n) (n*r) := by
  induction n with
  | zero => simp [refl]
  | succ n ih => simpa [pow_succ,add_mul] using ih.mul h

lemma prod {α : Type*} {a b : α → (FrameC p)ˣ} {r : α → ℝ}
    (h : ∀ i, Coach ι (a i) (b i) (r i)) (u : Finset α) :
    Coach ι (∏ i ∈ u,a i) (∏ i ∈ u,b i) (∑ i ∈ u,r i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [refl]
  | insert i u hi ih => simpa [hi] using (h i).mul ih

variable (ι)

lemma one_unit {a : (FrameC p)ˣ} (h : Shellac a 1) :
    Coach ι 1 a 1 := by
  refine ⟨_,_,h,fun d => ?_,by simp⟩
  rw [map_one,Duo,mul_one]
  have ha := duo_self (h.whole d) (1 : Fr p ι)
  have h' : SubAt d (sc ι a) 1 := by simpa using ha.1
  exact ⟨.refl _, by simpa using ((duo_self (h.whole d) _).1.trans h')⟩

end Coach
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

