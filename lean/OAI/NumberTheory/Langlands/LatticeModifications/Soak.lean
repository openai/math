module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drench

/-! A contraction in a valuation ring. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space _root_.OAI.NumberTheory.Langlands.Witt
open isoJet hiding pt lower comp_app

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {σ : Equiv.Perm E} {w : List (Step n E)}
  {X : Space k} {a t l u : ℕ} {A B : CommAlgCat.{0} k}

namespace Depth

variable [IsDomain A] [ValuationRing A]

private lemma least {I : Type} (x : I → A) (S : Finset I) (i : I) :
    ∃ j, x j ∣ x i ∧ ∀ t ∈ S, x j ∣ x t := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨i,dvd_refl _,by simp⟩
  | @insert h S _ ih =>
    obtain ⟨j,a,d⟩ := ih
    simp only [Finset.mem_insert, forall_eq_or_imp]
    rcases ValuationRing.dvd_total (x h) (x j) with e|e
    · exact ⟨h,e.trans a,dvd_refl _,fun t ht => e.trans (d _ ht)⟩
    · exact ⟨j,a,e,d⟩

variable (p) in
omit [ZeroCast k p] [PerfectRing k p] [ValuationRing A] in
private lemma strict (c : A) (hc : c ≠ 0) (hn : ¬ IsUnit c) : ¬ c^p ∣ c := by
  intro h
  have : c*c ∣ c := (by rw [← sq]; exact (pow_dvd_pow c (Fact.out (p := p.Prime)).two_le).trans h)
  rw [show c*c ∣ c ↔ c*c ∣ c*1 by simp, mul_dvd_mul_iff_left hc] at this
  exact hn (isUnit_of_dvd_one this)

lemma contraction [Finite E] (x y : teich p k n E l A)
    (hx : ∀ i, ¬ IsUnit (teich.vector x i))
    (h : ∀ b c : A, Wet c x → b ∣ c^p → (Wet b x ↔ Wet b y))
    (b : A) : Wet b x ↔ Wet b y := by
  constructor
  · intro w
    exact (h b b w (dvd_pow_self _ (Fact.out (p := p.Prime)).ne_zero)).mp w
  · intro w i
    let := Fintype.ofFinite (Teich.Index n E l)
    obtain ⟨j,g,s⟩ := least (teich.vector x) Finset.univ i
    let c := teich.vector x j
    have w' : Wet c x := fun _ => s _ (Finset.mem_univ _)
    suffices b ∣ c from this.trans g
    rcases ValuationRing.dvd_total b (c^p) with e|e
    · exact (h b c w' e).mpr w j
    have u := (h (c^p) c w' (dvd_refl _)).mpr (fun _ => e.trans (w _)) j
    have : c = 0 := by_contra fun hc => strict p c hc (hx j) u
    rw [this]
    exact dvd_zero _

end Depth
end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
