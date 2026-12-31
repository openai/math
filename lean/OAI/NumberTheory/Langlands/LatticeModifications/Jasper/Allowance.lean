module

public import OAI.NumberTheory.Langlands.LatticeModifications.Jasper.Booth
import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Royalty
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Amplify
import Mathlib.RingTheory.WittVector.Domain

/-!
# Paying harbor and motion fees
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Jasper

set_option autoImplicit false

open Wall Shape Profile _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {A : Type} [CommRing A]

open Royalty

variable {Q : Osc F}

private lemma collect {C : Scene S F} (x : C.MerTune Q)
    {r} (hr : 0 ≤ r) (hd : ∀ i, Soft (x.data i) r)
    (hc : ∀ i, x.close i = 1) :
    x.Size (S.boost * r) ∧ x.Harbor (S.boost * r) 0 := by
  have hs : x.Size (S.boost * r) :=
    Scene.MerTune.size_boost ⟨fun i => (hd i).before,fun i => (hd i).last⟩
      (fun i => by rw [hc]; exact Gauge.Pole.one.mono hr) hr
  refine ⟨hs,hs.nonneg,?_,hs.tail,?_⟩
  · rintro ⟨i,j⟩
    have before (j) : (Gauge.map (algebraMap Q.WB Q.MF) ((x i).data.before j)).Balanced :=
      Gauge.Balanced.map MF.ofWB (fun t => (MF.norm_ofWB t).le) ((hd i).first j)
    have h (j) : ((x i).latFrame j).Balanced := by
      induction j using Fin.reverseInduction with
      | last =>
        have e := (x i).close_eq
        rw [← mul_inv_eq_iff_eq_mul] at e
        rw [← e, show (x i).close = 1 from hc i, one_mul]
        exact (Gauge.Balanced.map MF.ofWB (fun t => (MF.norm_ofWB t).le) (hd i).final).inv
      | cast j ih =>
        have e := (x i).latFrame_succ j
        rw [← mul_inv_eq_iff_eq_mul, ← mul_inv_eq_iff_eq_mul] at e
        rw [← e]
        exact (ih.mul (Step.pole_diag _ _).zero_balanced.inv).mul (before _).inv
    have p : ((x i).prev j).Balanced := by
      cases j
      · exact h _
      · exact Gauge.Balanced.one
    exact p.mul (before j)
  · intro i
    refine ⟨Dock.nil 1, ?_,fun j => (Dock.pole_nil 1 j).mono hs.nonneg,le_refl _⟩
    unfold Scene.MerTune.Attached
    rw [hc]
    exact congrArg (Coset.mk _) (map_one _)

private lemma allows_aux (m : Booth S F A) {L} (pos : 0 < L) (h : Funds F.W m.s L) :
    m.Allows (S.boost * (L*2)) := by
  intro Q x r hr hx
  rw [mul_assoc,mul_assoc]
  apply collect _ (by positivity)
  · intro i
    obtain rfl := m.c.eq i
    exact h m.f m.g (Booth.pen Q) (Booth.pen_bound Q) _ (by positivity) x hx
  · intro i
    obtain rfl := m.c.eq i
    rfl

/-- The allowance does not depend on specialization. -/
theorem allows (c : S.Center) (C : Scene S F) (hp : 2 < R.p) (q : unitBall F.K)
    (hq : ‖q‖ < 1) (ne : q ≠ 0) (tag : ∀ j, C.tag j = Tag.standard R.p q hq)
    (s : c.Charts A) (proper : s.Proper) :
    ∃ L > 0, ∀ f g, (Booth.mk c C hp q hq ne tag s proper f g).Allows L := by
  obtain ⟨L,pos,funds⟩ := Royalty.funds F.W s
  exact ⟨_,mul_pos (by linarith [S.boost_ge]) (mul_pos pos (by norm_num)),
    fun _ _ => allows_aux _ pos funds⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Jasper
