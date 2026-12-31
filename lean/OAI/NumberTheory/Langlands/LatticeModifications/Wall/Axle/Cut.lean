module
import Mathlib.RingTheory.WittVector.Complete

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.PilotLaws

/-!
# Mixed precision cuts for jet and matrix comparisons
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

open ArithmeticGeometry.Langlands

set_option autoImplicit false

open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R}

open _root_.OAI.NumberTheory.Langlands.Witt Scene

variable {F : FieldOver R.toGround} {C : Scene S F} {s : ℝ} {L : ℕ}

abbrev Slice {G : Ground} (F : FieldOver G) (s : ℝ) (L : ℕ) :=
  F.W ⧸ mixed F s L
abbrev cut {G : Ground} (F : FieldOver G) (s : ℝ) (L : ℕ) :
    F.W →+* Slice F s L :=
  Ideal.Quotient.mk _

lemma factors {p : ℕ} [Fact p.Prime] {A B : Type} [CommRing A] [CommRing B]
    [ZeroCast A p] [PerfectRing A p] (f : JetRing p ⊤ A →+* B)
    {m : ℕ} (h : (p : B)^m = 0) :
    ∃ g : JetRing p m A →+* B, g.comp (JetRing.lower le_top) = f := by
  have kernel : RingHom.ker (JetRing.lower (le_top : (m : ℕ∞) ≤ ⊤)) ≤ RingHom.ker f := by
    intro x hx
    obtain ⟨v,rfl⟩ := JetRing.of_surjective x
    rw [RingHom.mem_ker,JetRing.lower_of,
      ← map_zero (JetRing.of (p := p) (R := A)), JetRing.of_eq_iff] at hx
    have mem : v ∈ Ideal.span {(p : WittVector p A)^m} := by
      cases subsingleton_or_nontrivial A
      · have : v = 0 := by ext; exact Subsingleton.elim ..
        rw [this]; exact zero_mem _
      have : CharP A p := ZeroCast.charP A p
      simpa [WittVector.mem_span_p_pow_iff_le_coeff_eq_zero] using hx
    obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp mem
    simp [RingHom.mem_ker,h]
  have surj : Function.Surjective (JetRing.lower (p := p) (R := A)
      (le_top : (m : ℕ∞) ≤ ⊤)) := by
    intro x
    obtain ⟨v,rfl⟩ := JetRing.of_surjective x
    exact ⟨_,JetRing.lower_of _ _⟩
  refine ⟨RingHom.liftOfSurjective _ surj ⟨f,kernel⟩, ?_⟩
  exact RingHom.liftOfSurjective_comp ..

theorem cut_factors {A : R.Alg} {m : ℕ} (hm : L ≤ m)
    (f : R.Jet ⊤ A →+* F.W) (s : ℝ) :
    ∃ g : R.Jet m A →+* Slice F s L,
      g.comp (JetRing.lower le_top) = (cut F s L).comp f := by
  refine factors _ ?_
  rw [← map_natCast (cut F s L), ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_right
    (Ideal.mem_span_singleton.mpr (pow_dvd_pow _ hm)))

theorem exactMatch (y : C.Framed) (s : ℝ) {m : ℕ} (hm : L ≤ m) :
    Sews y s L ((S.forget (le_top : (m:ℕ∞) ≤ ⊤)).app y.pilot.data) := by
  obtain ⟨g,eg⟩ := cut_factors hm (R.unjet F.ring) s
  intro z hz
  rw [← Framed.pilot_full]
  change Matrices.map ((cut F s L).comp (R.unjet F.ring)) y.pilot.data =
    Matrices.map ((cut F s L).comp (R.unjet F.ring)) z
  rw [← eg]
  exact congrArg (fun a ↦ Matrices.map g a) hz.symm

abbrev tw {G : Ground} (F : FieldOver G) : F.W →+* F.W :=
  WittVector.map (pfrob _ G.p)

private theorem tw_bracket {G : Ground} {F : FieldOver G}
    {s : ℝ} {x : F.W} (hx : x ∈ bracket G.p F.K s) :
    tw F x ∈ bracket G.p F.K s := by
  have hp : 1 ≤ (G.p : ℝ) := by exact_mod_cast (Fact.out (p := G.p.Prime)).one_lt.le
  rcases le_total 0 s with h|h
  · exact bracket_anti (le_mul_of_one_le_left h hp) (frob_mem_bracket.mpr hx)
  · have one : WittVector.teichmuller G.p (1 : unitBall F.K) ∈ bracket G.p F.K s := by
      apply teichmuller_mem_bracket.mpr
      simpa [Deep,pRad] using Real.one_le_rpow hp (neg_nonneg.mpr h)
    rw [map_one] at one
    simpa using Ideal.mul_mem_left _ (tw F x) one

theorem tw_mixed {G : Ground} {F : FieldOver G}
    {s : ℝ} {L : ℕ} {x : F.W} (hx : x ∈ mixed F s L) :
    tw F x ∈ mixed F s L := by
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hz
  rw [map_add,map_mul,map_pow,map_natCast]
  exact add_mem (Submodule.mem_sup_left (tw_bracket hy)) (Submodule.mem_sup_right
    (Ideal.mem_span_singleton.mpr (dvd_mul_right ..)))

def twCut {G : Ground} (F : FieldOver G) (s : ℝ) (L : ℕ) :
    Slice F s L →+* Slice F s L :=
  Ideal.quotientMap _ (tw F) (fun _ h ↦ tw_mixed h)

theorem cut_tw {G : Ground} (F : FieldOver G) (s : ℝ) (L : ℕ) :
    (cut F s L).comp (tw F) = (twCut F s L).comp (cut F s L) := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
