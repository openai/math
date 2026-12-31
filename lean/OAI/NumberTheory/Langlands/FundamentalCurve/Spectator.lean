module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Probe
public import OAI.NumberTheory.Langlands.PointInterval
public import OAI.NumberTheory.Langlands.FundamentalCurve.Economy
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectator criterion

Applies also to cokernels: the induced reading scales on bundles if it
scales on tensoring with wires.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {D : Ac.{0}} [Abel D]

namespace IsReading

variable {b : D → ℝ}

theorem sylvester (r : IsReading b) {X Y Z : D} (f : Mor X Y) (g : Mor Y Z) :
    rkArrow b f + rkArrow b g ≤ rkArrow b (f ≫ₐ g) + b Y := by
  obtain ⟨_,_,F,l,hF,rfl⟩ := r
  simp only [rkArrow_read l hF,F.map_seq]
  exact l.le_rk_seq_add ..

/-- The cokernel cost of an arrow between probes is controlled by rank. -/
theorem economy {a : R.C → ℝ} (r : IsReading a) (s : IsReading b)
    {F G : AF R.C D} {c d : ℝ}
    (e : F.RightExact)
    (p : IsProbe (fun X => b (F X)) c) (q : IsProbe (fun X => b (G X)) d)
    (α : AT F G)
    (eq : ∀ X, rkArrow b (α.app X) + a X = b (G X)) :
    Economy a (c+d) where
  nonneg X _ := r.nonneg X
  iso := r.iso
  add X Y _ _ := r.bip X Y
  bound X _ := by
    rw [add_mul, ← q.bundle X]
    rw [← eq X]
    exact (le_add_of_nonneg_left (s.rk_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg p.weight_nonneg (R.rk_nonneg X)))
  short {X Y Z} _ _ _ {f g} h := by
    refine ⟨r.short_le h,?_,(r.epic_le h.epic).trans (le_add_of_nonneg_right
      (mul_nonneg (add_nonneg p.weight_nonneg q.weight_nonneg) (R.rk_nonneg X)))⟩
    have u := s.sylvester (F.map f) (α.app Y)
    rw [α.natural] at u
    obtain ⟨hx,hg⟩ := e h.exact h.epic
    have v : b (G Y) = b (G X) + b (G Z) := q.add h
    have w : b (F Z) = c * R.rk Z := p.bundle Z
    linarith only [eq X, eq Y,v,w,u,s.nonneg (G Z),mul_nonneg q.weight_nonneg (R.rk_nonneg Z),
      s.rk_add hx hg,s.rk_seq_le_left (α.app X) (G.map f)]

theorem probe_of_economy [IntervalAPI] {a : R.C → ℝ} (r : IsReading a)
    {M : ℝ} (h : Economy a M) {C : Ac} {W : AF C R.B}
    (gen : W.FormGenerates false) (wire : ∀ X, Scaler a (W.bundle X).obj) :
    IsProbe a (a (tUnit R.C)) where
  read := r
  bundle I _ := by
    obtain ⟨Y,X,Z,_,_,_,_,_,e,hq⟩ := gen.interval_bundle I
    exact h.interval (wire Y) e hq

end IsReading

namespace IsProbe

variable {a : R.C → ℝ} {c : ℝ}

theorem tLeft_bundle (p : IsProbe a c) (Y : R.C) [IsBundle Y] :
    IsProbe (fun X => a (Y ⊗ₒ X)) (a Y) where
  read := p.read.precomp (R.rightExact_left Y)
  bundle X _ := by rw [p.bundle,p.bundle,R.rk_tensor,mul_assoc]

/-- Spectator criterion: a probe scaling with wires scales with all bundles. -/
theorem spectator [IntervalAPI] (p : IsProbe a c) {C : Ac} {W : AF C R.B}
    (gen : W.FormGenerates false)
    (wire : ∀ X Y, a (X ⊗ₒ (W.bundle Y).obj) = a X * R.rk (W.bundle Y).obj) :
    Spectator a := by
  intro X B _
  have r : IsReading (fun Y => a (X ⊗ₒ Y)) := p.read.precomp (R.rightExact_left X)
  rw [show a X = a (X ⊗ₒ tUnit R.C) from (p.read.iso (tRUnit X)).symm]
  obtain ⟨U,q,b,h⟩ := R.cover' X
  have : IsBundle U := ⟨b⟩
  refine (r.probe_of_economy (M := a q.ker.obj + a U) ?_ gen ?_).bundle B
  · let α : AT (tLeft q.ker.obj) (tLeft U) :=
      ⟨fun Y => q.ker.incl ▷ₐ Y, fun f => (wl_seq_wr _ f).trans (wr_seq_wl _ f).symm⟩
    refine r.economy p.read (R.rightExact_left _) (p.tLeft_bundle _) (p.tLeft_bundle _) α ?_
    intro Y
    obtain ⟨k,l⟩ := R.rightExact_right Y q.exact_ker h
    exact p.read.rk_add k l
  · intro Y Z _
    exact (p.read.iso (tAssoc ..)).symm.trans (wire ..)

end IsProbe
end OAI.NumberTheory.Langlands.FundamentalCurve
