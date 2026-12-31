module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.FormalEval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Shelf.Album
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marks

/-!
# Formal shelf of an arithmetic reel

Realization on formal bundles of the valuation computations.
The bounded-arrow origin image (stamp) agrees with push in BL.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace BF

theorem ofSb_lift {C : Ac} [Abel C] [Tau C] {A B : FB C} {c : ℝ} (hc : 0 ≤ c)
    {f : Mor (bd C A) (bd C B)} (h : Bound f c) :
    (BL.ofSb ((win (2*c)).map h.lift).range).move c =
      push f (.base _) ((BL.base _).move (-c)) := by
  let L := (BL.base B).move (-c)
  have k : (BL.base B).move (-(2*c)) = act (tauIso c _) L := by
    simp [L, show -(2*c) = -c + -c by ring]
  rw [BL.ofSb_range (by positivity), k, push_act_cod, h.bd_lift]
  simp [L]

end BF

namespace ArithmeticIntersections.Arith.Place

variable {R : Arith} (v : R.Place) [v.Central]

lemma formalLat_stamp (A B : R.Bundle) {c : ℝ} (hc : 0 ≤ c)
    {f : Mor (v.atL A.inB) (v.atL B.inB)} (h : v.HasBound f c) :
    v.formalLat B (v.stamp A B f c) =
      BF.push (A := v.formal A) (B := v.formal B) (v.bounded.map f) (.base _) ((BL.base _).move (-c)) := by
  rw [stamp, dite_eq_left h]
  dsimp only
  rw [formalLat_shift, formalLat_grow v (by positivity)]
  have k := BF.ofSb_lift (A := v.formal A) (B := v.formal B) hc h
  refine Eq.trans (congrArg (fun S => (BL.ofSb S).move c) ?_) k
  apply (v.formalWinSb B (2*c)).injective
  rw [OrderIso.apply_symm_apply]
  rfl

end ArithmeticIntersections.Arith.Place

namespace ArithmeticIntersections.Reel

variable {p : ℕ} [Fact p.Prime]

section

variable {C D : Ac.{0}}

@[instance_reducible]
def Diagram.after (d : Diagram p C) (F : AF C D) : Diagram p D where
  obj X := F (d.obj X)
  map M := F.map (d.map M)

lemma Diagram.Law.after {d : Diagram p C} (h : d.Law) (F : AF C D) : (d.after F).Law where
  id X := by simp [Diagram.after, h.id X]
  add u v := by simp [Diagram.after, h.add u v]
  seq u v := by simp [Diagram.after, h.seq u v]
  congr u e := congrArg F.map (h.congr u e)

@[instance_reducible]
def Shelf.after (d : Shelf p C) (F : AF C D) : Shelf p D :=
  fun a => (d a).after F

end

namespace Shelf

variable {R : Arith} {v : R.Place} [v.Central]

/-- Work over a fixed central structure, not arbitrary `ReelCase`. -/
abbrev reel (d : Shelf p v.L) : ReelCase p v := ⟨d⟩

/-- Shelf in formal bundles. -/
@[instance_reducible]
def negative (d : Shelf p v.L) : Shelf p (BF v.Tors) := d.after v.bounded

variable {d : Shelf p v.L} (hd : d.reel.Valid)
include hd

lemma negative_ready : d.negative.Ready where
  law a := (hd.law.law a).after _
  rank_eq a X := (v.mass_formal (d.reel.bundle a X)).trans (hd.law.rank_eq a X)
  cost_bound a _ _ _ _ m h := hd.law.cost_bound a m h

lemma negative_eval (e : v.Eval) : d.negative.ReadyFor e.length where
  law := (negative_ready hd).law
  cost_bound := (negative_ready hd).cost_bound
  rank_eq a X := by
    let A := d.reel.bundle a X
    change e.length (v.tailT 1 A.obj) = _
    rw [v.eval_tailT, max_eq_left zero_le_one, one_mul]
    exact ((len R.G).iso A.iso).trans (hd.law.rank_eq a X)

lemma negative_imprint (a : PosReal) {X Y} {F : Twist p X Y} {c : ℝ} (hc : 0 ≤ c)
    (g : F.Good) (b : F.Bound c) :
    v.formalLat (d.reel.bundle a Y) (d.reel.imprint a F c) = d.negative.imprint a F c :=
  v.formalLat_stamp _ _ (mul_nonneg a.prop.le hc) (hd.law.cost_bound a g.small b.hom)

lemma negative_dry {r : Request p} (h : r.f.Clean) {y} (hy : y ∈ r.f.blue) :
    v.formalLat (d.reel.base r) (d.reel.dry r y) = d.negative.dry r y :=
  negative_imprint hd _ (Request.cost_nonneg h)
    (Request.good_frame h hy) (Request.bound_frame h hy)

end Shelf
end ArithmeticIntersections.Reel
end OAI.NumberTheory.Langlands
