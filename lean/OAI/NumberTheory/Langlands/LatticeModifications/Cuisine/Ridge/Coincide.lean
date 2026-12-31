module

import OAI.NumberTheory.Langlands.UFrame.Moves
import OAI.NumberTheory.Langlands.ULPlan.Complete
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Accord
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Route
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Applause
import OAI.NumberTheory.Langlands.AF.Scales.ScalesScore
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.NoGap.Beam

/-!
# Comparing two payrolls via a joint enlargement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge

open Cube PIT Supply Tide
open scoped Ac Wage

section

variable {C D E : Ac} [Abel C] [Abel D] [Abel E]
variable {F : AF C E} {G : AF D E} {X : C} {Y : D} {i : IsoA (F X) (G Y)}
variable {S S' : Sb X} {T T' : Sb Y}

lemma equal_ineq (f : F.Faithful) (g : G.Faithful)
    (st : Paints F G i S T) (st' : Paints F G i S' T') : S ≤ S' ↔ T ≤ T' := by
  rw [← f.sub_le_sub, ← g.sub_le_sub, ← i.hom_monic.push_le_push,
    show _ = _ from st, show _ = _ from st']

lemma paint_sup [Measured C] [Measured D] [Measured E]
    [LengthComplete C] [LengthComplete D] [LengthComplete E]
    (f : F.Scales 1) (g : G.Scales 1)
    {Z : Type*} {s : Z → Sb X} {t : Z → Sb Y}
    (st : ∀ z, Paints F G i (s z) (t z)) :
    Paints F G i (⨆ z, s z) (⨆ z, t z) := by
  change i.sub (f.rankHom X _) = g.rankHom Y _
  rw [RankHom.map_iSup, RankHom.map_iSup, i.sub.map_iSup]
  exact iSup_congr st

end

variable {Z : Type} [GeneralizedBooleanAlgebra Z]

private lemma stitch {E : Ac} [Abel E] [Measured E] [LengthComplete E]
    {z : Z} {X Y V W : E} {b : Z → Mor V X} {c : Z → Mor W Y}
    {K : Z → Sb V} {L : Z → Sb W} {μ ν : Z → ℝ}
    (hb : Assembly z K μ b) (hc : Assembly z L ν c)
    (i : IsoA V W) (h : ∀ a, i.hom.push (K a) = L a) :
    ∃ j : IsoA X Y, ∀ a, b a ≫ₐ j.hom = i.hom ≫ₐ c a := by
  have f : ∀ a, i.hom.push (K a) ≤ L a := fun a => (h a).le
  have g : ∀ a, i.inv.push (L a) ≤ K a := by
    intro a
    rw [← h, ← Mor.seq_push, i.hom_inv, Mor.aid_push]
  have p := hb.act_seq hc hb f g
  have q := hc.act_seq hb hc g f
  rw [i.hom_inv, hb.act_id] at p
  rw [i.inv_hom, hc.act_id] at q
  exact ⟨⟨_, _, p.symm, q.symm⟩, hb.comm hc f⟩

variable {I J : Type} {M : Machine I} {N : Machine J} [Serre.Available.{0}]
variable {U : UFrame I} {V : UFrame J} {p : Lamps M} {q : Lamps N}
variable {E : Ac.{0}} [Abel E]
variable (w : Wage U p Z) (w' : Wage V q Z)
variable (F : AF (bowl U p).C E) (G : AF (bowl V q).C E)
variable {X : Batch M.N} {Y : Batch N.N}

-- Pointwise fit: the same two widths, credit grade.
structure Coincide (x : Qty) (b : ℚ) (i : IsoA (F (meal U p X)) (G (meal V q Y))) :
    Prop where
  left : w.Full x X
  right : w'.Full x Y
  k (z) : Paints F G i (w.recipe.k x X z) (w'.recipe.k x Y z)
  cut : Paints F G i (w.cut x b X) (w'.cut x b Y)

namespace Coincide

variable {w w' F G} {x : Qty} {b : ℚ}
  {i : IsoA (F (meal U p X)) (G (meal V q Y))}
variable (h : Coincide w w' F G x b i)

lemma post {D : Ac.{0}} [Abel D] {A : AF E D} (a : A.Exact) (h : Coincide w w' F G x b i) :
    Coincide w w' (F.seq A) (G.seq A) x b (A.iso i) := by
  have step : ∀ S T, Paints F G i S T →
      Paints (F.seq A) (G.seq A) (A.iso i) S T := by
    intro S T st
    unfold Paints at *
    rw [a.rightExact.seq_sub, a.rightExact.seq_sub, ← st, a.sub_push]
    rfl
  exact ⟨h.left,h.right,fun z => step _ _ (h.k z), step _ _ h.cut⟩

variable [Measured E] (f : F.Scales 1) (g : G.Scales 1)

variable {X' : Batch M.N} {Y' : Batch N.N} {x' : Qty} {b' : ℚ}
variable {i' : IsoA (F (meal U p X')) (G (meal V q Y'))}
variable {u : Tape M X X'} {v : Tape N Y Y'}
variable (h' : Coincide w w' F G x' b' i')
variable (e : Clinks F G i i' (mealMap U p u) (mealMap V q v))

include h f g
include h' e in
lemma paid : w.Paid x b x' b' u ↔ w'.Paid x b x' b' v := by
  have k z := equal_ineq f.faithful_one g.faithful_one
    ((h.k z).push f.exact g.exact e) (h'.k z)
  have c := equal_ineq f.faithful_one g.faithful_one
    (h.cut.push f.exact g.exact e) h'.cut
  exact ⟨fun t => ⟨fun z => (k z).mp (t.sends z), c.mp t.carries⟩,
    fun t => ⟨fun z => (k z).mpr (t.sends z), c.mpr t.carries⟩⟩

variable [U.CI] [V.CI] [LengthComplete E] {z : Z}
variable {j : IsoA (F (w.recipe.total z x X).obj) (G (w'.recipe.total z x Y).obj)}
variable {j' : IsoA (F (w.recipe.total z x' X').obj) (G (w'.recipe.total z x' Y').obj)}
variable {l : IsoA (F (w.earns z x b X)) (G (w'.earns z x b Y))}
variable {l' : IsoA (F (w.earns z x' b' X')) (G (w'.earns z x' b' Y'))}

private lemma stitch_earns (z : Z) :
    ∃ j l, (∀ a, Clinks F G i j
      ((w.recipe.total z x X).β a) ((w'.recipe.total z x Y).β a)) ∧
      Clinks F G l j (w.insert z x b X) (w'.insert z x b Y) := by
  obtain ⟨_, a⟩ := h.left
  obtain ⟨_, c⟩ := h.right
  obtain ⟨j, hj⟩ := stitch (Pair.carry_assembly (a z) f) (Pair.carry_assembly (c z) g) i h.k
  have hs : Paints F G j (w.share z x b X) (w'.share z x b Y) := by
    rw [Wage.share_eq, Wage.share_eq]
    exact paint_sup f g (fun a => h.cut.push f.exact g.exact (hj a))
  have he : (F.map (w.insert z x b X) ≫ₐ j.hom).range = (G.map (w'.insert z x b Y)).range := by
    rw [Mor.range_seq, ← f.exact.sub_range, ← g.exact.sub_range,
      h.left.insert_range, h.right.insert_range]
    exact hs
  have mf := (f.exact.map_monic (w.insert_monic z x b X)).seq j.hom_monic
  have mg := g.exact.map_monic (w'.insert_monic z x b Y)
  exact ⟨j, mf.iso mg he, hj, (mf.iso_hom mg he).symm⟩

include h' e in
omit [LengthComplete E] in
private lemma natural
    (a : w.Paid x b x' b' u) (c : w'.Paid x b x' b' v)
    (m : ∀ t, Clinks F G i j ((w.recipe.total z x X).β t) ((w'.recipe.total z x Y).β t))
    (r : Clinks F G l j (w.insert z x b X) (w'.insert z x b Y))
    (m' : ∀ t, Clinks F G i' j' ((w.recipe.total z x' X').β t) ((w'.recipe.total z x' Y').β t))
    (r' : Clinks F G l' j' (w.insert z x' b' X') (w'.insert z x' b' Y')) :
    Clinks F G l l' (w.map z x b x' b' u) (w'.map z x b x' b' v) := by
  have s := a.accord h.left h'.left
  have t := c.accord h.right h'.right
  obtain ⟨_, bld⟩ := h.left
  have sq : Clinks F G j j' (w.acts z x x' (mealMap U p u)) (w'.acts z x x' (mealMap V q v)) := by
    unfold Clinks
    apply (Pair.carry_assembly (bld z) f).ext
    intro z₀
    have p := e.seq (m' z₀)
    rw [← s.comm, ← t.comm] at p
    unfold Clinks at m p
    rw [← Mor.seq_assoc, ← F.map_seq, p, ← Mor.seq_assoc _ j.hom, m,
      Mor.seq_assoc, G.map_seq]
  have d := r.seq sq
  rw [← s.insert, ← t.insert] at d
  unfold Clinks at d r'
  rw [F.map_seq, G.map_seq, Mor.seq_assoc, r',
    ← Mor.seq_assoc, ← Mor.seq_assoc] at d
  exact (g.exact.map_monic (w'.insert_monic ..)).cancel.mp d

end Coincide

variable {w w' F G} [U.CI] [V.CI] {n : ℕ}
variable {B : Cuisine.Box M n} {D : Cuisine.Box N n} {x : Vtx n → Qty} {b : Vtx n → ℚ}
variable [Measured E] (f : F.Scales 1) (g : G.Scales 1)
variable (i : ∀ v, IsoA (F (meal U p (B.obj v))) (G (meal V q (D.obj v))))
variable (h : ∀ v, Coincide w w' F G (x v) (b v) (i v))
variable (e : ∀ v t d, Clinks F G (i v) (i t)
  (mealMap U p (B.edge v t d)) (mealMap V q (D.edge v t d)))

include f g h e

private lemma stitch_complete [LengthComplete E] :
    w.Honors B x b ↔ w'.Honors D x b := by
  have p v t d := (h v).paid f g (h t) (e v t d)
  constructor
  · rintro ⟨a, d⟩
    have c v t u := (p _ _ _).mp (a v t u)
    refine ⟨c, fun z => ?_⟩
    choose j l m r using fun v => (h v).stitch_earns f g z
    exact (NoGap.clasp_iff f.exact f.faithful_one g.exact g.faithful_one l
      (fun v t u => (h v).natural f g (h t) (e v t u)
        (a v t u) (c v t u) (m v) (r v) (m t) (r t))).mp (d z)
  · rintro ⟨c, d⟩
    have a v t u := (p _ _ _).mpr (c v t u)
    refine ⟨a, fun z => ?_⟩
    choose j l m r using fun v => (h v).stitch_earns f g z
    exact (NoGap.clasp_iff f.exact f.faithful_one g.exact g.faithful_one l
      (fun v t u => (h v).natural f g (h t) (e v t u)
        (a v t u) (c v t u) (m v) (r v) (m t) (r t))).mpr (d z)

lemma honors_iff : w.Honors B x b ↔ w'.Honors D x b := by
  -- E needn't be complete; push the square one step further.
  let A := U.rankedDiag E
  have a : A.Scales 1 := U.rankedDiag_scales E
  refine stitch_complete (f.seq_one a) (g.seq_one a) _ (fun v => (h v).post a.exact) ?_
  intro v t d
  have sq := congrArg A.map (e v t d)
  rw [A.map_seq, A.map_seq] at sq
  exact sq

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge
