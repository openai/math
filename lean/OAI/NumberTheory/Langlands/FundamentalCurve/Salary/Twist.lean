module

import Mathlib.Tactic.LinearCombination
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Accounting
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Polish
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Sq.SqLength

/-!
# Twisting fees by signed length
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Salary

open Down
open scoped Ac

variable {G : Ac} [Abel G] {J : Type} (S : Atelier G J) {X Y : G}

/-- Signed length given by its two parts. -/
structure Toll (G : Ac) [Abel G] where
  p : Length G ℝ
  n : Length G ℝ

variable (t : Toll G)

def Toll.tax (U : Sb X) : ℝ := t.p.sb U - t.n.sb U

private lemma Toll.graph (f : Mor X Y) :
    t.tax f.graph = t.tax (⊤ : Sb X) := by
  rw [← bip.range_graph, tax, tax, Length.sb_top, Length.sb_top]
  exact congrArg₂ _ (t.p.rk_monic (bip.monic_graph _)) (t.n.rk_monic (bip.monic_graph _))

private lemma len_rel (ℓ : Length G ℝ) (q : Sq X Y) :
    ℓ.sb q.rel = ℓ.sb q.hi := by
  conv_lhs => rw [← q.span_proj]
  exact ℓ.rk_monic (f := bip.lift q.hi.incl q.proj)
    (Mor.Monic.of_seq (g := bip.fst) (by rw [bip.lift_fst]; exact q.hi.incl_monic))

private lemma Toll.rel (q : Sq X Y) :
    t.tax q.rel = t.tax q.hi := by
  rw [tax, len_rel, len_rel, tax]

private lemma Toll.parts (q : Sq X Y) :
    t.tax q.rel = t.tax q.lo + t.tax (⊤ : Sb Y) := by
  rw [t.rel, tax, tax, tax, q.sb_hi, q.sb_hi, Length.sb_top, Length.sb_top]
  ring

private lemma Toll.isom (e : IsoA X Y) (U : Sb X) :
    t.tax (e.hom.push U) = t.tax U := by
  rw [tax, t.p.sb_push_monic e.hom_monic, t.n.sb_push_monic e.hom_monic, tax]

/-- Signed length perturbs every test, without changing saturation. -/
@[instance_reducible] def twist : Atelier G J where
  M := S.M
  nil := S.nil
  plus := S.plus
  tr := S.tr
  d j _ x U := S.d j x U + t.tax U
  d_bot j _ x := by simp [Toll.tax, S.d_bot]
  d_super j _ x U V := by
    unfold Toll.tax
    linear_combination S.d_super j x U V - t.p.modular U V + t.n.modular U V
  d_plus j _ _ x y U V := by
    rw [S.d_plus, Toll.tax, Toll.tax, Toll.tax, Length.sb_prod, Length.sb_prod]; ring
  d_swap j _ _ x y U := by rw [S.d_swap, t.isom]
  d_assoc j _ _ _ x y z U := by rw [S.d_assoc, t.isom]
  d_diag j _ x := by rw [t.graph]; gcongr; exact S.d_diag ..
  detect x y f := by
    simp only [t.graph, add_le_add_iff_right]
    exact S.detect x y f
  sat x q := by
    obtain ⟨y,h⟩ := S.sat x q
    refine ⟨y, fun j ↦ ⟨?_, ?_⟩⟩
    · rw [t.rel, (h j).1]
    · rw [(h j).2, t.parts]; ring

lemma twist_d (j : J) (x : S.M X) (U) :
    (twist S t).d j x U = S.d j x U + t.tax U := rfl

instance twist_tame [S.Tame] : (twist S t).Tame where
  bdd j X x := by
    obtain ⟨c,h⟩ := Atelier.Tame.bdd (S := S) j x
    exact ⟨c + t.p X, fun U ↦ add_le_add (h U)
      (sub_le_iff_le_add.mpr (le_add_of_le_of_nonneg (t.p.sb_le U) (t.n.sb_nonneg U)))⟩

variable {S}

lemma twist_sound {x : S.M X} {y : S.M Y} {f : Mor X Y} (h : S.Sound x y f) :
    (twist S t).Sound x y f := by
  apply (Atelier.good_iff ..).mpr
  rw [twist_d, twist_d, t.graph, add_le_add_iff_right]
  exact (Atelier.good_iff ..).mp h

lemma twist_iso {x : S.M X} {y : S.M Y} {e : IsoA X Y}
    (h : S.Iso S.tr x y e) : (twist S t).Iso (twist S t).tr x y e :=
  ⟨twist_sound t h.hom, twist_sound t h.inv⟩

lemma twist_sub {x : S.M X} {y : S.M Y} {f : Mor X Y}
    (h : S.Sub S.tr x y f) : (twist S t).Sub (twist S t).tr x y f where
  good := twist_sound t h.good
  monic := h.monic
  degree := by
    rw [twist_d, twist_d]
    refine congrArg₂ _ h.degree ?_
    rw [← f.push_top, Toll.tax, Toll.tax, t.p.sb_push_monic h.monic, t.n.sb_push_monic h.monic]

lemma twist_part {x : S.M X} {y : S.M Y} {q : Sq X Y}
    (h : S.Part x y q) : (twist S t).Part x y q := by
  change (S.proto _).Sat .. at h
  constructor
  · exact EReal.coe_ne_bot _
  · have hl := h.left
    rw [S.proto_d, S.proto_d] at hl
    rw [Atelier.proto_d, Atelier.proto_d, twist_d, twist_d, t.rel]
    exact congrArg _ (congrArg₂ _ (EReal.coe_eq_coe_iff.mp hl) rfl)
  · have hr := h.right
    rw [S.proto_d, S.proto_d, S.proto_d, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hr
    rw [Atelier.proto_d, Atelier.proto_d, Atelier.proto_d, twist_d, twist_d, twist_d,
      t.parts, ← EReal.coe_add, EReal.coe_eq_coe_iff, ← add_add_add_comm]
    exact congrArg₂ _ hr rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Salary
