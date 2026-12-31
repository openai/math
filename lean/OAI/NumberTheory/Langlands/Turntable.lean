module

public import OAI.NumberTheory.Langlands.EN.Socket
public import OAI.CategoryTheory.Langlands.HarmGP
public import OAI.NumberTheory.Langlands.EN.HeatGrade
import OAI.NumberTheory.Langlands.EN.Socket.View

/-!
Good windows via heat-grades. All static horizontal arrows are good
in a window of moving harmonic height: evaluate at a fixed maximum
height and trim down. This includes piecewise projectors.
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.Arrows.Scene.Windows

lemma trim_graph {C : Ac.{0}} {S : Scene C} (W : S.Windows)
    {X Y : C} (f : Mor (W.inc X) (W.inc Y))
    {a b} (h : a ≤ b) :
    W.trim a b 0 ((W.dual b).graphSb ((W.eval b).map f)) =
      (W.dual a).graphSb ((W.eval a).map f) := by
  let g : Mor (W.inc (bip X Y)) (W.inc Y) :=
    W.inc.map bip.fst ≫ₐ f - W.inc.map bip.snd
  have e t : (W.dual t).graphSb ((W.eval t).map f) = ((W.eval t).map g).ker := by
    dsimp only [g]
    rw [AF.map_sub, AF.map_seq, eval_map_inc, eval_map_inc]
    ext; simp [sub_eq_zero]
  rw [e, e, W.trim_ker h]

end OAI.NumberTheory.Langlands.Arrows.Scene.Windows

namespace OAI.NumberTheory.Langlands.EN

variable {K : LabelKit} {G : Geo K} [Env] [Control G] [Split G]
  {Ω : Type} {H : Submodule ℝ (Ω → ℝ)}

/-- Moving-window data. -/
structure Spin (H : Submodule ℝ (Ω → ℝ)) where
  h : Ω → ℝ
  mem : h ∈ H
  nn : ∀ i, 0 ≤ h i

namespace Spin

open CategoryTheory.Langlands

open Arrows.Scene.Windows

variable (p : Spin H) (S : Socket G) (j : JAction G H) {X Y : S.plan.rows}

def Good (u : ∀ i, Sb (S.W.dual (p.h i) X)) : Prop :=
  j.EmGood (A := S.plan.label X) fun i => S.W.read _ (u i)

lemma view_iff {A : ALab K} (w : S.plan.Wire A)
    (u : ∀ i, Sb (S.W.dual (p.h i) w.row)) :
    p.Good S j u ↔ j.EmGood (fun i => S.view _ w (u i)) := by
  simp only [JAction.EmGood,S.state_view,j.push_iff]
  rfl

lemma mass (X) : (fun i => len _ (S.W.dual (p.h i) X)) ∈ H := by
  have m := H.smul_mem (rate G (S.plan.label X).lab) p.mem
  convert m using 1
  funext i
  refine (S.len_box _ (S.plan.wire X)).trans ?_
  rw [max_eq_right (p.nn i),mul_comm]
  rfl

omit [Env] [Control G] [Split G] in
include j in
lemma peak : ∃ t, 0 ≤ t ∧ ∀ i, p.h i ≤ t := by
  obtain ⟨a,ha⟩ := (j.bounded_mem p.mem).upper
  exact ⟨_, le_max_right a 0, fun i => (ha i).trans (le_max_left ..)⟩

variable [HeatGrade]

lemma inf_sup {u v : ∀ i, Sb (S.W.dual (p.h i) X)} (hu : p.Good S j u) (hv : p.Good S j v)
    (hr : (fun i => (len S.W.D).sb (u i ⊓ v i)) ∈ H) :
    p.Good S j (fun i => u i ⊓ v i) ∧ p.Good S j (fun i => u i ⊔ v i) := by
  obtain ⟨t,ht,bt⟩ := p.peak j
  let w := S.plan.wire X
  rw [view_iff _ _ _ w] at hu hv
  rw [view_iff _ _ _ w, view_iff _ _ _ w]
  have b (i) (x : Sb (S.W.dual (p.h i) X)) :
      S.view _ w x ∈ Set.Icc 0 (Em.c G _ t) :=
    ⟨S.view_nonneg .., (S.view_le ..).trans (Em.c_le_c _ _ (max_le ht (bt i)))⟩
  simp only [S.view_inf,S.view_sup]
  apply j.inf_sup hu hv ht (fun i => b i _) (fun i => b i _)
  simp only [← S.view_inf,S.rk_view]
  exact hr

lemma static (f : Mor (S.W.inc X) (S.W.inc Y)) :
    p.Good S j (fun i => (S.W.dual (p.h i)).graphSb ((S.W.eval (p.h i)).map f)) := by
  let w := S.plan.wire (bip X Y)
  rw [view_iff _ _ _ w]
  obtain ⟨t,ht,bt⟩ := p.peak j
  let g (a) : Sb (S.W.dual a (bip X Y)) :=
    (S.W.dual a).graphSb ((S.W.eval a).map f)
  let z := S.view t w (g t)
  have eq (i) :
      S.view _ w (g (p.h i)) = z ⊓ Em.c G _ (p.h i) := by
    unfold g
    rw [← S.W.trim_graph _ (bt i), S.view_trim _ (.rise (bt i)), shift_zero,
      max_eq_right (p.nn i)]
  refine j.em_congr (j.inf_sup (j.em_const z) (j.em_c _ p.mem) ht ?_ ?_ ?_).1
    (fun i => (eq i).symm)
  · intro
    exact ⟨S.view_nonneg .., (S.view_le ..).trans (Em.c_le_c _ _ (max_le ht le_rfl))⟩
  · intro i
    exact ⟨by rw [← Em.c_zero]; exact Em.c_le_c _ _ (p.nn i), Em.c_le_c _ _ (bt i)⟩
  · simp only [← eq,S.rk_view,g,HarmGP.len_graph]
    exact p.mass S X

def gp : HarmGP (fun i => S.W.dual (p.h i)) H where
  Good := p.Good S j
  mass := p.mass S
  bot X := by
    rw [p.view_iff S j (S.plan.wire X)]
    simp only [S.view_bot]; exact j.em_const _
  top X := by
    rw [p.view_iff S j (S.plan.wire X)]
    simp only [S.view_top,max_eq_right (p.nn _)]
    exact j.em_c _ p.mem
  prod_iff {X Y} u v := by
    rw [p.view_iff S j ((S.plan.wire X).prod (S.plan.wire Y)),
      p.view_iff S j (S.plan.wire X), p.view_iff S j (S.plan.wire Y)]
    simp only [S.view_prodSb]; exact j.pair_iff ..
  inf a b c := (p.inf_sup S j a b c).1
  sup a b c := (p.inf_sup S j a b c).2
  graph f := p.static S j (S.W.inc.map f)

end Spin
end OAI.NumberTheory.Langlands.EN
