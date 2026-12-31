module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Hub
public import OAI.NumberTheory.Langlands.RankLimit
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Pivot utilities
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Filter Topology

namespace Pivot

variable {I : Type} {U : UFrame I}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
variable {D : Ac.{0}} [Abel D] [Tensor D] [Measured D]
variable {h : Hub U C D}
variable {X Y Z : I → C} {A B E : D}
variable (p : Pivot h X A) (q : Pivot h Y B) (r : Pivot h Z E)

def tie (f : ∀ i, Mor (X i) (Y i)) : Mor p.path q.path :=
  (pathPlan U C).seqMor _ _ f

def tape (u : ∀ i, Sb (X i)) : Sb p.path :=
  (pathPlan U C).seqSub _ u

lemma eval_tie (f : ∀ i, Mor (X i) (Y i)) (i : I) :
    ((pathPlan U C).eval i).map (p.tie q f) = f i := rfl

lemma eval_tape (u : ∀ i, Sb (X i)) (i : I) :
    ((pathPlan U C).eval i).sub (p.tape u) = u i :=
  (pathPlan U C).eval_seqSub ..

lemma map_eq (f : ∀ i, Mor (X i) (Y i)) :
    p.map q f = p.e.inv ≫ₐ h.g.map (p.tie q f) ≫ₐ q.e.hom := rfl

lemma cut_eq (u : ∀ i, Sb (X i)) :
    p.cut u = p.e.hom.push (h.g.sub (p.tape u)) := rfl

lemma map_aid : p.map p (fun _ => aid _) = aid _ := by
  have e : p.tie p (fun _ => aid _) = aid _ := rfl
  rw [map_eq, e, AF.map_aid, Mor.aid_seq, IsoA.inv_hom]

lemma map_seq (f : ∀ i, Mor (X i) (Y i)) (g : ∀ i, Mor (Y i) (Z i)) :
    p.map q f ≫ₐ q.map r g = p.map r (fun i => f i ≫ₐ g i) := by
  have e : p.tie r (fun i => f i ≫ₐ g i) = p.tie q f ≫ₐ q.tie r g := rfl
  rw [map_eq, map_eq, map_eq, e, AF.map_seq,
    Mor.seq_assoc, Mor.seq_assoc, ← Mor.seq_assoc q.e.hom, IsoA.hom_inv, Mor.aid_seq,
    ← Mor.seq_assoc (h.g.map _)]

lemma map_zero : p.map q (fun _ => 0) = 0 := by
  have e : p.tie q (fun _ => 0) = 0 := rfl
  rw [map_eq, e, AF.map_zero, Mor.zero_seq, Mor.seq_zero]

lemma map_add (f g : ∀ i, Mor (X i) (Y i)) :
    p.map q (fun i => f i + g i) = p.map q f + p.map q g := by
  have e : p.tie q (fun i => f i + g i) = p.tie q f + p.tie q g := rfl
  rw [map_eq, map_eq, map_eq, e, AF.map_add, Mor.add_seq, Mor.seq_add]

lemma cut_push (f : ∀ i, Mor (X i) (Y i)) (u : ∀ i, Sb (X i)) :
    q.cut (fun i => (f i).push (u i)) = (p.map q f).push (p.cut u) := by
  have e : q.tape (fun i => (f i).push (u i)) = (p.tie q f).push (p.tape u) := by
    apply (pathPlan U C).seq_sb_ext
    intro i
    rw [((pathPlan U C).eval_exact i).sub_push, eval_tie, eval_tape, eval_tape]
  rw [cut_eq, cut_eq, map_eq, e, h.exact.sub_push,
    Mor.seq_push, ← Mor.seq_push p.e.hom, IsoA.hom_inv, Mor.aid_push, Mor.seq_push]

lemma cut_pull (f : ∀ i, Mor (X i) (Y i)) (u : ∀ i, Sb (Y i)) :
    p.cut (fun i => (f i).pull (u i)) = (p.map q f).pull (q.cut u) := by
  have e : p.tape (fun i => (f i).pull (u i)) = (p.tie q f).pull (q.tape u) := by
    apply (pathPlan U C).seq_sb_ext
    intro i
    rw [((pathPlan U C).eval_exact i).sub_pull, eval_tie, eval_tape, eval_tape]
  rw [cut_eq, cut_eq, map_eq, e, h.exact.sub_pull,
    Mor.seq_pull, Mor.seq_pull, q.e.hom_monic.pull_push]
  have z (a) : p.e.inv.pull a = p.e.hom.push a := by
    rw [← p.e.hom_monic.pull_push a]
    rw [← Mor.seq_pull, IsoA.inv_hom, Mor.aid_pull, p.e.hom_monic.pull_push]
  rw [z]

lemma cut_top : p.cut (fun _ => ⊤) = ⊤ := by
  have e : p.tape (fun _ => ⊤) = ⊤ := map_top ((pathPlan U C).seqSub _)
  rw [cut_eq, e, AF.sub_top, Mor.push_top, p.e.hom_epic.range]

lemma cut_bot : p.cut (fun _ => ⊥) = ⊥ := by
  have e : p.tape (fun _ => ⊥) = ⊥ := map_bot ((pathPlan U C).seqSub _)
  rw [cut_eq, e, AF.sub_bot, Mor.push_bot]

lemma cut_sup (u v : ∀ i, Sb (X i)) :
    p.cut (fun i => u i ⊔ v i) = p.cut u ⊔ p.cut v := by
  have e : p.tape (fun i => u i ⊔ v i) = p.tape u ⊔ p.tape v :=
    map_sup ((pathPlan U C).seqSub _) _ _
  rw [cut_eq, cut_eq, cut_eq, e, h.exact.sub_sup, Mor.push_sup]

lemma cut_inf (u v : ∀ i, Sb (X i)) :
    p.cut (fun i => u i ⊓ v i) = p.cut u ⊓ p.cut v := by
  have e : p.tape (fun i => u i ⊓ v i) = p.tape u ⊓ p.tape v :=
    map_inf ((pathPlan U C).seqSub _) _ _
  rw [cut_eq, cut_eq, cut_eq, e, h.exact.sub_inf]
  exact map_inf p.e.sub _ _

lemma rk_cut (u : ∀ i, Sb (X i)) :
    Tendsto (fun i => rk (u i)) U.f (𝓝 (rk (p.cut u))) := by
  rw [cut_eq, Sb.rk_eq, (len D).sb_push_monic p.e.hom_monic]
  have e : (len D).sb (h.g.sub (p.tape u)) = len D (h.g (p.tape u).obj) :=
    (len D).rk_monic (h.exact.map_monic (p.tape u).incl_monic)
  rw [e]
  refine (h.scale _).congr (fun i => ?_)
  have z : rk (((pathPlan U C).eval i).sub (p.tape u)) =
      len C ((pathPlan U C).eval i (p.tape u).obj) :=
    (len C).rk_monic (((pathPlan U C).eval_exact i).map_monic (p.tape u).incl_monic)
  rw [eval_tape] at z
  exact z.symm

def limit : RankLimit U (fun i => Sb (X i)) (fun _ => 1) (Sb A) where
  toFun := p.cut
  map_top' := p.cut_top
  map_bot' := p.cut_bot
  map_sup' := p.cut_sup
  map_inf' := p.cut_inf
  nonneg := Eventually.of_forall fun _ => zero_le_one
  tendsto_rk' u := by
    simpa only [one_mul] using (p.rk_cut u)

end Pivot

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
