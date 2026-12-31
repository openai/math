module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Plan.Table
public import OAI.NumberTheory.Langlands.AF.SaturatedEmbedding
import OAI.NumberTheory.Langlands.LatticeModifications.Ops

/-!
# Payment through saturated comparisons
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Tag Cuisine
variable {I : Type} {M : Machine I} [Serre.Available.{0}]
    {s : PIT.Station I} {v : Viewer M} {Z : Type} [GeneralizedBooleanAlgebra Z]

variable {C : Ac.{0}} [Abel C] {F : AF (bowl s.U v.lamp).C C}
    {p : Plan s v Z} {i : ℕ} {z : Z} {a : Bool}

lemma act_transfer (sat : F.SaturatedEmbedding)
    {x y : Qty} {A A'} {f : Tape M A A'}
    {V W : Tag C Z} (l : Pin V ((p.tag i z x A).post F))
    (r : Pin W ((p.tag i z y A').post F))
    (lp : l.hom.Paid) (rp : r.hom.Paid)
    {e : Move V W} (h : e.Paid)
    (comm : e.v ≫ₐ r.v.hom = l.v.hom ≫ₐ F.map (mealMap s.U v.lamp f)) :
    (p.move i z x y f).Paid := by
  let V₀ := p.tag i z x A
  let W₀ := p.tag i z y A'
  obtain ⟨g,hg⟩ := sat.full (X := V₀.x) (Y := W₀.x) (l.x.inv ≫ₐ e.x ≫ₐ r.x.hom)
  apply Classical.epsilon_spec (p := fun g => ∀ a,
    V₀.β a ≫ₐ g = mealMap s.U v.lamp f ≫ₐ W₀.β a)
  refine ⟨g,fun a => ?_⟩
  apply sat.faithful
  rw [F.map_seq,F.map_seq]
  apply l.v.hom_epic.cancel.mp
  have pl : V.β a ≫ₐ l.x.hom = l.v.hom ≫ₐ F.map (V₀.β a) := lp a
  have pr : W.β a ≫ₐ r.x.hom = r.v.hom ≫ₐ F.map (W₀.β a) := rp a

  rw [← Mor.seq_assoc, ← pl, Mor.seq_assoc,hg]
  rw [← Mor.seq_assoc l.x.hom,l.x.hom_inv, Mor.aid_seq]
  rw [← Mor.seq_assoc,h,Mor.seq_assoc,pr,← Mor.seq_assoc,comm,Mor.seq_assoc]
