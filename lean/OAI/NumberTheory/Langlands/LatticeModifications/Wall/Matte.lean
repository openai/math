module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TieLoom
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Climate
public import OAI.NumberTheory.Langlands.WallPolicy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RigBunker

/-! # Matte coating

A loom can be prepared on a farm after which all its prices can
always be resolved simultaneously on a refinement.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.CategoryTheory AG Space Crewed

variable {R : Roster} {S : Shape R} {O P Q : Layer S}

lemma Farm.Climate.clear {X : Farm O} (c : X.Climate) : X.Clear where
  chart := c.charted
  airy := c.fresh.toAiry
  dense := c.dense

def Shiny {k : Type} [Field k] {U V : Space k} (f : V ⟶ U) (I : QIdeal U) : Prop :=
  ∃ D : QIdeal.Stamp V, D.ideal = I.pull f

lemma Shiny.pull {k : Type} [Field k] {U V W : Space k} {f : V ⟶ U} {I : QIdeal U}
    (h : Shiny f I) (g : W ⟶ V) : Shiny (g ≫ f) I := by
  obtain ⟨D,e⟩ := h
  exact ⟨D.pull g,congrArg (fun I => QIdeal.pull I g) e⟩

namespace Loom
variable {X : Farm O} {Y : Farm P} {Z : Farm Q} {B I : Type*}

def Shines (w : Loom X B I) {U} (f : U ⟶ X.space) : Prop :=
  ∀ b i, Shiny f (w.reed b i).ideal

lemma Shines.pull {w : Loom X B I} {U V : Space R.k} {f}
    (h : w.Shines f) (g : V ⟶ U) : w.Shines (g ≫ f) := fun b i => (h b i).pull g
lemma Works.finite [LinearOrder I] [Finite B] [Finite I]
    {w : Loom X B I} {l} {r : X.Ladder} {a} (h : w.Works l r a) :
    ∃ s : Set (QIdeal X.space), s.Finite ∧ (∀ J ∈ s, a.Pure J) ∧
      ∀ {U : Space R.k} (f : U ⟶ X.space), (∀ J ∈ s, Shiny f J) → w.Shines f :=
  ⟨_,Set.finite_range (fun p : B × I => (w.reed p.1 p.2).ideal),
    by rintro _ ⟨p,rfl⟩; exact (h.etched p.1 p.2).pure,
    fun _ all b i => all _ ⟨(b,i),rfl⟩⟩

end Loom

/-- Prepare a matte finish in which every needed ideal can be polished. -/
class MatteAPI (S : Shape R) : Prop where
  base {O : Layer S} {X : Farm O} {d : ℕ} : X.Climate → X.Day d → X.ClearBase
  prepare {O : Layer S} {X : Farm O} : X.Climate →
    ∀ {ok}, Control X.Test ok →
    ∃ a : X.Accent, a.Nice ∧
      ∀ (s : Set (QIdeal X.space)), s.Finite → (∀ I ∈ s, a.Pure I) →
        ∃ Z : X.job.Lift, Z.Noble ∧ ok Z ∧ ∀ I ∈ s, Shiny Z.map I

class RigMatteAPI (S : Shape R) : Prop extends MatteAPI S where
  climate {A : Ordnance S} (X : A.Rig) : X.farm.Climate
  rig {A : Ordnance S} (X : A.Rig) :
    ∃ a : X.farm.Accent, a.Nice ∧
      ∀ (s : Set (QIdeal X.farm.space)), s.Finite → (∀ I ∈ s, a.Pure I) →
        ∃ (Y : A.Rig) (f : X.Arrow Y), ∀ I ∈ s, Shiny f.map.map I

alias Farm.Climate.clearBase := MatteAPI.base

lemma MatteAPI.weave [MatteAPI S] [LoomAPI S]
    {X : Farm O} (c : X.Climate) {d} (day : X.Day d)
    {ok} (ctrl : Control X.Test ok) (r : X.Ladder)
    {B I : Type} [Finite B] [Nonempty B] [LinearOrder I] [Finite I]
    {l : Lace X.special.gd B I} (v : l.Valid) :
    ∃ (a : X.Accent) (w : Loom X B I), w.Works l r a ∧
      ∃ Z : X.job.Lift, Z.Noble ∧ ok Z ∧ w.Shines Z.map := by
  obtain ⟨a,ha,p⟩ := MatteAPI.prepare c ctrl
  obtain ⟨w,h⟩ := LoomAPI.weave (c.clearBase day) r a ha v
  obtain ⟨s,f,n,g⟩ := h.finite
  obtain ⟨Z,m,k,b⟩ := p s f n
  exact ⟨a,w,h,Z,m,k,g _ b⟩

lemma RigMatteAPI.weave [RigMatteAPI S] [LoomAPI S]
    {A : Ordnance S} {X : A.Rig} {d} (day : X.farm.Day d) (r : X.farm.Ladder)
    {B I : Type} [Finite B] [Nonempty B] [LinearOrder I] [Finite I]
    {l : Lace X.farm.special.gd B I} (v : l.Valid) :
    ∃ (a : X.farm.Accent) (w : Loom X.farm B I), w.Works l r a ∧
      ∃ (Y : A.Rig) (f : X.Arrow Y), w.Shines f.map.map := by
  obtain ⟨a,ha,p⟩ := RigMatteAPI.rig X
  obtain ⟨w,h⟩ := LoomAPI.weave ((RigMatteAPI.climate X).clearBase day) r a ha v
  obtain ⟨s,f,n,g⟩ := h.finite
  obtain ⟨Y,m,k⟩ := p s f n
  exact ⟨a,w,h,Y,m,g _ k⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
