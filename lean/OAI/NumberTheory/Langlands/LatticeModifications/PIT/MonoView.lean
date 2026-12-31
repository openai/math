module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lease
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Step
public import OAI.NumberTheory.Langlands.ULPlan.Sub
public import OAI.NumberTheory.Langlands.AF.Scales

/-!
# Monochromatic view

An interface for readers that are concretely visible as a subobject
of the raw wire output in a step. Intended when the scalar is zero
and the low plate vanishes. We allow a reader's heart to be a
different model from the step.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

variable [Serre.Available.{0}]
variable {I D ι : Type} {M : Machine I}
variable (s : Station I) (h : Heading D ι) (o : Office M D) (r : Reader M D)

local notation "P" => Heart.plan s.U (fun i => Lamp.H (o.lamp i))

/-- Concrete view of reader values. Naturality for arrows sending
the high cuts into one another. -/
structure MonoView where
  see : AF r.heart.C (P).cat
  scales : see.Scales 1
  ok {x} (a : Valuable s h x) : (P).ok (o.obj x.box)
  ι {x} (a : Valuable s h x) : Mor (see (r.obj x)) ((P).obj (o.obj x.box) (ok a))
  monic {x} (a : Valuable s h x) : (ι a).Monic
  room {x} (a : Valuable s h x) :
    (ι a).range = (P).sub _ (o.room x false)
  claim {x} (a : Valuable s h x) (b : Receipts M x.box) :
    Receipts.Valid s.U b →
      (ι a).range = (P).sub _ ((o.rate x false).claim b)
  natural {x y} (a : Valuable s h x) (b : Valuable s h y) (f : MX M x.box y.box) :
    let g := (P).map ((P).obj _ (ok a)) ((P).obj _ (ok b)) (o.map f)
    g.push (ι a).range ≤ (ι b).range →
      see.map (r.map x y f) ≫ₐ ι b = ι a ≫ₐ g
  lease {x y} (a : Valuable s h x) (b : Valuable s h y) (f : MX M x.box y.box) :
    (o.lease s).pass false x y f →
      ((P).map ((P).obj _ (ok a)) ((P).obj _ (ok b)) (o.map f)).push (ι a).range ≤ (ι b).range

namespace MonoView

variable {s h o r} (v : MonoView s h o r) {x y : Sheet M.N D}

abbrev glow (a : Valuable s h x) := (P).obj _ (v.ok a)
abbrev fire (a : Valuable s h x) (b : Valuable s h y) (f : MX M x.box y.box) :=
  (P).map (v.glow a) (v.glow b) (o.map f)

lemma lease_natural (a : Valuable s h x) (b : Valuable s h y) (f : MX M x.box y.box)
    (hf : (o.lease s).pass false x y f) :
    v.see.map (r.map x y f) ≫ₐ v.ι b = v.ι a ≫ₐ v.fire a b f :=
  v.natural a b f (v.lease a b f hf)

/-- The value is the whole wire output on all live swarms. -/
def Whole : Prop := ∀ {x} (a : Valuable s h x), (v.ι a).IsIso

variable {v}

lemma natural_full (a : Valuable s h x) (b : Valuable s h y) (f : MX M x.box y.box)
    (hb : (v.ι b).IsIso) :
    v.see.map (r.map x y f) ≫ₐ v.ι b = v.ι a ≫ₐ v.fire a b f := by
  apply v.natural
  rw [Mor.epic_iff_range.mp hb.epic]
  exact le_top

lemma Whole.natural (hv : v.Whole)
    (a : Valuable s h x) (b : Valuable s h y) (f : MX M x.box y.box) :
    v.see.map (r.map x y f) ≫ₐ v.ι b = v.ι a ≫ₐ v.fire a b f :=
  natural_full a b f (hv b)

end MonoView
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
