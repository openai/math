module

public import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Spine.Wind
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cabin

/-!
# Bridging cabin junctions to Winds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open LatticeModifications Costume Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
    {I : Type} {T : Theme I} {U : UFrame I}
    {x : Costume E S} {y : Yearly E T}

open ArithmeticShtukas.Tempest

@[instance_reducible]
def LatticeModifications.Armor.cabin (a : Armor) (v : a.View) : Cabin a.B.N a.B.S.Region :=
  ⟨(a.port v).sys,(a.ctrl v).Supports⟩

@[instance_reducible]
def LatticeModifications.Costume.Spine.cabin (s : x.Spine) (v : x.View) :=
  (x.a.cabin v).pull s.inc

namespace ArithmeticShtukas.Tempest

variable (s : x.Spine) (v : x.View) (t : ∀ i, (y i).Spine) (w : ∀ i, (y i).View)

structure Bridge where
  old : Cabin s.C x.B.S.Region
  new : ∀ i, Cabin (t i).C (y i).B.S.Region
  o : Gauge (s.cabin v) old
  n (i) : Gauge ((t i).cabin (w i)) (new i)
  z (i) : TFun s.C (t i).C
  sq (i) : TI (s.core.seq (z i)) (t i).core
  gust : Gust old (fun i => (new i).pull (z i))

namespace Bridge

variable {s v t w}
    (B : Bridge s v t w)

def nextGauge (i) :=
  (Gauge.unpack _ (B.z i) (t i).inc).thenMap ((B.n i).pull _)

@[instance_reducible]
def wind : s.Wind v t w :=
  ⟨B.z, B.sq, (B.gust.castWith B.o B.nextGauge).j⟩

structure Valid (U : UFrame I) : Prop where
  old : B.o.Good
  new : ∀ᶠ i in U.f, (B.n i).Good
  raw : B.gust.Valid U

namespace Valid

variable {B} (h : B.Valid U)
include h

theorem good_next : ∀ᶠ i in U.f, (B.nextGauge i).Good :=
  h.new.mono fun _ hi => (Gauge.good_unpack ..).thenMap (hi.pull _)

theorem wind : B.wind.Valid U :=
  Gust.valid_castWith h.raw h.old h.good_next

theorem guards {r d} (hg : B.gust.Guards U r d) : B.wind.Guards U r d :=
  fun _ => Gust.guards_castWith h.raw h.old h.good_next hg

end Valid

theorem tracks (X : K) (p : Sb ((x.eye v).eval (x.wire X)))
    (q : ∀ i, Sb (((y i).eye (w i)).eval ((y i).wire X))) :
    B.wind.Tracks X p q ↔
      B.gust.rel (B.o.send (((x.eye v).eval.map (s.through.app X).hom).pull p))
        (fun i => (B.n i).send ((((y i).eye (w i)).eval.map
          ((t i).inc.map ((B.sq i).app X).hom ≫ₐ ((t i).through.app X).hom)).pull (q i))) := by
  unfold Spine.Wind.Tracks
  have hh (i) : ((B.wind.align i).app X).hom =
      (t i).inc.map ((B.sq i).app X).hom ≫ₐ ((t i).through.app X).hom := by
    change (aid _ ≫ₐ _) ≫ₐ _ = _
    rw [Mor.aid_seq]
    rfl
  simp only [hh]
  rfl

end Bridge
end ArithmeticShtukas.Tempest
end OAI.NumberTheory.Langlands
