module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.ReloadAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Level
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee
import OAI.NumberTheory.Langlands.IntegerDb

/-! # Negative readings -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open Emission Supply PIT

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m} {g : Focus O} {e : Spool f U}
variable {a : O.Scope}

abbrev Dry {C : TriCat.{0}} (P : Price C) := P.Ioc (-(1/2)) (-(1/2)+1)
omit [Serre.Available] [Db.Law] in
lemma dry {C : DGCat.{0}} [Stable C] (P : Price C.triCat) {x y}
    (h : Dry P x) (g : Dry P y) : C.NoNeg x y :=
  P.noNeg_heart ⟨x,h⟩ ⟨y,g⟩

def Washed (O : Objective (f.years I) U F m) : Prop :=
  ∃ z ∈ O.L.tube, Dry (O.venue.P.price z) O.seed

omit [Db.Law] in
lemma washed [CastLaw] [CanvasLaw] [DayLaw] {p s d}
    (h : (f.years I).Age U p s d F m) (c) :
    Washed (f.bare U F m c) := by
  obtain ⟨z,hz,j⟩ := h.prod.valid.tiny c Unit (fun _ => (f.bare U F m c).root)
    (show 0 < 1/2 by norm_num)
  refine ⟨z,hz,?_⟩
  unfold Dry
  rw [show -(1/2:ℝ)+1 = 1/2 by norm_num]
  exact j ()

variable (k : Mount e g)
lemma dry_patrons {z} (hz : z ∈ O.L.tube) (h : Dry (O.venue.P.price z) O.seed)
    (v) : Dry (O.venue.P.price z) (k.patrons v) :=
  let a := k.billboard.choose_spec.revel.factor v hz
  ⟨a.high h.1,a.low h.2⟩

lemma washed_patrons (h : Washed O) (v w) :
    O.venue.C.NoNeg (k.patrons v) (k.patrons w) := by
  obtain ⟨_,z,j⟩ := h
  exact dry _ (dry_patrons k z j v) (dry_patrons k z j w)

lemma Reload.washed {k : Mount e g} {d : O.Acc} {r : Lens g} {u : a.Open}
    (s : Reload d k r u) (h : Washed O) (v w) :
    O.future.cat.NoNeg (s.reel.acc (k.patrons v)) (s.reel.acc (k.patrons w)) := by
  obtain ⟨z,hz,j⟩ := h
  have a := (s.displays z hz).acc
  have b := dry_patrons k hz j
  exact dry _ ⟨a.high (b v).1,a.low (b v).2⟩ ⟨a.high (b w).1,a.low (b w).2⟩

lemma live_plate (i : a.Eye) (v) :
    g.gauge.Y.metal.price.Icc 0 0 ((g.picture i.p).obj (k.patrons v)) := by
  obtain ⟨_,b⟩ := k.billboard
  let P := g.gauge.Y.metal.price
  have h := g.sure i.p O.root i.live
  let t := (b.displays i.p).some.move O.seed v
  exact ⟨fun _ l => P.high_iso ((b.factor v).high (h.1 l))
    ⟨t.hom,t.inv,t.hom_inv,t.inv_hom⟩,
    P.low_iso ((b.factor v).low h.2) ⟨t.hom,t.inv,t.hom_inv,t.inv_hom⟩⟩

lemma dry_plate (i : a.Eye) (v) :
    Dry g.gauge.Y.metal.price ((g.picture i.p).obj (k.patrons v)) :=
  ⟨(live_plate k i v).1 (by norm_num),
    g.gauge.Y.metal.price.low_mono (live_plate k i v).2 (by norm_num)⟩

lemma washed_plate (i j : a.Eye) (v w) :
    g.gauge.Y.metal.C.NoNeg ((g.picture i.p).obj (k.patrons v))
      ((g.picture j.p).obj (k.patrons w)) :=
  dry _ (dry_plate ..) (dry_plate ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
