module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Chord
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Shed
public import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Stamp
import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Weave

/-!
# Weaving tuned ribbons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place

open CategoryTheory.Langlands
open Filter
open scoped _root_.Topology Ac
open Tone Mirror Supply
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K} {B : Backdrop}
variable {F : TFun B.N (FB C)} {g : Gear} {k : Clef g C} {w : TFun B.N.op g.N}
    {r : Foundry B S}
    {u v t : Sigils}

variable [LengthComplete C] [GenericKit.{0}]

open ArithmeticShtukas

abbrev mergedCut (F : TFun B.N (FB C)) (h : CatWords u v t)
    (x : Sb (gen C (F (B.wire S u)))) (y : Sb (gen C (F (B.wire S v)))) :
    Sb (gen C (F (B.wire S t))) :=
  shed_merge (S := S) (R := B.rates) h (B.rep.seq F.core) x y

omit [StarTensor C] [WindowTensor C] in
lemma push_merge_inv (h : CatWords u v t)
    (x : Sb (gen C (F (B.wire S u)))) (y : Sb (gen C (F (B.wire S v)))) :
    ((gen C).map (merge F h).inv).push (mergedCut F h x y) = x.tensor y := by
  let R : KitRep B.K (FB C) := B.rep.seq F.core
  let G := gen C
  let i := R.tensIso (B.Addr S u) (B.Addr S v)
  let j := R.gate (stack.merge (tagset B S) h)
  have k : mergedCut F h x y = (G.map (i.hom ≫ₐ j.hom)).push (x.tensor y) := by
    rw [G.map_seq]
    change (G.map j.hom).push ((aid _ ≫ₐ G.map i.hom).push (x.tensor y)) = _
    rw [Mor.aid_seq,Mor.seq_push]
  rw [k]
  let e := merge (S := S) F h
  change (G.map e.inv).push ((G.map e.hom).push _) = _
  rw [← Mor.seq_push, ← G.map_seq, IsoA.hom_inv, G.map_aid, Mor.aid_push]


variable [Subsingleton (Eval C)] (a : Calibrates F r) (σ : TI (peer k w) F)

abbrev lyre (u : Sigils) : Epic.Stamp g (w (r.lib.v u)) (F (B.wire S u)) :=
  (chord a σ u).stamp

omit [LengthComplete C] [GenericKit] in
lemma lyre_factor (u) : (lyre a σ u).factor = (B.fuel S).ribbon u := a u

omit [LengthComplete C] [GenericKit] in
lemma lyre_shifts (u) : (lyre a σ u).Shifts := (chord a σ u).shifts

lemma lyre_weaves (ρ : r.Ready) (h : CatWords u v t) :
    (lyre a σ u).Weaves (lyre a σ v) (lyre a σ t)
      (mergedCut F h) ((r.lib.map w).mul u v t) :=
  (chord_pair a σ ρ h).weaves _ fun x y => (push_merge_inv h x y).le

end OAI.NumberTheory.Langlands.LatticeModifications.Place
