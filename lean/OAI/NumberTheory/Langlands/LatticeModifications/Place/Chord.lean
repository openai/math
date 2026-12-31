module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Conductor
public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry

/-!
# Ribbon tuning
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


abbrev swatch (F : TFun B.N (FB C)) (r : Foundry B S) (u : Sigils) :=
  F (r.ribbon.v u).unop

def Calibrates (F : TFun B.N (FB C)) (r : Foundry B S) : Prop :=
  ∀ u, len C (win 1 (swatch F r u)) = (B.fuel S).ribbon u

omit [StarTensor C] [WindowTensor C] in
lemma Calibrates.pos (a : Calibrates F r) (u : Sigils) :
    0 < len C (win 1 (swatch F r u)) :=
  (a u).symm ▸ (B.fuel S).ribbon_pos u

abbrev tagset (B : Backdrop) (S : FieldSetup K) :=
  S.chassis.brocade B.rates Badge.chip (fun i => zoomMicro i.2) ⊤

def merge (F : TFun B.N (FB C)) (h : CatWords u v t) :
    IsoA (F (B.wire S u) ⊗ₒ F (B.wire S v)) (F (B.wire S t)) :=
  KitRep.stackMul (B.rep.seq F.core) (tagset B S) h



private lemma reverse_stack (h : CatWords u v t) :
    ((B.lib S).op.mul u v t).unop = (B.rep.stackMul (tagset B S) h).inv := by
  let i := B.rep.stackMul (tagset B S) h
  change (Book.reverse ((B.lib S).mul u v t)).unop = i.inv
  rw [show (B.lib S).mul u v t = i.hom from B.rep.lib_mul (tagset B S) h]
  change (Book.reverse i.hom).unop = i.inv
  unfold Book.reverse
  rw [dite_eq_left i.hom_isIso]
  change i.hom_isIso.iso.inv = _
  rw [show i.hom_isIso.iso = i from IsoA.ext rfl]

omit [StarTensor C] [WindowTensor C] in
lemma merge_inv (F : TFun B.N (FB C)) (h : CatWords u v t) :
    (merge (S := S) F h).inv = F.map ((B.lib S).op.mul u v t).unop ≫ₐ (F.mul _ _).inv := by
  rw [reverse_stack h]
  let f := B.rep.tensIso (B.Addr S u) (B.Addr S v)
  let j := B.rep.gate (stack.merge (tagset B S) h)
  change F.map j.inv ≫ₐ F.map f.inv ≫ₐ (F.mul _ _).inv =
    F.map (j.inv ≫ₐ f.inv) ≫ₐ (F.mul _ _).inv
  rw [F.map_seq,Mor.seq_assoc]


def deckle (F : TFun B.N (FB C)) (ρ : r.Ready) (h : CatWords u v t) :
    IsoA (swatch F r t) (swatch F r u ⊗ₒ swatch F r v) :=
  let i := ((ρ.ribbon t).mul_iso h Finset.Subset.rfl).iso.unop
  (F.iso i).trans (F.mul _ _).symm

variable (a : Calibrates F r) (σ : TI (peer k w) F)

def chord (u : Sigils) :
    Tone.Tuner k (w (r.lib.v u)) (F (B.wire S u)) :=
  tune σ _ (r.ribbon.v u).unop (a.pos u)

lemma chord_pair (ρ : r.Ready) (h : CatWords u v t) :
    (chord a σ u).Matches (chord a σ v) (chord a σ t)
      ((r.lib.map w).mul u v t)
      (merge (S := S) F h).inv (deckle F ρ h) := by
  rw [merge_inv]
  exact tune_pair σ ((B.lib S).op.mul u v t) (r.ribbon.mul u v t)
    (deckle F ρ h) rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Place
