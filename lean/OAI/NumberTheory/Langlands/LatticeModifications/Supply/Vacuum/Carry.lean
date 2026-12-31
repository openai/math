module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Stock.PlainWrap
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.ColKit

/-!
# Retained multiplication
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


open scoped Ac
open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Supply.Insert

variable {N : Ac.{0}} [Tensor N]

def Carry (T : Tray) (w : Weave N Badge) (c : Cost N) (X Y Z : Tokens) : ℝ → Prop :=
  Tall c ((T.weaveBook w).mul X Y Z ≫ₐ w.retain (T.cell Z))

variable {T : Tray} {w : Weave N Badge} {c : Cost N}
  {X Y Z V P Q : Tokens} {e : ℝ}

namespace Stock

variable (h : Stock T.badges c w) (n : T.Names)
include h n

lemma lift (j : CatWords Z P V) (s : V ⊆ T.kit.tokens)
    (v : Spigot ((T.weaveBook w).v P)) :
    ∃ u : Mor (w.term (T.base Z) (T.dust Z) ⊗ₒ v.carrier)
        (w.term (T.base V) (T.dust V) ⊗ₒ v.carrier),
      (w.retain (T.cell Z) ▷ₐ _ ≫ₐ u =
        one ((T.weaveBook w).mul Z P V) v.val ≫ₐ w.retain (T.cell V) ▷ₐ _) ∧
      c.loss u = c.loss (w.gate (T.base Z) (T.cell P) v) := by
  refine ⟨one (w.mul (T.cell Z) (T.cell P) (T.cell V))
    (v.val ≫ₐ w.retain (T.cell P) ▷ₐ _), ?_, ?_⟩
  · change _ = one (w.mult ..) _ ≫ₐ _
    erw [one_post,h.compat (n.join j s) (n.fits s),one_left,one_push,←Mor.seq_assoc,
        wl_seq_wr]
    rfl

  · let d := h.valid.rotor.strong.mul_iso (n.takes_dust.cat j s) (n.dust_sub s)
    refine (loss_speaker h.workshop.toMeter (h.light _ (n.dust_sub (j.left.trans s)))
      (w.b.mul (T.base Z) (T.base P) (T.base V)) d.iso v.val (w.retain (T.cell P))).trans ?_
    rw [← (n.takes_base.cat j s).eq]
    rfl

variable [ColKit]

lemma validBook : (T.weaveBook w).Valid T.kit.tokens := ColKit.valid n h.valid

lemma carry_empty (s : X ⊆ T.kit.tokens) (p : X.Plain) :
    Carry T w c X ∅ X (c.rank ((T.weaveBook w).v X)) := by
  apply Tall.of_unit h.workshop.toMeter (T.weaveBook w).unit
  erw [←Mor.seq_assoc,(h.validBook n).runit s]
  exact (IsoA.hom_isIso _).seq (h.retain_iso (n.fits s) (p.dust _))

lemma carry_left (a : CatWords X Y Z) (j : CatWords Z P V)
    (b : CatWords X P Q) (s : V ⊆ T.kit.tokens)
    (v : Spigot ((T.weaveBook w).v P)) (r : c.rank v.carrier = 1)
    (k : Carry T w c X Y Z e) :
    Carry T w c Q Y V (e - c.loss (w.gate (T.base Z) (T.cell P) v)) := by
  obtain ⟨u,d,l⟩ := h.lift n j s v
  rw [← l]
  exact Tall.left h.workshop.toMeter ((Left.book (h.validBook n) a j b s v).post d) r k

lemma carry_right (a : CatWords X Y Z) (j : CatWords Z P V)
    (b : CatWords Y P Q) (s : V ⊆ T.kit.tokens)
    (v : Spigot ((T.weaveBook w).v P)) (r : c.rank v.carrier = 1)
    (k : Carry T w c X Y Z e) :
    Carry T w c X Q V (e - c.loss (w.gate (T.base Z) (T.cell P) v)) := by
  obtain ⟨u,d,l⟩ := h.lift n j s v
  rw [← l]
  exact Tall.right h.workshop.toMeter ((Right.book (h.validBook n) a j b s v).post d) r k

end Stock

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
