module

public import OAI.NumberTheory.Langlands.ActionA.ModData.Via
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Bulb.Flame
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Bulb.Flame.Thin
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Gauge ignition at a generator

Transport under change of gauge.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open Sweep
open scoped Ac

variable {V A W : Ac.{0}} [Tensor A] [Abel W] [Measured W]
    {S : ActionA V A} {T : ActionA W A}
    {Γ Δ : AF V W} {a : A} {v z : V}

def needle (c : S.ModData T Γ) (g : Mor (S v a) z) : Mor (T (Γ v) a) (Γ z) :=
  (c.move v a).hom ≫ₐ Γ.map g

def Pierces (c : S.ModData T Γ) (p : Bulb a) (g : Mor (S v a) z) (δ : ℝ) (J : Sb (Γ v)) :=
  p.Flame T δ J (needle c g).ker

omit [Abel W] [Measured W] in
private lemma natural (c : S.ModData T Γ) (i : AI Γ Δ) (g : Mor (S v a) z) :
    (T.right a).map (i.app v).inv ≫ₐ needle c g =
      needle (c.via i) g ≫ₐ (i.app z).inv := by
  simp only [needle,ActionA.ModData.via,ActionA.ModData.conjMove,IsoA.trans_hom,Mor.seq_assoc]
  rw [← Mor.seq_assoc (i.app _).hom, ← i.natural,Mor.seq_assoc,IsoA.hom_inv,Mor.seq_aid]
  rfl

variable {c : S.ModData T Γ} {p : Bulb a} {g : Mor (S v a) z} {δ ε : ℝ}

lemma Pierces.weaken {J} (h : Pierces c p g δ J) (le : δ ≤ ε) : Pierces c p g ε J :=
  Bulb.Flame.weaken h le

lemma Pierces.via {u : V} (j : Mor u v)
    (exact : ∀ a, (T.right a).Exact)
    (h : Pierces c p g δ (Γ.map j).range) (m : (Γ.map j).Monic)
    (i : AI Γ Δ) :
    (Δ.map j).Monic ∧ Pierces (c.via i) p g δ (Δ.map j).range := by
  have sq : Δ.map j ≫ₐ (i.app v).inv = (i.app u).inv ≫ₐ Γ.map j := i.symm.natural j
  constructor
  · apply Mor.Monic.of_seq (g := (i.app v).inv)
    rw [sq]
    exact (i.app u).inv_monic.seq m
  · refine Bulb.Flame.back h (i.app v).inv_monic exact ?_ ?_
    · rw [← Mor.range_seq,sq,(i.app u).inv_epic.range_seq]
    · rw [← Mor.ker_seq,natural,(i.app z).inv_monic.ker_seq]

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
