module

import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.RungHeight
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
public import OAI.NumberTheory.Langlands.FundamentalCurve.PureScalar
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentDefs
import OAI.NumberTheory.Langlands.SimpleUnit
import OAI.NumberTheory.Langlands.ArrowDescent
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-! # Disjoint support and scalar wires -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung

open CategoryTheory.Langlands
open ArithmeticIntersections Arith
open scoped Ac

section
variable {C : Ac} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
variable {X Y : C} {f : Mor X X} {g : Mor Y Y}

private theorem discrete (hy : 0 < len C Y)
    (e : f ▷ₐ Y = X ◁ₐ g) (h : (len C).rk f < len C X) : f = 0 := by
  have nz : ¬ IsZeroA f.ker.obj := by
    intro k
    linarith! [(len C).ker_add_rk f, (len C).isZero k]
  have z : g = 0 := by
    apply faithful_tLeft nz
    rw [AF.map_zero]
    apply ((tRight_exact Y).map_monic f.ker.incl_monic).cancel.mp
    change _ ◁ₐ g ≫ₐ (_ ▷ₐ Y) = _
    rw [wl_seq_wr, ← wr_seq_wl, ← e, ← wr_seq, f.ker_incl_seq, Mor.zero_seq]
    exact (tRight Y).map_zero ..
  apply faithful_tRight (X := Y) (fun y => hy.ne' ((len C).isZero y))
  rw [AF.map_zero]
  change _ ▷ₐ _ = _
  rw [e,z]
  exact (tLeft X).map_zero ..

private theorem replica (hy : 0 < len C Y)
    (e : f ▷ₐ Y = X ◁ₐ g) : f ▷ₐ X = X ◁ₐ f := by
  have h : (X ◁ₐ f) ▷ₐ Y = (X ⊗ₒ X) ◁ₐ g := by
    apply (tAssoc X X Y).hom_monic.cancel.mp
    rw [tAssoc_nat, e]
    conv => rhs; rw [← tMap_aid X X,tAssoc_nat]
  apply faithful_tRight (X := Y) (fun y => hy.ne' ((len C).isZero y))
  apply (((tRight Y).iso (tBraid X X)).hom_monic.cancel.mp)
  change (_ ▷ₐ Y) ≫ₐ ((tBraid X X).hom ▷ₐ Y) = (_ ▷ₐ Y) ≫ₐ ((tBraid X X).hom ▷ₐ Y)
  rw [← wr_seq,tBraid_nat,wr_seq,h,wr_seq_wl,wl_seq_wr]

omit [Measured C] [TensorMeasured C] in
private theorem compatible (e : f ▷ₐ X = X ◁ₐ f) (P : C) :
    ((P ◁ₐ f) ▷ₐ X) ≫ₐ (tSwapRight P X X).hom =
    (tSwapRight P X X).hom ≫ₐ ((P ◁ₐ f) ▷ₐ X) := by
  rw [tSwapRight_nat]
  congr 1
  apply (tAssoc P X X).hom_monic.cancel.mp
  rw [tAssoc_nat,tAssoc_nat,e]

end

-- Variant of WireSys.descend_arrow using an explicit cut hypothesis.
section
variable {C : Ac} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
variable {X Y W : C}
open Mor
private theorem local_descend_arrow (hw : 0 < len C W)
    (d : ∀ U : Sb (bip X Y ⊗ₒ W),
      (tSwapRight (bip X Y) W W).hom.push ((tRight W).sub U) = (tRight W).sub U →
      ∃ V, (tRight W).sub V = U)
    (f : Mor (X ⊗ₒ W) (Y ⊗ₒ W))
    (hf : f ⊗ₐ aid W ≫ₐ (tSwapRight Y W W).hom =
      (tSwapRight X W W).hom ≫ₐ f ⊗ₐ aid W) :
    ∃! g, g ⊗ₐ aid W = f := by
  let F := tRight W
  change Mor (F X) (F Y) at f
  have hf' : F.Faithful := faithful_tRight (fun h => hw.ne' ((len C).isZero h))
  have he : F.Exact := tRight_exact _
  change F.map f ≫ₐ _ = _ ≫ₐ F.map f at hf
  let i : Mor (F X) (F (bip X Y)) := F.map bip.inl + f ≫ₐ F.map bip.inr
  have hi : i ≫ₐ F.map bip.fst = aid _ := by
    simp [i, add_seq, ← F.map_seq]
  have hi' : i ≫ₐ F.map bip.snd = f := by
    simp [i, add_seq, ← F.map_seq]
  have hn {X Y : C} (g : Mor X Y) :
      F.map (F.map g) ≫ₐ (tSwapRight Y W W).hom =
      (tSwapRight X W W).hom ≫ₐ F.map (F.map g) := tSwapRight_nat g _ _
  have h : F.map i ≫ₐ (tSwapRight (bip X Y) W W).hom =
      (tSwapRight X W W).hom ≫ₐ F.map i := by
    unfold i
    rw [F.map_add, add_seq, seq_add, hn, F.map_seq, Mor.seq_assoc, hn,
      ← Mor.seq_assoc (F.map f), hf, Mor.seq_assoc]
  obtain ⟨U, hu⟩ := d i.range (by
    rw [he.sub_range, ← range_seq, h, (IsoA.hom_epic _).range_seq])
  obtain ⟨j, hj⟩ := F.descend_section hf' he.leftExact bip.fst i hi U hu
  have h : F.map (j ≫ₐ bip.snd) = f := by rw [F.map_seq, hj, hi']
  exact ⟨_, h, fun _ e => hf' (Eq.trans e h.symm)⟩

end

section
variable {R : Arith} (d : R.DescendsCuts)
variable {X Y : R.Bundle} {f : Mor X.gen X.gen} {g : Mor Y.gen Y.gen}

private theorem by_scalar (d : R.DescendsCuts) (n : X.Neutral)
    (hx : 0 < X.rank) (hy : 0 < Y.rank)
    (e : f ▷ₐ Y.gen = X.gen ◁ₐ g) :
    ∃ a, (a ▷ₐ X.gen) = (tUnit R.G ◁ₐ f) := by
  change 0 < len R.G X.gen at hx
  change 0 < len R.G Y.gen at hy
  apply ExistsUnique.exists (local_descend_arrow hx ?_ _ (compatible (replica hy e) _))
  intro U h
  apply d _ X n hx U
  have sw (P H : R.G) :
      (spectatorSwap P H H).hom = (tSwapRight P H H).hom := by
    change (tAssoc P H H).hom ≫ₐ (P ◁ₐ _) ≫ₐ (tAssoc P H H).inv = _
    rw [← Mor.seq_assoc, ← tSwapRight_assoc,Mor.seq_assoc,
      (show _ = aid _ from (tAssoc P H H).hom_inv),Mor.seq_aid]
  rwa [ReplicaCut,sw]
end

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
variable (L : T.Level) [L.CoreScores] {X Y : B.R.NG}


private theorem scalar {a : Mor (tUnit B.R.NG) (tUnit B.R.NG)}
    (h : (s L).Clear a) :
    ∃ c, B.R.scalarsNG c = a := by
  obtain ⟨b,hb⟩ := (L.clear_iff_integral _).mp h
  obtain ⟨c,rfl⟩ := B.R.scalarsN.surjective b
  refine ⟨c,?_⟩
  change aid _ ≫ₐ B.R.nWeak.map (B.R.scalarsN c) ≫ₐ aid _ = _
  rw [Mor.aid_seq,Mor.seq_aid]
  exact hb



theorem pure_pair (d : B.R.DescendsCuts) : L.wires.PurePair where
  discrete {X Y f g} hy e h :=
    discrete (C := B.R.G) (X := (B.R.ofNG X).gen) (Y := (B.R.ofNG Y).gen)
      (by change 0 < (B.R.ofNG Y).rank; rw [← space L]; exact hy)
      (f := f) (g := g) e (by
        change _ < (B.R.ofNG X).rank
        rw [← space L]
        exact h)
  descent {X Y f g} hx hy hf e := by
    obtain ⟨a,k⟩ : ∃ a, (a ▷ₐ X) = (tUnit L.wires.C ◁ₐ f) :=
      by_scalar d (X := B.R.ofNG X) (Y := B.R.ofNG Y) (f := f) (g := g) (B.R.neutral_ofNG X)
        (by rw [← space L]; exact hx) (by rw [← space L]; exact hy) e
    have pos : 0 < L.wires.size (tUnit _) := by rw [L.wires.size_unit]; exact one_pos
    have h : L.wires.score.Clear a :=
      (L.wires.whisker X hx).clear_iff.mp (k.symm ▸ (L.wires.whiskerL _ pos).clear hf)
    obtain ⟨c,rfl⟩ := scalar L h
    refine ⟨c,?_⟩
    change f = tScalar _ _
    rw [tScalar,k,tLUnit_nat,IsoA.inv_hom_seq]

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung
