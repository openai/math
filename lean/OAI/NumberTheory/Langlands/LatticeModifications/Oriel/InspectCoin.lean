module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Exhibit

/-! # Comparing carved arrows at an exhibit slot -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac


-- Through-composites.
set_option backward.isDefEq.lazyProjDelta false

section
variable {C : Type} [Category C] {X X' A B : C}
    {f : X ⟶ A} {g : X' ⟶ A}

private lemma unlead (i : A ≅ B) :
    Leads (f ≫ i.hom) (g ≫ i.hom) → Leads f g := Leads.cancel _

private lemma unsame (i : A ≅ B) :
    Same (f ≫ i.hom) (g ≫ i.hom) → Same f g := Same.cancel _

private lemma uniso {k : X' ⟶ B} (i : A ≅ B)
    (h : Same (f ≫ i.hom) k) (e : IsIso k) :
    IsIso f := by
  obtain ⟨j,eq⟩ := h
  have : IsIso (f ≫ i.hom) := eq.symm ▸ inferInstanceAs (IsIso (j.hom ≫ k))
  exact IsIso.of_isIso_comp_right f i.hom

end

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {U : UFrame I} {F : Face} {m : T.Records}
  {c : Seal.Mode} {Y : Mint (bare x U F m).studio.heart}
  {w : (x.scene U F m).seed.Obj}
  {b : x.Buttons} {s : ℕ → ℕ}
  {X : (x.venue U c F m).C.Obj} {f : X ⟶ ((x.scene U F m).gen c).obj w}
  {P Q R : Paint x m}

namespace Exhibit

variable [RoofLaw] {σ : Type} [Fintype σ] {d : σ → ℕ} {dsp : Exhibit w c Y d}


variable {u : σ → ℚ} {z : dsp.slot u}
variable {A B : (x.venue U c F m).C.Obj}
  {g : A ⟶ ((x.scene U F m).gen c).obj w} {k : B ⟶ ((x.scene U F m).gen c).obj w}

omit [RoofLaw] in
private lemma le (pq : OrdLE (m.station U F) (dsp.width u) P Q) (z : dsp.slot u) :
    (z.coin P).incl.range ≤ (z.coin Q).incl.range := by
  rw [Sb.range_incl,Sb.range_incl]
  exact z.rates.le pq

namespace Check

lemma green (h : dsp.Check P f z) :
    Green Y.metal ((dsp.ev u).map f) :=
  Green.transfer (dsp.verifies z) h (green_up dsp.good (Sb.incl_monic _))

variable (h : dsp.Check P f z) (j : dsp.Check Q g z)
include h j

lemma leads (pq : OrdLE (m.station U F) (dsp.width u) P Q) :
    Leads ((dsp.ev u).map f) ((dsp.ev u).map g) :=
  unlead (dsp.verifies z) <| (Same.leads h).trans <|
    (leads_up _ (Sb.incl_monic _) (le pq z)).trans j.symm.leads


lemma same
    (pq : OrdLE (m.station U F) (dsp.width u) P Q)
    (qp : OrdLE (m.station U F) (dsp.width u) Q P) :
    Same ((dsp.ev u).map f) ((dsp.ev u).map g) :=
  unsame (dsp.verifies z) <| h.trans <|
    (same_up _ (Sb.incl_monic _) (Sb.incl_monic _)
      (le_antisymm (le pq z) (le qp z))).trans j.symm

omit h j [RoofLaw] in
private lemma full (pq : OrdLE (m.station U F) (dsp.width u) ⊤ P)
    (z : dsp.slot u) : z.coin P = ⊤ :=
  top_unique (z.rates.top.symm.trans_le (z.rates.le pq))

omit j in
lemma iso (pq : OrdLE (m.station U F) (dsp.width u) ⊤ P) :
    IsIso ((dsp.ev u).map f) := by
  have is := (z.coin P).incl_monic.isIso (Mor.epic_iff_range.mpr
    ((Sb.range_incl _).trans (full pq z)))
  exact uniso (dsp.verifies z) h (Y.up.mapIso (faceIso is.iso)).isIso_hom

lemma dock (j' : dsp.Check R k z)
    (pq : OrdLE (m.station U F) (dsp.width u) P (Q ⊓ R))
    (qp : OrdLE (m.station U F) (dsp.width u) (Q ⊓ R) P)
    (disj : OrdLE (m.station U F) (dsp.width u) ⊤ (Q ⊔ R)) :
    Dock (C := Y.metal.C.triCat)
      ((dsp.ev u).map f) ((dsp.ev u).map g) ((dsp.ev u).map k) := by
  refine Dock.transfer (dsp.verifies z) h j j'
    (dock_up dsp.good (Sb.incl_monic _) (Sb.incl_monic _) (Sb.incl_monic _) ?_ ?_)
  · erw [Sb.range_incl,Sb.range_incl,Sb.range_incl]
    exact (le_antisymm (z.rates.le pq) (z.rates.le qp)).trans (z.rates.inf Q R)
  · erw [Sb.range_incl,Sb.range_incl]
    exact (z.rates.sup Q R).symm.trans (full disj z)

end Check
end Exhibit
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
