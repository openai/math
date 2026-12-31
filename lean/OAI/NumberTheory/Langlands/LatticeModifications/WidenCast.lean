module

public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.Thread.Casing
public import OAI.NumberTheory.Langlands.TriCat.Detect
public import OAI.NumberTheory.Langlands.LatticeModifications.Widen.LiftPin
import OAI.NumberTheory.Langlands.CuffHeart
import OAI.NumberTheory.Langlands.LatticeModifications.Narrow

/-!
# Lifting film cuffs to probe cuffs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG TriCat Widen Probe Filter

variable {σ : Type}

namespace Metal

/-- Evaluation of assays at individual lines, the `portrait` view at the line. -/
abbrev assayAt (M : Metal) (d : σ → ℕ) (t : Line ℚ d) :
    (M.probe d).triCat ⥤ M.C.triCat := (panel ℚ d M.C).obj t

lemma assayAt_exact (M : Metal) (d : σ → ℕ) (t : Line ℚ d) :
    TriCat.Exact (M.assayAt d t) :=
  (vert _ ((Probe.spec ℚ d).corner t)).exact

lemma Good.sound [Fintype σ] [PrismLaw] {M : Metal} (m : M.Good) (d : σ → ℕ) :
    Detect.Sound (probeHigh d) (M.assayAt d) (M.price.Ioc (-1/2) (-1/2+1)) where
  exact := M.assayAt_exact d
  zero {_ _} h k {f} e := by
    apply (PrismLaw.clean d m).faithful h k
    filter_upwards [e] with t ht
    exact ht.trans ((M.assayAt_exact d t).map_zero).symm
  iso h k _ e := (PrismLaw.clean d m).iso h k _ e

end Metal

variable {G : Graph} {H : Heart} {A : Mint H} {c : ℝ}

lemma Mint.Good.cuff (m : A.Good c) {X Y : H.C}
    {p b : Mor X X} {q : Mor X Y} (k : Ac.CuffPair p q b) :
    CuffPair (C := A.metal.C.triCat) (A.up.map p) (A.up.map q) (A.up.map b) :=
  Cuts.cuffPair_iff.mpr (k.map m.exact)

private lemma cuffPair_back {C : TriCat} {X Y X' Y' : C} {p b : X ⟶ X} {q : X ⟶ Y}
    {p' b' : X' ⟶ X'} {q' : X' ⟶ Y'}
    (k : CuffPair p' q' b') (i : X ≅ X') (j : Y ≅ Y')
    (hp : p ≫ i.hom = i.hom ≫ p') (hq : q ≫ j.hom = i.hom ≫ q')
    (hb : b ≫ i.hom = i.hom ≫ b') : CuffPair p q b := by
  apply k.of_iso i.symm j.symm <;> simp [Iso.eq_inv_comp, ← Category.assoc,
    ← hp, ← hq, ← hb] <;> simp

namespace Roll.Thread

variable [Fintype σ] [PrismLaw] {d : σ → ℕ}
    {R S : Roll G (Line ℚ d) H.C} {u : Thread R S} (m : A.Good c)
    {X Y : G.Rep (A.metal.probe d).Obj}
    (x : (R.post A.up).Frame (X.post (A.metal.portrait d).view))
    (y : (S.post A.up).Frame (Y.post (A.metal.portrait d).view))

include m

lemma Casing.cast (h : u.Casing) {q : X ⟶ Y}
    (hq : (u.post A.up).Through x y
      ((Graph.Rep.postF (A.metal.portrait d).view).map q))
    {i} {p b : G.edge i i} (w : u.Wrapped p b) :
    CuffPair (C := (A.metal.probe d).triCat) (X.map p) (q.app i) (X.map b) := by
  apply (m.metal.sound d).cuffPair
  · exact (PrismLaw.clean d m.metal).lit (R := R.post A.up)
      ⟨h.high, fun {j t} _ => (A.lift (R.obj j t)).2⟩ (x.vertex i)
  · filter_upwards [h.high i, h.high' i, w] with t hr hs k
    exact cuffPair_back (m.cuff k) ((x.vertex i).iso t hr) ((y.vertex i).iso t hs)
      (x.naturality p t hr hr) (hq i t hr hs) (x.naturality b t hr hr)

lemma Casing.probe_pin (h : u.Casing) :
    ∃ q : X ⟶ Y, TwinPin q ∧
      (u.post A.up).Through x y ((Graph.Rep.postF (A.metal.portrait d).view).map q) := by
  obtain ⟨q, hq⟩ := (h.valid.post A.up).lift (PrismLaw.clean d m.metal)
    ⟨h.high, fun {i t} _ => (A.lift (R.obj i t)).2⟩
    ⟨h.high', fun {i t} _ => (A.lift (S.obj i t)).2⟩ x y
  refine ⟨q, fun i => ?_, hq⟩
  obtain ⟨p, b, w⟩ := h.wrapped i
  exact ⟨p, b, h.cast m x y hq w⟩

end Roll.Thread

end OAI.NumberTheory.Langlands.LatticeModifications
