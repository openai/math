module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPEval
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPEtale
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPAction
public import OAI.NumberTheory.Transcendence.Deep.TraySh.Compare

/-! Evaluation of arithmetic U, over cells and models. -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.Period

open Arith.Local PM Weave

attribute [local irreducible] PM.tray TraySh.U TraySh.U.map TraySh.U.base

variable (p : ℕ) [Fact p.Prime]

abbrev fine (L : ℕ) : Cut := .fine L

abbrev V (n L : ℕ) := vPlus p (fine L) n (arith p)

abbrev Vc (n : ℕ) : Coef (valSites.pre (arith p)) :=
  fun L => (V p n L).cdga.cx

variable {p}

lemma fine_le {L K : ℕ} (h : (K : ℕ∞) ≤ L) : fine K ≤ fine L :=
  Cut.fine_mono h

abbrev moveV {L K : ℕ} (n : ℕ) (h : (K : ℕ∞) ≤ L) (g : GQp p) :
    (V p n L).Arrow ((V p n K).reindex (bc g)) :=
  (pullPlus p (fine K) n (twist g)).arrow.comp
    (lowerPlus p (arith p) (fine_le h) (le_refl n)).arrow

variable (p)

abbrev aV (n : ℕ) : CAction bc (Vc p n) where
  res h g := (moveV n h g).cxOver _
  cup L := (V p n L).cdga.cup

abbrev evalC (n : ℕ) : (Ac p).Map (Vc p n) :=
  fun L => (evalA p (fine L) n).cdga.cx

lemma evalC_maps (n : ℕ) : CMaps (aA p) (aV p n) (evalC p n) where
  res {L K} h g := TrayCoeffs.Arrow.cx_square
    (u := (moveA h g).arrow)
    (v := ((evalA p (fine K) n).reindex (bc g)).arrow)
    (w := (evalA p (fine L) n).arrow)
    (x := moveV n h g) (evalA_move (fine_le h) g).symm
  cup L := (evalA p (fine L) n).cdga.cup

abbrev vAct (n : ℕ) := (aV p n).rg
abbrev plusH (n : ℕ) := (Vc p n).rg.coh

abbrev eval (n : ℕ) : (ASeries p).coh.Map (plusH p n) :=
  fun L => (evalA p (fine L) n).hcell

lemma eval_morph (n : ℕ) :
    Morph (aAct p).ops (vAct p n).ops (eval p n) :=
  (evalC_maps p n).preserves.morph

variable {p}

private lemma map_tri {J : Type*} [Category* J] {S T U : Sites J}
    {P : TrayCoeffs S} {Q : TrayCoeffs T} {Z : TrayCoeffs U}
    {a : T.Map S} {b : U.Map T} {c : U.Map S}
    {f : TrayCoeffs.Map a P Q} {g : TrayCoeffs.Map b Q Z} {h : TrayCoeffs.Map c P Z}
    (e : g.arrow.comp f.arrow = h.arrow) {X i} (x : P.hcell X i) :
    g.hcell X i (f.hcell X i x) = h.hcell X i x := by
  rw [← TrayCoeffs.Map.hcell_comp_apply, TrayCoeffs.Map.hcell_congr
    (show (g.comp f).arrow = h.arrow from e)]

attribute [local irreducible] Coeffs.Arrow.hcell CxSh.Arrow.rg CxSh.god

lemma eval_compat {n m L : ℕ} (h : m ≤ n)
    {X i} (x : (ASeries p).coh L X i) :
    (lowerPlus p (arith p) (le_refl (fine L)) h).hcell X i
      (eval p n L X i x) =
      eval p m L X i x :=
  map_tri (evalA_lower (s := fine L) h) x

section

variable {J : Type*} [Category* J] {L : ℕ}

private lemma evalW_eval {X i} (x : (ASeries p).coh L X i) (n : ℕ) :
    eval p n L X i x =
      (evalW p (fine L) n).hcell X i ((toW p L).hcell X i x) :=
  (map_tri (evalA_via p (fine L) n) x).symm


abbrev locH (p : ℕ) [Fact p.Prime] :
    (ASeries p).coh.Map (RSeries p).coh :=
  fun L => (loc p L).hcell

attribute [local semireducible] Coeffs.Arrow.hcell

lemma locH_eq : locH p = cohMap (locSeries p) := by
  funext L X i
  exact (TrayCoeffs.Map.arrow_hcell (loc p L) X i).symm


attribute [local irreducible] Coeffs.Arrow.hcell

private lemma via_aw
    (F : J ⥤ SchFT (Qpbar p)) (Y : Cell J) (i : ℤ)
    (b : ((AW p L).reindex F).hcell Y i) :
    ∃ a : (ASeries p).coh L (Y.map F) i,
      (R p L).hpre F Y i (locH p L _ i a) =
        ((fromW p L).reindex F).hcell Y i b ∧
      ∀ n, (V p n L).hpre F Y i (eval p n L _ i a) =
        ((evalW p (fine L) n).reindex F).hcell Y i b := by
  obtain ⟨a, rfl⟩ := ((AW p L).hpre F Y i).surjective.comp
    ((toW_isIso p L).fq.bijective_hcell (Y.map F) i).surjective b
  refine ⟨a, ?_, fun n => ?_⟩
  · erw [locH, ← map_tri (loc_triangle p L) a]
    exact TrayCoeffs.Map.hpre_hcell ..
  · rw [evalW_eval (L := L) a]
    exact TrayCoeffs.Map.hpre_hcell ..

/-- Bridge to evaluation on models: model witnesses map to witnesses
in arithmetic U. -/
lemma Square.exists_a
    {B : Type} [CommRing B] {X : J ⥤ SNC (Qpbar p)} {M : J ⥤ LogSch}
    {c : LogSch.DChart (Prelog.units B).bundle M} {α : B →+* W p}
    {m : total (X ⋙ SnPair.log _) ⟶ M} {l : LogCenters (X ⋙ openF p ⋙ arith p) .small M}
    (h : Square m l) (hm : OverModel c α m) (hl : OverCenter (X := X ⋙ openF p) c α l)
    (Y : Cell J) (i : ℤ) (y : (c.UB L).hcell Y i) :
    ∃ a : (ASeries p).coh L (Y.map (X ⋙ openF p)) i,
      (R p L).hpre (X ⋙ openF p) Y i (locH p L _ i a) =
        ((sn p L).reindex X).hcell Y i ((hm.gen L).hcell Y i y) ∧
      ∀ n, (V p n L).hpre (X ⋙ openF p) Y i (eval p n L _ i a) =
        (hl.eval (fine L) n).hcell Y i y := by
  obtain ⟨a, ha, e⟩ := via_aw (L := L) (X ⋙ openF p) Y i ((hl.aw L).hcell Y i y)
  refine ⟨a, ha.trans ?_, fun n => (e n).trans ?_⟩
  · apply TrayCoeffs.Map.hcell_square
    exact (h.u hm hl L).symm
  · exact map_tri (hl.eval_via (fine L) n).symm y


end
end OAI.NumberTheory.Transcendence.Deep.Period
