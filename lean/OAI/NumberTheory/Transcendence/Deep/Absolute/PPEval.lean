module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPTray
public import OAI.NumberTheory.Transcendence.Deep.Integral.Plus

/-!
Evaluation at finite period coefficients.

`Period.OverCenter.eval` for U on a model, using the given map of
the base to the strict base W. Also `evalA` for arithmetic U.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep
open PM Arith.Local

variable {I J : Type*} [Category* I] [Category* J]
    (p : ℕ) [Fact p.Prime] (s : PM.Cut) (n : ℕ)
    {B D E : Type} [CommRing B] [CommRing D] [CommRing E]
    [StrictBase p D] [StrictBase p E]

attribute [local irreducible] PM.tray TraySh.U TraySh.U.map TraySh.U.base

namespace ValBase

variable {G H : J ⥤ PairScheme} [Admissible p G] [Admissible p H]
variable (u : ValBase G D)

abbrev eval : (u.chart.UB s.len).Hom (vPlus p s n G) :=
  u.chart.valid_basic.eval s.len
    (strictChart p s n u) (anchorMap p s n G)
    (strictChart_source p s n u).symm

lemma reindex_eval (F : I ⥤ J) :
    (u.eval p s n).reindex F = (u.reindex F).eval p s n := rfl

lemma eval_pull (η : H ⟶ G) (v : ValBase H E) (σ : D →+* E)
    (w : u.pull η = v.pre σ) :
    (pullPlus p s n η).arrow.comp (u.eval p s n).arrow =
      (v.eval p s n).arrow.comp (u.chart.UBmap v.chart le_rfl σ _ (arrow_chart w)).arrow := by
  apply PLRingCoeffs.Chart.Valid.eval_naturality
  · exact strictChart_natural p s n u η v σ w
  · rw [← PLRingCoeffs.Map.pre_arrow, ← PLRingCoeffs.Map.post_arrow, pull_anchorMap]

variable {s n} {t : Cut} {m : ℕ}

lemma eval_lower (k : t ≤ s) (h : m ≤ n) :
    (lowerPlus p G k h).arrow.comp (u.eval p s n).arrow =
      (u.eval p t m).arrow.comp
        (u.chart.UBmap u.chart (Cut.len_mono k) (.id _) (.id _) rfl).arrow := by
  apply PLRingCoeffs.Chart.Valid.eval_naturality
  · exact lower_strictChart p u k h
  · rw [← PLRingCoeffs.Map.pre_arrow, lowerMap_anchor, PLRingCoeffs.Map.id_arrow,
      PLRingCoeffs.Arrow.comp_id]

lemma eval_lower_n (h : m ≤ n) :
    (lowerPlus p G (le_refl s) h).arrow.comp (u.eval p s n).arrow =
      (u.eval p s m).arrow := by
  rw [eval_lower, PLRingCoeffs.Chart.UBmap_id, TrayCoeffs.Map.id_arrow,
    TrayCoeffs.Arrow.comp_id]

lemma eval_move (η : H ⟶ G) (v : ValBase H E) (σ : D →+* E)
    (w : u.pull η = v.pre σ) (k : t ≤ s) (h : m ≤ n) :
    ((pullPlus p t m η).arrow.comp (lowerPlus p G k h).arrow).comp (u.eval p s n).arrow =
      (v.eval p t m).arrow.comp
        (u.chart.UBmap v.chart (Cut.len_mono k) σ _ (arrow_chart w)).arrow := by
  rw [TrayCoeffs.Arrow.comp_assoc, eval_lower, ← TrayCoeffs.Arrow.comp_assoc,
    eval_pull p _ _ u η v σ w, TrayCoeffs.Arrow.comp_assoc,
    ← TrayCoeffs.Map.comp_arrow (u.chart.UBmap v.chart ..), PLRingCoeffs.Chart.comp_UBmap]
  · exact congrArg ((v.eval p t m).arrow.comp)
      (PLRingCoeffs.Chart.UBmap_arrow_congr rfl (PLRingCoeffs.Arrow.comp_id _))
  · exact (PLRingCoeffs.Chart.post_id _).trans (PLRingCoeffs.Chart.pre_id _).symm

variable (s n)

lemma eval_pre (v : ValBase G E) (σ : D →+* E)
    (w : v.pre σ = u) :
    (v.eval p s n).arrow.comp
        (u.chart.UBmap v.chart le_rfl σ (.id _)
          (by rw [← pre_chart, w]; rfl)).arrow =
      (u.eval p s n).arrow := by
  have h := (u.eval_pull p s n (𝟙 G) v σ (by rw [pull_id,w])).symm
  rw [pullPlus_id, TrayCoeffs.Arrow.id_comp] at h
  rw [← h]
  exact congrArg ((v.eval p s n).arrow.comp)
    (PLRingCoeffs.Chart.UBmap_arrow_congr rfl ((valPL .small).preMap_id G).symm)

section

variable {Z : Sites J} {P : PLRingCoeffs Z}
  {g : (valSites.pre G).Map Z}
  (c : PLRingCoeffs.Chart (Prelog.units B).bundle P)
  (r : PLRingCoeffs.Map g P ((valPL .small).reindex G))
  (α : B →+* D)
  (e : c.post r = u.chart.pre (Prelog.unitsMap α).bundle)

abbrev evalChart : TrayCoeffs.Chart (PDBase.basic B).tray (vCoeffs p s n G) :=
  (strictChart p s n u).pre (Tray.basicMap α)

include e in
lemma evalChart_square :
    c.post (r.post (anchorMap p s n G)) =
      (u.evalChart p s n α).source.post (vCoeffs p s n G).red := by
  change (c.post r).post (anchorMap p s n G) = _
  rw [e, ← PLRingCoeffs.Chart.post_pre,
    ← strictChart_source, PLRingCoeffs.Chart.post_pre]
  rfl

abbrev evalAlong (e : c.post r = u.chart.pre (Prelog.unitsMap α).bundle) :
    TrayCoeffs.Map g (c.UB s.len) (vPlus p s n G) :=
  c.valid_basic.eval s.len (u.evalChart p s n α) (r.post (anchorMap p s n G))
    (evalChart_square p s n u c r α e)

lemma evalAlong_arrow :
    (u.evalAlong p s n c r α e).arrow =
      (u.eval p s n).arrow.comp (c.UBmap u.chart le_rfl α r e).arrow := by
  rw [← TrayCoeffs.Arrow.id_comp (u.evalAlong p s n c r α e).arrow,
    ← TrayCoeffs.Map.id_arrow,
    ← TrayCoeffs.Map.plus_id (vCoeffs p s n G) s.len]
  apply PLRingCoeffs.Chart.Valid.eval_naturality
  · rfl
  · rw [TrayCoeffs.Map.id_res, PLRingCoeffs.Map.id_arrow, PLRingCoeffs.Arrow.id_comp,
      PLRingCoeffs.Map.post_arrow]

end
end ValBase

namespace Period

abbrev evalA : (A p s.len).Hom (vPlus p s n (arith p)) :=
  (baseZ p).eval p s n

abbrev evalW : (AW p s.len).Hom (vPlus p s n (arith p)) :=
  (baseW p).eval p s n

lemma evalA_via :
    (evalW p s n).arrow.comp (toW p s.len).arrow =
      (evalA p s n).arrow :=
  (baseZ p).eval_pre p s n (baseW p) (algebraMap _ _) (baseW_pre_Z p)

variable {p}

section

variable {X : J ⥤ SchFT (Qpbar p)}
  {M : J ⥤ LogSch} {c : LogSch.DChart (Prelog.units B).bundle M} {α : B →+* W p}
  {l : LogCenters (X ⋙ arith p) .small M}

/-- Evaluate at valuation rings. Uses the tray base chart
`(strictChart ..).pre (Tray.basicMap α)` and residue
`l.pl.post (anchorMap ..)`. -/
abbrev OverCenter.eval (h : OverCenter c α l) :
    TrayCoeffs.Map l.sitesMap (c.UB s.len) (vPlus p s n (X ⋙ arith p)) :=
  ((baseW p).reindex X).evalAlong p s n c l.pl α h.pl

lemma OverCenter.eval_via (h : OverCenter c α l) :
    (h.eval s n).arrow = ((evalW p s n).reindex X).arrow.comp (h.aw s.len).arrow :=
  ((baseW p).reindex X).evalAlong_arrow p s n c l.pl α h.pl

abbrev liftW (p : ℕ) [Fact p.Prime] (s : Cut) (n : ℕ) :
    W p →+* PD p (O p) s.len n :=
  PD.scalar p s.len n (algebraMap _ _)

lemma evalChart_const (α : B →+* W p) (X : J ⥤ SchFT (Qpbar p)) :
    ((baseW p).reindex X).evalChart p s n α =
      (constChart p s n ((baseO p).reindex X)).pre
        (PM.basicMap p s n ((liftW p s n).comp α)) := by
  rw [ValBase.evalChart, ← PM.basicMap_pre, ← TrayCoeffs.Chart.pre_pre, liftW,
    constChart_strict, ← baseO_pre_W]
  rfl

lemma OverCenter.eval_scal (h : OverCenter c α l) :
    (c.valid_basic.base s.len).scal.Maps (scalPlus p s n ((baseO p).reindex X))
      ((liftW p s n).comp α) (h.eval s n).cdga.arrow := by
  rw [CDGACoeffs.ConstMap.Maps, ← TrayCoeffs.Chart.post_scal,
    OverCenter.eval, ValBase.evalAlong, PLRingCoeffs.Chart.Valid.eval_base,
    TrayCoeffs.Chart.post_scal, evalChart_const, PM.scal_basic]
  · rfl
  · exact h.pl

end

variable {s n} {t : Cut} {m : ℕ}

lemma evalA_lower (h : m ≤ n) :
    (lowerPlus p (arith p) (le_refl s) h).arrow.comp (evalA p s n).arrow =
      (evalA p s m).arrow :=
  (baseZ p).eval_lower_n p h

lemma evalA_move (k : t ≤ s) (g : GQp p) :
    ((pullPlus p t n (twist g)).arrow.comp (lowerPlus p (arith p) k (le_refl n)).arrow).comp
        (evalA p s n).arrow =
      ((evalA p t n).reindex (bc g)).arrow.comp (moveA (Cut.len_mono k) g).arrow :=
  (baseZ p).eval_move p (twist g) ((baseZ p).reindex (bc g)) (.id _)
    ((baseZ_twist g).trans (ValBase.pre_id _).symm) k (le_refl n)

end Period
end OAI.NumberTheory.Transcendence.Deep
