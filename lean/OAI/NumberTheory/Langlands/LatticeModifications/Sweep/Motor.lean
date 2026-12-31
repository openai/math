module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Maiden
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Tail
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.RankBand
import OAI.NumberTheory.Langlands.PriceRay

/-!
# Joint motor estimate: pressing a price-bounded functor against a prepared arrow
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

variable {C D : TriCat.{0}} {P : Price C} {Q : Price D}
  {A B K : C} {p e h : ℝ} {F : C ⥤ D}

lemma Prepare.display (d : P.Display Q F) :
    Prepare Q (F.obj B) (F.obj K) p e h ↔ Prepare P B K p e h := by
  have tm := (Q.mass_iso (d.lower (p+9/64) K).some).trans (d.mass _)
  constructor
  · intro h
    exact ⟨d.low_iff.mp h.low, (d.mass B).ge.trans h.mass, tm.ge.trans h.tail⟩
  · intro h
    exact ⟨d.low h.low, (d.mass B).le.trans h.mass, tm.le.trans h.tail⟩

lemma Prepare.iso (hb : Prepare P B K p e h)
    {B' K' : C} (i : B ≅ B') (j : K ≅ K') :
    Prepare P B' K' p e h :=
  ⟨P.low_iso hb.low i, (P.mass_iso i).ge.trans hb.mass,
    (P.mass_iso (P.lower_iso _ j).some).ge.trans hb.tail⟩

open Real (pi sin) in
private lemma motor (low : P.Low (p + 1 + 12/128) B) :
    P.mass B ≤ 128 * ‖P.Z B‖ + 8192 * P.tailLo (p + 17/128) B := by
  let q := p + 15/128
  let t := p + 17/128
  have cut := P.cut q B
  have sin_lb : 1/32 ≤ sin (Real.pi * (1/64)) := by
    rw [show Real.pi * (1/64) = Real.pi/2 * (1/32) by ring]
    exact Real.le_sin_mul (by norm_num) (by norm_num)

  have lo : (1/32) * P.mass (P.lower q B) ≤ P.tailLo t B := by
    rw [P.tailLo_split _ cut]
    refine le_trans ?_ (le_add_of_nonneg_left (P.tailLo_nonneg ..))
    refine (mul_le_mul_of_nonneg_right sin_lb (P.mass_nonneg _)).trans ?_
    apply P.tailLo_large (by norm_num) (by norm_num)
    exact P.low_mono cut.low (by dsimp [q,t]; linarith)
  have hi : (1/128) * P.mass (P.upper q B) ≤ ‖P.Z B‖ + P.mass (P.lower q B) := by
    refine (P.margin_mass_le (by norm_num) (by norm_num) (p := p+14/128)
      ⟨(P.high_ge cut.high).weaken (by dsimp [q]; linarith),
        P.low_mono (cut.low_A low) (by linarith)⟩).trans ?_
    refine (le_of_abs_le (abs_turnIm_le ..)).trans ?_
    rw [eq_sub_iff_add_eq.mpr (P.add cut.ext).symm]
    exact (norm_sub_le ..).trans (by gcongr; exact P.norm_Z_le_mass _)
  rw [P.mass_split cut]
  change _ ≤ _ + 8192 * P.tailLo t B
  linarith [P.tailLo_nonneg t B]

structure Spin (P : Price C) (Q : Price D) (F : C ⥤ D) (k η : ℝ) : Prop where
  exact : TriCat.Exact F
  lower {q v} : P.Ge q v → Q.Ge (q - 1/128) (F.obj v)
  upper {q v} : P.Low q v → Q.Low (q + (1+1/128)) (F.obj v)
  mass (v) : Q.mass (F.obj v) ≤ k * P.mass v
  charge (v) : ‖Q.Z (F.obj v)‖ ≤ η * P.mass v

lemma Prepare.motor {k η : ℝ} (b : Prepare P B K p e h)
    (ext : C.ext A B K) (s : Spin P Q F k η)
    (hk : 0 ≤ k) (hn : 0 ≤ η) :
    Q.mass (F.obj B) ≤
      128 * (η * h) + 16384 * (Q.mass (F.obj A) + k * e) := by
  refine (Sweep.motor (Q.low_mono (s.upper b.low)
    (show _ ≤ p + 1 + 12/128 by linarith))).trans ?_
  apply add_le_add
  · gcongr 1
    exact (s.charge _).trans (mul_le_mul_of_nonneg_left b.mass hn)
  · have cut := P.cut (p + 9/64) K
    have lo := Q.tailLo_triangle (p + 17/128) (cut.ext.map s.exact)
    rw [Q.tailLo_ge ((s.lower (P.high_ge cut.high)).weaken (by linarith :
      p + 17/128 ≤ _)), zero_add] at lo
    have ku := lo.trans (Q.tailLo_le ..)
    have fee := (s.mass _).trans (mul_le_mul_of_nonneg_left b.tail hk)
    linarith [Q.tailLo_triangle (p+17/128) (ext.map s.exact), Q.tailLo_le (p+17/128) (F.obj A)]

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
