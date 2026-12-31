module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.ScenePath
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Twist
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Screen
import OAI.NumberTheory.Langlands.Fr.FramedBasic

/-!
# Bounds for a Scene path
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

open LatticeModifications Period ArithmeticShtukas.Pulse Digit Fr Matrix.GeneralLinearGroup
open scoped Witt.Laurent.PAdic

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {P : PlaceTower} {E : GField} {p : Nat.Primes} {v : AbovePrime E p}

namespace PlaceTower.Lens

open ArithmeticGeometry.Langlands

variable (l : P.Lens E v)

lemma isInt {x : v.val.Comp} (h : ‖x‖ ≤ 1) (d : ℝ) : IsInt d (l.fr x) := by
  let y : unitBall (CpUnram p.val) :=
    ⟨l.nr x, by rwa [mem_unitBall, l.iso.norm_map_of_map_zero (map_zero _)]⟩
  rw [show l.fr x = _ from (CpUnram.frame_toAinf p.val y).symm]
  exact isInt_algebraMap _

lemma subAt {g b : GL ι v.val.Comp} (h : Whole (g⁻¹ * b)) (d : ℝ) :
    SubAt d (map l.fr.toRingHom b) (map l.fr.toRingHom g) := by
  rw [SubAt, ← map_inv, ← map_mul]
  exact fun i j => l.isInt (h i j) _

lemma chart (L : Lines ι E) (g : GL ι ℚ_[p.val]) :
    map l.fr.toRingHom (L.chart v g) = L.eye P v * Fr.rat g := by
  rw [Lines.chart, map_mul, L.eye_eq l]
  congr 1
  ext i j
  exact l.fr.commutes _

lemma map_pUnit :
    Units.map (l.fr.toRingHom : v.val.Comp →* _) (pUnit p _) = ruby p.val :=
  Units.ext (map_natCast l.fr _)

lemma shrink (L : Lines ι E) (g : GL ι ℚ_[p.val]) (k : ι → ℤ) :
    map l.fr.toRingHom (gdiag (fun i => pUnit p _ ^ k i) * L.chart v g) =
    gdiag (fun i => ruby p.val ^ k i) * (L.eye P v * Fr.rat g) := by
  simp only [map_mul, map_gdiag, map_zpow, map_pUnit, chart]

end PlaceTower.Lens

namespace ArithmeticShtukas.Pulse

variable {L : Lines ι E} {g b : GL ι ℚ_[p.val]} {k : ι → ℤ} {d : ℝ}

lemma Lines.Splits.frSplit (h : L.Splits v g) (l : P.Lens E v) :
    FrSplit (L.eye P v) g := by
  obtain ⟨a,h⟩ := h
  refine ⟨fun i => Units.map l.fr.toRingHom (a i), fun d => ?_⟩
  rw [← l.chart, ← map_gdiag]
  exact ⟨l.subAt h.2 d, l.subAt h.1 d⟩

lemma Lines.Within.subAt (h : L.Within v g b k) (l : P.Lens E v)
    (a : ι → (FrameC p.val)ˣ) :
    SubAt d (twist (L.eye P v) b a)
      (twist (L.eye P v) g (a * fun i => ruby p.val ^ k i)) := by
  rw [twist, twist, map_mul, ← mul_assoc _ (gdiag a),
    mul_assoc _ _ (L.eye P v * Fr.rat g), ← l.shrink, ← l.chart]
  exact (l.subAt h d).left _

lemma Lines.Matches.subAt (h : L.Matches v g b k) (l : P.Lens E v)
    (a : ι → (FrameC p.val)ˣ) :
    SubAt d (twist (L.eye P v) g (a * fun i => ruby p.val ^ k i))
      (twist (L.eye P v) b a) := by
  rw [twist, twist, map_mul, ← mul_assoc _ (gdiag a),
    mul_assoc _ _ (L.eye P v * Fr.rat g), ← l.shrink, ← l.chart]
  exact (l.subAt h.2 d).left _

namespace Scene

variable {s : Scene ι E κ}

omit [Fintype κ] in
lemma Good.frSplit [PlaceTower.LensAPI] (h : s.Good v) (P : PlaceTower) :
    FrSplit (s.L.eye P v) (s.Λ.fin p.val) :=
  h.splits.frSplit (P.lens E v h.unram)

lemma step (s : Scene ι E κ) (P : PlaceTower) (v : AbovePrime E p) :
    StepOn (s.path P v) (slit p.val) :=
  Sheet.step_path ..

lemma Good.upper [PlaceTower.LensAPI] (h : s.Good v) (P : PlaceTower) (T : ℝ) :
    SubTo T (s.path P v) (fun _ => Fr.rat (s.Λ.fin p.val)) :=
  fun _ _ => Sheet.upper _ _ (h.frSplit P) _

lemma Screen.bounds [PlaceTower.LensAPI] (h : s.Screen v b)
    (P : PlaceTower) (good : s.Good v) {T : ℝ}
    (small : ∀ a, T ≤ logP p.val * Real.exp (s.S.lo a)) :
    Bounds (s.Λ.fin p.val) b (s.path P v) T where
  step := s.step P v
  le := h.le good
  lower u hu := by
    rw [← twist_one (s.L.eye P v)]
    apply ((h u hu).subAt (P.lens E v good.unram) 1).trans
    rw [one_mul]
    exact (good.frSplit P).subAt fun i => by simpa using
      (s.S.fits_base _ u i small).2
  upper := good.upper P T

lemma Screen.exists_bounds [PlaceTower.LensAPI] (h : s.Screen v b)
    (P : PlaceTower) (good : s.Good v) :
    ∃ T : ℝ, 0 < T ∧ Bounds (s.Λ.fin p.val) b (s.path P v) T := by
  obtain ⟨a,h'⟩ := (Set.finite_range s.S.lo).bddBelow
  have hp := logP_pos p.val
  exact ⟨_, mul_pos hp (Real.exp_pos a), h.bounds P good fun i =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h' ⟨i,rfl⟩)) hp.le⟩

end Scene

end ArithmeticShtukas.Pulse
end OAI.NumberTheory.Langlands
