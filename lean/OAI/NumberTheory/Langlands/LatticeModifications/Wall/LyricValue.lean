module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mist

/-! # Two-stage value comparisons -/

@[expose] public section

noncomputable section
open Filter OAI.AlgebraicGeometry.Langlands.CFF

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open scoped Ultra

variable {I : Type} {G : Ground} (U : UFrame I) (F : FieldOver G)

def lyricVal : U.H F.K → U.H ℝ := U.map fun _ x => -Real.log ‖x‖

theorem lyricVal_mul {x y} (hx : x ≠ 0) (hy : y ≠ 0) :
    lyricVal U F (x * y) = lyricVal U F x + lyricVal U F y := by
  induction x using UFrame.Germ.ind; induction y using UFrame.Germ.ind
  rename_i x y
  apply (U.cls_eq (x := fun i => -Real.log ‖x i * y i‖)
    (y := fun i => -Real.log ‖x i‖ + -Real.log ‖y i‖)).mpr
  filter_upwards [Ultrafilter.eventually_not.mpr (mt U.cls_eq.mpr hx),
    Ultrafilter.eventually_not.mpr (mt U.cls_eq.mpr hy)] with i h g
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr h) (norm_ne_zero_iff.mpr g)]
  ring

theorem lyricVal_one : lyricVal U F 1 = 0 := by
  simpa using lyricVal_mul U F one_ne_zero one_ne_zero

theorem lyricVal_vIn (x) (h : IsUnit x) : lyricVal U F (F.vIn U x) = 0 := by
  have hn := mt (F.vRes_zero U x).mpr (h.map (F.vRes U)).ne_zero
  have hp := F.vIn_integral x
  generalize F.vIn U x = y at *
  induction y using UFrame.Germ.ind
  rename_i y
  rw [F.integral_cls] at hp
  change ¬ ∀ᶠ i in U.f, ‖y i‖ < 1 at hn
  apply (U.cls_eq (x := fun i => -Real.log ‖y i‖) (y := fun _ => 0)).mpr
  filter_upwards [hp, Ultrafilter.eventually_not.mpr hn] with i hi hi'
  rw [hi.antisymm (not_lt.mp hi'), Real.log_one, neg_zero]

variable {U F} (T : TwoStage F U)

theorem lyricVal_spec (x y : T.W) (hy : IsUnit y) (a : T.O) (ha : IsUnit a)
    (h : T.spec x = T.frac a * T.spec y) :
    lyricVal U F (T.generic x) = lyricVal U F (T.generic y) := by
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp hy
  obtain ⟨v,hv,hr⟩ := T.exists_glue (x*z) a (by
    rw [map_mul,h,mul_assoc, ← map_mul,hz,map_one,mul_one])
  have hu : IsUnit v := isUnit_of_map_unit T.reduce _ (hr.symm ▸ ha)
  have he : T.coarsen v * y = x := by rw [hv,mul_assoc,mul_comm z y,hz,mul_one]
  rw [← he,map_mul,T.coarsen_eq,lyricVal_mul _ _ (hu.map _).ne_zero (hy.map _).ne_zero,
    lyricVal_vIn _ _ _ hu, zero_add]

variable {D : FunctionField G.k} {b : I → Branch F.K G.k D.F}

theorem lyricVal_gen (m : Mist U F D b Set.univ) {x : D.Generic} (hx : x ≠ 0) :
    lyricVal U F (T.generic (m.gen T x)) =
      U.cls (fun i => (D.ord (b i).w x : ℝ) * -Real.log (b i).paramNorm) := by
  rw [m.generic_gen, lyricVal, U.map_cls]
  apply U.cls_eq.mpr
  filter_upwards [m.valid] with i hi
  rw [D.norm_eval _ hx, Real.log_rpow (hi trivial)]
  ring

theorem lyricVal_focus (m : Mist U F D b Set.univ)
    {w} (f : Mist.Focus U F D b w) {x : D.Generic} (hx : x ≠ 0) :
    lyricVal U F (T.generic (m.gen T x)) =
      U.cls (fun i => (D.ord w x : ℝ) * -Real.log (b i).paramNorm) := by
  rw [lyricVal_gen T m hx]
  apply U.cls_eq.mpr
  unfold Mist.Focus at f
  filter_upwards [f] with i hi; rw [hi]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
