module

public import OAI.NumberTheory.ShaAV.Disc.Defs
public import OAI.NumberTheory.ShaAV.Disc.Isometry
public import OAI.NumberTheory.ShaAV.Analytic.Composition

/-!
# Realizing points from a converging arc
-/

public section

open OAI.NumberTheory.RankCircuits.EC (World)

namespace SAV.AV.Params

variable {X : AV} {p : X.Params} {w : World} {t : Fin X.g → ℂ}

lemma disc_eq {x : X} (hx : X.coord x X.den ≠ 0)
    (h : ∀ j, X.aff x X.den j = w.sum ((p.arc 0).coord j) t) :
    p.disc w t = x := by
  have he : X.coord (p.disc w t) X.den ≠ 0 ∧
      ∀ j, X.aff (p.disc w t) X.den j = w.sum ((p.arc 0).coord j) t :=
    Classical.epsilon_spec (show ∃ y, X.coord y X.den ≠ 0 ∧
      ∀ j, X.aff y X.den j = w.sum ((p.arc 0).coord j) t from ⟨x, hx, h⟩)
  have hj (j) := (he.2 j).trans (h j).symm
  refine X.ext fun i j => ?_
  have hd := mul_ne_zero he.1 hx
  apply (div_left_inj' hd).mp
  rw [← div_mul_div_comm, ← div_mul_div_comm]
  change X.aff _ _ i * X.aff _ _ j = X.aff _ _ j * X.aff _ _ i
  rw [hj i, hj j, mul_comm]

lemma disc_at_zero (p : X.Params) (w : World) : p.disc w 0 = 0 :=
  disc_eq p.reg_zero.1 fun _ => by simp [PV.aff]

lemma arc_zero_aff (p : X.Params) (j) :
    (p.arc 0).aff X.den j = (p.arc 0).coord j := by
  simpa [den] using (p.arc 0).aff_lead j

/-- A convergence radius for the coordinate series of the arc at zero. -/
@[expose] def Converges (p : X.Params) (w : World) (r : Fin X.g → ℝ) : Prop :=
  ∀ j, w.Converges r ((p.arc 0).coord j)

namespace Converges

variable {r : Fin X.g → ℝ} (h : p.Converges w r)
include h

lemma point (ht : t ∈ w.disc r) :
    X.coord (p.disc w t) X.den ≠ 0 ∧
      ∀ j, X.aff (p.disc w t) X.den j = w.sum ((p.arc 0).coord j) t := by
  let z j := w.sum ((p.arc 0).coord j) t
  have hz : z X.den = 1 := by
    have e : (p.arc 0).coord X.den = 1 := by simpa [den] using (p.arc 0).norm
    simp [z, e]
  have hne : z ≠ 0 := fun e => zero_ne_one (by simpa only [e, Pi.zero_apply] using hz)
  have hcut (d) (P : MvPolynomial X.ι ℂ) (hp : P.IsHomogeneous d)
      (hv : ∀ x, P.eval (X.coord x) = 0) : P.eval z = 0 := by
    have e := (w.hasSeries_aeval P (fun j => (h j).hasSeries)).sum_eq ht
    rw [(p.arc 0).vanish hp hv, w.sum_zero] at e
    exact e.symm
  obtain ⟨x, c, he⟩ := X.cut_smul hne hcut
  rw [he, Pi.smul_apply, smul_eq_mul] at hz
  have hx : X.coord x X.den ≠ 0 := right_ne_zero_of_mul_eq_one hz
  have ha (j) : X.aff x X.den j = z j := by
    rw [PV.aff, he, Pi.smul_apply, smul_eq_mul, div_eq_iff hx]
    linear_combination -X.coord x j * hz
  rw [disc_eq hx ha]
  exact ⟨hx, ha⟩

lemma hasSeries (j) :
    w.HasSeries r (fun t => X.aff (p.disc w t) X.den j) ((p.arc 0).coord j) :=
  (h j).hasSeries.congr (fun _ ht => ((h.point ht).2 j).symm)

lemma eval [SmoothKit] (ht : t ∈ w.disc r) :
    p.eval (p.disc w t) = t := by
  funext a
  have hsum : w.HasSeries r (fun u => p.eval (p.disc w u) a) (p.evalInf (p.arc 0) a) := by
    unfold Params.eval evalInf
    apply w.hasSeries_sum
    intro j _
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply, arc_zero_aff]
    exact (w.hasSeries_C _ _).mul (h.hasSeries j)
  rw [evalInf_arc_zero] at hsum
  exact (hsum.sum_eq ht).symm.trans (w.sum_X ..)

lemma act_of_map {w' : World} {g : OAI.NumberTheory.ShaFiniteness.AutC} (hg : X.Stable g)
    (hm : ∀ j, MvPowerSeries.map g.toRingHom ((p.arc 0).coord j) = (p.arc 0).coord j)
    (hw : ∀ z, w'.v (g z) = w.v z) (ht : t ∈ w.disc r) :
    X.act g (p.disc w t) = p.disc w' (g ∘ t) := by
  symm
  apply disc_eq
  · rw [hg.coord_act]
    exact (map_ne_zero_iff _ g.injective).mpr (h.point ht).1
  intro j
  rw [PV.aff, hg.coord_act, hg.coord_act, ← map_div₀]
  have hs := (h.hasSeries j t ht).map g.toRingHom hw
  rw [hm] at hs
  exact hs.eq.symm

end Converges
end SAV.AV.Params
