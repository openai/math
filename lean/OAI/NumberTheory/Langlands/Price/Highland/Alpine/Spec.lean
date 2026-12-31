module

public import OAI.NumberTheory.Langlands.Price.Highland.Alpine.Way
import OAI.NumberTheory.Langlands.Price.Comparison

/-!
# Peak specification
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price.Highland.Alpine
open Complex (I)
open Filter Topology Set
open DG CategoryTheory

variable {C : DGCat.{0}} [Stable C] {ι : Type} {U : UFrame ι}
  {K : BUP U (fun _ => C)} {p : Zoom K}

lemma spec [BUP.Law] [U.CI] (h : Alpine p) :
    p.Spec (plan.γ p.D) (plan.bound p.D p.A) where
  match_all _ a := h.matching a
  seed := h.seed
  switch := h.switch
  stable := stable
  full := h.full
  iso _ _ := iso
  display := h.display
  carry := by
    have y := h.drop.y_pos
    filter_upwards [pos h,small h y] with i s t
    refine ⟨coarse h.drop s i0 (above y), fun X =>
      (mass_bridge h.drop s t (div_self y.ne').le X).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right covers.carry (pow_pos y _).le)
      (mass_nonneg _ _)
  coeff x r k := by
    have q := h.trail (Iso.refl (K.ob x))
    refine ⟨_, q.fixed_limit k, q.fixed_low, ?_, (q.fixed_bound k).trans ?_⟩
    · rintro rfl; exact q.rigid_sign r
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right covers.coeff (pow_pos h.drop.y_pos _).le) (mass_nonneg _ _)
  fixed_bounded a ar w :=
    ⟨shore_sends h.drop w (above h.drop.y_pos), fun X =>
      (shore_mass h.drop a h.drop.y_pos ar w X).trans
        (mul_le_mul_of_nonneg_right covers.boundary (mass_nonneg _ _))⟩
  tiny_bounded r := by
    have w := h.tinyWay r
    filter_upwards [w.coarse,w.cost] with i c m
    exact ⟨c, fun X =>
      (m X).trans (mul_le_mul_of_nonneg_right covers.tiny (mass_nonneg _ _))⟩
  tiny {N Q L E M H G R F} r src dst := by
    have w := h.tinyWay r
    have sends : H.Sends R F 0 :=
      ⟨fun _ _ g => by rw [sub_zero]; exact w.ge h src dst g,
        fun _ _ => w.low h src dst⟩
    refine sends.display dst.exact (h.regular src) fun X => ?_
    rw [← src.base.charge]
    obtain ⟨x,⟨e⟩⟩ := h.rep (G.obj X)
    refine tendsto_nhds_unique ((dst.charge X x e).congr' ?_)
      ((h.trail e).tiny_limit (src.rigid X))
    filter_upwards [r,pos h] with i z s
    rw [Zoom.tinyScale, scale_Z _ (by positivity), charge_residue h.drop z]
    simp
  fixed {N Q L E M H G R F a rr} b ar r src dst := by
    have w := h.fixedWay b ar r
    refine at_budget covers b (div_pos b h.drop.y_pos) ar (h.regular src) dst.exact
      (fun _ _ => w.ge h src dst) (fun _ _ => w.low h src dst) (fun X => ?_) (w.mass h src dst)
    rw [← src.base.charge, ← src.base.mass]
    obtain ⟨x,⟨e⟩⟩ := h.rep (G.obj X)
    rw [tendsto_nhds_unique ((dst.charge X x e).congr'
      (r.mono fun _ z => charge_residue h.drop z _)) ((h.trail e).fixed_eval (-a))]
    exact (h.trail e).fixed_error (src.rigid X) b ar

lemma closedPeak [BUP.Law] : PeakAPI :=
  ⟨Classical.epsilon_spec (p := PeakConstants.Valid) ⟨plan, fun h => spec h⟩⟩

end OAI.NumberTheory.Langlands.Price.Highland.Alpine
