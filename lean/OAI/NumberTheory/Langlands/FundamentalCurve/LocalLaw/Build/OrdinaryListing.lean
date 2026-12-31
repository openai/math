module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.OrdinaryCost
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Recession
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.ChartLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.UL.ValidUL
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.ValidStage

/-!
# Flatness at ordinary prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type} [Fintype I]
variable {L : Type} [Lattice L] [Ranked L] [Window L]

theorem Family.quote_dose (F : Family D) (z : Vec I) {a : D} (ha : a ∈ Subgroup.center D)
    (l : List (Label D I)) (c) :
    F.quote z (l.map (dose (scale a))) (scale a*c) = scale a * F.quote z l c := by
  have e : dose (scale a) = Label.lift (fun _ : I => a) := by
    funext p
    refine Label.ext rfl rfl (funext fun x => ?_)
    rw [dose_f (scale_pos _).le,Label.lift_f,liftTest,
      ← (Subgroup.mem_center_iff.mp ha x),mul_inv_cancel_right]
  rw [e, F.quote_lift _ _ _ z _ _ (scale_pos _) (fun _ => mul_comm ..)]

variable {F : Family D} {z : Vec I} {o : L} {A : Label D I → Clip L}

theorem Listing.calibrated (g : Listing F z o A) {p} (h : Fits z p) :
    Calibrated o (A p) where
  tight := g.tight h
  scale c n := by
    obtain ⟨a,ha,t⟩ := F.central
    have k (x) (hx : 0 < x) :
        (A (dose (scale a*x) p)).pay o (scale a*x*c) =
          scale a * (A (dose x p)).pay o (x*c) := by
      rw [mul_assoc, dose_mul (scale_pos a).le hx.le, g.echo,g.echo,
        ← F.quote_dose z ha,List.map_singleton]
    have s := g.toValid.scalable p c
    rw [← (g.toValid.dose_nat p n).pay, s.homogeneous (Real.one_lt_exp_iff.mpr t) k n
      (Nat.cast_nonneg _), one_mul,dose_one]

namespace Family

variable (F : Family D) {N : Type} (w : N → Vec I) (z : Vec I) (u : Ultrafilter N)

abbrev center : UL.Space u (fun n => F.cost (w n) z) := UL.base u _

abbrev ask (p : Label D I) : Clip (UL.Space u (fun n => F.cost (w n) z)) :=
  UL.clip u _ fun n => F.act (w n) p

theorem listing (wide : Tendsto w u atTop) :
    Listing F z (F.center w z u) (F.ask w z u) where
  toValid := UL.valid u (fun _ => F.valid _ z)
  pay l c := by
    unfold ask
    rw [← UL.clip_list (fun n => F.act (w n))]
    simp_rw [← F.acts_prod]
    exact tendsto_nhds_unique ((UL.obs_base u _).pay _ c) ((F.tendsto_pay z l c).comp wide)

end Family
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
