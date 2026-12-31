module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Hull
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar.Package
import OAI.Probability.Langlands.AxialHermitianDirections
import OAI.Probability.Langlands.Cov.Invariance
import OAI.NumberTheory.Langlands.Tits.BusemannPairing

/-!
# Pure echoes and console assembly

Frame change brings a pure line to an axis, where the price slope is
exactly that of the bath ray. Test all points on that ray and recover
the endpoint using the Busemann pairing formula.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics

open Probability.Langlands

open Noise Pitch EN Cov _root_.Filter Fwd
open scoped Topology

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Setup E K} {υ I ι : Type} [Fintype υ] [Fintype ι] [DecidableEq ι]

private theorem pure_test {X : Type} [MetricSpace X] [CAT0 X] [CompleteSpace X]
    {p : X} (D : Response.Bath ι p) (ξ : Tits X) (hξ : dist ξ 0 ^ 2 = 1)
    {H : Herm ι} (hH : ‖H‖ = 1)
    (h : ∀ t : ℝ, ξ.busemann p (D.pt (exp (t • H))) = t) :
    ξ = D.plus H := by
  have hp : - pairing ξ (D.plus H) = -1 := by
    refine tendsto_nhds_unique (ξ.tendsto_pairing (D.plus H) p) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [D.ray_plus H ht.le, h, neg_div, div_self ht.ne']
  have hs := (D.plus H).dist_ray_base p zero_le_one
  rw [one_mul, D.ray_plus H zero_le_one, dist_comm] at hs
  have hs' : dist (D.plus H) 0 = 1 := by
    have hd := D.dist_pt 1 (exp (-(1:ℝ) • H))
    rw [D.pt_one, hs, Cov.dist_one, log_exp] at hd
    simpa [hH] using hd
  rw [pairing, hs', hξ] at hp
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  linarith

namespace Calendar

open Stem

variable (c : Calendar s υ I) [Fact c.Valid] [Thermal] (l : ι → ℕ)
  {κ : Type} [Fintype κ] (R : c.Keys κ) (b : Ori)


theorem utters_zero : c.Utters R b (fun _ => 0) 0 := by
  cases b
  · rw [Utters,map_zero]
    ext x
    change 0 = ∑ i, (0 : c.Scalar) • x i
    simp
  · rw [Utters,map_zero]
    ext t i
    exact (zero_smul c.Scalar t).symm

variable [Fuzz]

theorem echo_pure {y : c.StemVec ι} (hy : ‖coast y‖ = 1) :
    c.echo l R b (fun _ : Fin 1 => 0) (fun _ => y) =
      (c.basin l b).plus (Herm.square (coast y)) := by
  have hf := c.free_one hy
  have := (Fact.out : c.Valid).complete l
  apply pure_test
  · simpa using c.echo_speed l R b (fun _ => 0) hf
  · simp [hy]
  intro t
  obtain ⟨i⟩ : Nonempty ι := by
    by_contra h
    have := not_nonempty_iff.mp h
    simp [Subsingleton.elim (coast y) 0] at hy
  obtain ⟨F,hF,hFy⟩ := exists_rotate (x := axis i) (y := coast y) (by rw [hy,norm_axis])
  have he := c.echo_frame l R b (fun _ => 0) F hf
    (y := fun _ => c.constant (axis i)) (fun _ => by
      rw [← hFy, star_of_fix_one hF, coast_constant, ← LinearMap.comp_apply,
        ← ev_mul, inv_mul_cancel]
      simp) 1 (exp (t • Herm.square (axis i)))
  rw [hF, (c.basin l b).pt_one, rotate_square hF, hFy] at he
  rw [he]
  exact (c.echo_read l R b (c.utters_zero R b) (.bare i)).clear_axis t


def fountain : c.Console l where
  bath := c.basin l
  seat b P := c.represents_soak l (temper b P)
  opp := c.basin_opp l
  line := c.basin_line l
  pure R b := c.echo_pure l R b
  frame R b v _ hx F := c.echo_frame l R b v F hx (fun _ => rfl)
  stamp _ _ _ _ _ h := h.stamp

theorem hosted : Hosted s υ := by
  intro _ c _ _ _ _ l
  exact ⟨c.fountain l⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar
