module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Instrument.Drench
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.ForwardBasic
public import OAI.NumberTheory.Langlands.RayDefs
import OAI.NumberTheory.Langlands.IsGeoLine.LineInfinity
import OAI.NumberTheory.Langlands.UltraLimit.UltraTitsBridge
import OAI.NumberTheory.Langlands.RadialEnd
import OAI.Probability.Langlands.Cov.Dual
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps

/-!
# The limiting covariance chart

Also record how Busemann increments in this bath are read off from films.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics

open Noise Pitch EN Probability.Langlands.Cov _root_.Filter Fwd
open scoped Topology

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Setup E K} {υ I ι : Type} [Fintype υ] [Fintype ι] [DecidableEq ι]

theorem temper_one (b : Ori) : temper b (1 : Point ι) = 1 := by
  cases b <;> simp [temper]

theorem temper_sq (b : Ori) (P : Point ι) : temper b (temper b P) = P := by
  cases b <;> simp [temper]

namespace Calendar

open Probability.Langlands

open UltraLimit

variable (c : Calendar s υ I) [hv : Fact c.Valid] (l : ι → ℕ)

include hv in
theorem flood : Instrument.Flood (fun i => (c.d i).toInstrument) c.u :=
  ⟨hv.out.large, hv.out.eventually.mono fun _ h => h.ready⟩

variable [Thermal]

theorem dist_seat (P Q : Point ι) :
    Tendsto (fun i => dist ((c.d i).seat l P) ((c.d i).seat l Q)) c.u (𝓝 (dist P Q)) := by
  refine (c.flood.dist_splash l tendsto_const_nhds tendsto_const_nhds).congr' ?_
  filter_upwards [hv.out.eventually] with i hi
  rw [Date.seat, Date.seat, Stage.base, Stage.base, Screen.dist_adjoin_right, hi.rank, one_mul,
    hi.ready.dist_water]

def soak (P : Point ι) : c.Space l :=
  UltraLimit.mk (fun i => (c.d i).seat l P) (by
    apply UltraBound.of_tendsto (C := dist P 1)
    simpa using c.dist_seat l P 1)

theorem represents_soak (P : Point ι) :
    Represents (fun i => (c.d i).seat l P) (c.soak l P) :=
  represents_mk ..

@[simp] theorem soak_one : c.soak l 1 = 0 :=
  (c.represents_soak l 1).unique represents_zero


theorem dist_soak (P Q : Point ι) :
    dist (c.soak l P) (c.soak l Q) = dist P Q :=
  tendsto_nhds_unique ((c.represents_soak l P).tendsto_dist (c.represents_soak l Q))
    (by simpa using c.dist_seat l P Q)

variable (b : Ori)

theorem dist_chart (P Q : Point ι) :
    dist (c.soak l (temper b P)) (c.soak l (temper b Q)) = dist P Q := by
  rw [dist_soak]
  cases b <;> simp [temper, Cov.dist_inv]

private theorem chart_line (H : Herm ι) :
    IsGeoLine (fun t => c.soak l (temper b (exp (-t • H)))) := by
  have h (s t : ℝ) : dist (exp (-s • H)) (exp (-t • H)) = |s - t| * ‖H‖ := by
    simpa [Cov.pow] using dist_pow (exp (-H)) s t
  intro s t
  rw [dist_chart, dist_chart, h, h]
  simp

def basin : Response.Bath ι (0 : c.Space l) where
  pt P := c.soak l (temper b P)
  pt_one := by simp [temper_one]
  dist_pt := c.dist_chart l b
  plus H := titsEnd (fun t => c.soak l (temper b (exp (-t • H))))
  ray_plus H _ ht := by
    have := hv.out.complete l
    have h : IsGeoRay (fun t => c.soak l (temper b (exp (-t • H)))) :=
      fun _ _ _ _ => c.chart_line l b H _ _
    simpa [temper_one] using h.titsEnd_ray ht

theorem basin_opp : (c.basin l .low).Opp (c.basin l .high) where
  pt _ := rfl
  plus H := by simp [basin, temper]


theorem basin_line (H : Herm ι) :
    ConeOpposite ((c.basin l b).plus H) ((c.basin l b).plus (-H)) := by
  have := hv.out.complete l
  simpa [basin, titsBack] using (c.chart_line l b H).opposite

variable {c l}

theorem Rep.busemann_soak {z : c.Film ι} {ξ : Tits (c.Space l)} (h : c.Rep z ξ) (P Q : Point ι) :
    Tendsto (fun i => pairing ((c.d i).seat l P) (z i) - pairing ((c.d i).seat l Q) (z i))
      c.u (𝓝 (ξ.busemann (c.soak l P) (c.soak l Q))) := by
  simpa [radialEnd_busemann] using TitsRep.busemann h (c.represents_soak l P)
    (c.represents_soak l Q)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar
