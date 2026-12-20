/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Air
public import OAI.NumberTheory.RankCircuits.Assembly.Dock
public import OAI.NumberTheory.RankCircuits.Analytic.HW

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096



theorem Cab.lease (F : Cab z) : F.Lease := by
  refine ⟨2^z.E.r,one_le_pow₀ (by norm_num),fun p =>
    ⟨F.dawn (ns_std p),fun {_} hw => ?_⟩⟩
  have h := F.rough (ns_std p) hw
  rw [HPanel.charge_std,
    show (2:ℝˢ)^z.E.r * std p.charge = std (2^z.E.r * p.charge) by
      rw [std_mul, std_pow, std_ofNat], Scale.res_std] at h
  exact h
