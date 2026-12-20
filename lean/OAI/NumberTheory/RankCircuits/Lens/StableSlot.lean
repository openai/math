/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.StableScalar

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

namespace Station
open Params Chassis Sheets Plates Trial Factory

variable {z : Station} {g : Scale} {s t : Slot}
variable {U : (z.X s).Sub} {V : (z.X t).Sub}

namespace ScalarStable

theorem of_whole (hs : z.Live s) (gd : g ≤ z.d)
    (stable : ∀ c : z.k.K, NF.Whole c → g.Mod (NF.home c / z.n) →
      (z.ver s (z.scalar c)).image U ⊆ₐ[g] U) :
    z.ScalarStable s g U :=
  ScalarStableFor.of_whole (z.action hs).toVertAction gd stable

theorem br_image (h : z.ScalarStable s g U)
    (hs : z.Live s) (gd : g ≤ z.d) {A} (a : z.CheapB A) :
    z.ScalarStable s g ((z.br s A).image U) :=
  h.image fun _ _ => (z.br_scalar_comm hs (by trop) a).symm

theorem br_preimage (h : z.ScalarStable s g U)
    (hs : z.Live s) (gd : g ≤ z.d) {A} (a : z.CheapB A) :
    z.ScalarStable s g ((z.br s A).preimage U) :=
  h.preimage fun _ _ => (z.br_scalar_comm hs (by trop) a).symm

theorem res_image (h : z.ScalarStable s g U)
    (hs : z.Live s) (gd : g ≤ z.d) (ht : t ≤ s) :
    z.ScalarStable t g ((z.res s t).image U) :=
  h.image fun _ _ => (z.res_ver hs ht (by trop)).symm

theorem res_preimage (h : z.ScalarStable t g V)
    (hs : z.Live s) (gd : g ≤ z.d) (ht : t ≤ s) :
    z.ScalarStable s g ((z.res s t).preimage V) :=
  h.preimage fun _ _ => (z.res_ver hs ht (by trop)).symm

end ScalarStable

namespace Stable

theorem br_image (h : z.Stable s g U)
    (hs : z.Live s) (gd : g ≤ z.d) {A} (a : z.CheapB A) :
    z.Stable s g ((z.br s A).image U) :=
  h.image (z.rad_br hs a) fun _ _ => (z.br_scalar_comm hs (by trop) a).symm

theorem br_preimage (h : z.Stable s g U)
    (hs : z.Live s) (gd : g ≤ z.d) {A} (a : z.CheapB A) :
    z.Stable s g ((z.br s A).preimage U) :=
  h.preimage (z.rad_br hs a) fun _ _ => (z.br_scalar_comm hs (by trop) a).symm

theorem res_image (h : z.Stable s g U)
    (hs : z.Live s) (gd : g ≤ z.d) (ht : t ≤ s) :
    z.Stable t g ((z.res s t).image U) :=
  h.image (fun x => (z.res_rad hs ht x).symm) fun _ _ => (z.res_ver hs ht (by trop)).symm

theorem res_preimage (h : z.Stable t g V)
    (hs : z.Live s) (gd : g ≤ z.d) (ht : t ≤ s) :
    z.Stable s g ((z.res s t).preimage V) :=
  h.preimage (fun x => (z.res_rad hs ht x).symm) fun _ _ => (z.res_ver hs ht (by trop)).symm

end Stable
end Station
end OAI.NumberTheory.RankCircuits.Square
