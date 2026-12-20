/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Biscuit.Sale

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Ink

open Ballet Sticky



lemma wind_one (d : Recipe) (q : Strip) {a : ℝ} (h : Sticky.IsSign a) (i) :
    |band d q 0 a i| ≤ 1 := by
  rw [band_eq,std_zero,zero_add]
  rcases h with rfl|rfl <;>
    rcases color_sign d q i with e|e <;>
      rw [e] <;>
        have t := u_abs i <;>
          standardize with t <;> simpa

variable [PlaceAPI] {z : Archive} {F : Cab z}
variable [Keeps z] [SQ.Passage] [SQ.PassagePlus]

lemma tickets {G : Gear z.rankR} {ε : ℝˢ} (e : Oval ε)
    (f : z.torque.f.Mod ε⁻¹)
    (dy : Discrepancy F y₀ y₀ ε⁻¹)
    (dx : Discrepancy F G.ex y₀ ε⁻¹)
    {C} (c : Major z C) (d : Recipe) (q : Strip) :
    (F.dance G d q ε).Quota (z.torque.body (q.slot ε) 0) (2 * tag C) where
  gate j p u := by
    obtain ⟨_,_,h⟩ := e.pie F p u q
    exact ⟨_,h.gate G dy dx,h.price f c⟩
  ramp j _ _ := by
    rw [← Flag.smul_eq]
    change Capped (Ballet.fee _ _ (F.mark d q j ε (q.slot ε) • z.main.rampX (q.slot ε))) _
    rw [mark_ramp _ _ _ _ e]
    exact sold2 e f (z.fixture.voucher_rampX (by xtrop only [e.oven q])) (.zero _ _ e) c
  jitter j a _ h := by
    rw [← Flag.smul_eq]
    change Capped (Ballet.fee _ _ (F.mark d q j ε (q.slot ε) • ribbon d q F (q.slot ε) 0 a)) _
    rw [mark_ribbon _ _ _ _ e]
    have y := ribbon_striped d q F (e.oven q) 0 a
    have b := y.box (e.oven q).wire (r:=1) (fun i => by rw [wrap,icomp_apply]; exact wind_one d q h _)
    have v := z.fixture.voucher_striped (by xtrop only [e.oven q]) z.hawser b y
    exact sold2 e f v (.zero _ _ e) c

open Filter

theorem choreo (F : Cab z) (pas : F.PAS) (port : F.PortEnd) : F.Choreography := by
  intro G
  obtain ⟨C,c⟩ := major z
  have n : NS y₀ := ns_std _
  have n' : NS G.ex := ns_std _
  apply via_swell
  filter_upwards [swell_pos,swell_inf,swell_lt gS (by xtrop),swell_lt z.torque.f (by xtrop),
    crisp pas port n n,crisp pas port n' n] with u p i s t dy dx
  have e : Oval u⁻¹ := by xtrop
  refine ⟨2 * tag C, by linarith [tag_one c.1], tickets e (by xtrop) ?_ ?_ c⟩
  · rwa [inv_inv]
  · rwa [inv_inv]
