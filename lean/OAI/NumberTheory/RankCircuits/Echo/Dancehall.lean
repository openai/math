/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Lighthouse
public import OAI.NumberTheory.RankCircuits.Collision.Backbeat
public import OAI.NumberTheory.RankCircuits.Collision.Wave

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Collision.Dividend
open NSA HX Growth
set_option synthInstance.maxSize 4096


open Filter ScaleSeq Square Igneous Freeze VF Assembly SQ

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {I E : Type} [Fintype I]
variable {ξ ε : ℝˢ} {R : Compass F ξ ε} {L : Layout I E}
variable {j : L.d.Run} {χ : Window.Color}

theorem flash [Passage] (d : Dividend R L j χ) (leg : L.Legal (airspace z)) :
    z.torque.Flash (QS 30000) L.echoPrime ε ξ (L.blur z)
      (L.board z j ε) (F.ret y₀).Y (L.ideals F j ε χ) := by
  have rad : Rad ε := by trop only [R.tangent]
  have pos := rad.1
  have fair := L.board_fair z j leg pos
  refine ⟨by trop only, R.echo_photo L, L.blur_ok z, fair,
    leg.echo_bond pos, fun _ => rfl, ?_, ?_, ?_, d.echo⟩
  · obtain ⟨a,h,b⟩ := leg.echo_span ε
    exact ⟨a,h.1,fun i => ⟨(b i).1,(b i).2.le⟩⟩
  · intro i t
    exact ((F.wavy L.d (L.slot i) j rad χ).steady t).weaken (by trop only)
  · intro i
    apply (F.wavy L.d (L.slot i) j rad χ).near.mono
    change (L.board z j ε).d i/4 ≤ _
    linarith only [(fair.radius i).1]


/-- Echo seam, unmarked game. -/
theorem resonance [Soundness] [Tight] [Setup.Resonance]
    (d : Dividend R L j χ) (leg : L.Legal (airspace z))
    {lam : ℝˢ} {o : Output z}
    (x : Dawn o) (nn : 0 ≤ lam) (lim : lam ≼ 1)
    (sec : SectionFloor z (QS 30000) ε lam o ((F.ret y₀).K z.torque.len)) :
    (L.board z j ε).Ideal ε (L.center F j ε) (L.ideals F j ε χ) ∧
    ∀ᶠ b in Swell,
      (L.board z j ε).Echo z.torque (QS 30000) ε lam b (4 * L.blur z)
        (o.K z.torque.len) ((F.ret y₀).K z.torque.len) (L.center F j ε) (L.ideals F j ε χ) :=
  Setup.Resonance.echo (d.flash leg)
    ((F.dawn_ret (ns_std _)).backdrop (torquePost z) (by trop only) (by trop only))
    (sec.litFrom x (by trop only) (by trop only [R.tangent]) nn lim)

end OAI.NumberTheory.RankCircuits.Collision.Dividend
