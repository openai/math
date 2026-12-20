/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Concert

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
set_option synthInstance.maxSize 4096


variable {z : Station} {k : Setup z}

open Prism Eng Filter

variable [Soundness] [Tight]


theorem Flash.perform {I : Type} [Fintype I]
    {m : Scale} {p : HPrime} {ε ξ η lam : ℝˢ}
    {Q : Board z (I × Bool)} {y : ∀ s, (z.X s).Flag} {L : Q.Flags}
    {X Y : k.space.Flag}
    (a : k.Flash m p ε ξ η Q y L) (center : k.Backdrop m Y y)
    (lit : k.LitFrom m ε lam X Y) :
    ∀ᶠ b in Swell, Q.Ideal ε (fun i => y (Q.s i)) L ∧
      Q.Echo k m ε lam b (4*η) X Y (fun i => y (Q.s i)) L := by
  have ph := a.photo
  have hit : ∀ᶠ q in Swell, ∀ i,
      Illuminated p m (side Q y L (i,true)) (side Q y L (i,false))
        q ε ξ η (ε/q) := eventually_all.mpr fun i =>
    (a.demo i).swell (by xtrop only [ph]) (by xtrop only [ph]) (by xtrop only [ph])
  obtain ⟨q,showing,qp,qi,qm⟩ := (hit.and (swell_pos.and (swell_inf.and
    (swell_lt m (by xtrop only [ph]))))).exists
  filter_upwards [swell_pos,swell_inf,swell_tiny (x := q⁻¹) (by xtrop),
    swell_tiny (x := ε) (by xtrop), swell_tiny (x := ξ) (by xtrop)]
    with b bp bi bq be bx
  let f : Scene k :=
    ⟨m,p,ε,ξ,ε/q,q,η,ε/b,a.range,ph,by xtrop,by xtrop,a.blur,by xtrop⟩

  have h : f.Stage Q y L Y := ⟨a,center,showing⟩
  exact ⟨h.ideal,h.echo lit (b := b) rfl (show b * ε ≺ 1 by xtrop)⟩

/-- Echo contract, given the SQ passage seams. -/
theorem resonance : Resonance where
  echo a center lit := by
    have hit := a.perform center lit
    exact ⟨hit.exists.choose_spec.1,hit.mono fun _ i => i.2⟩

end OAI.NumberTheory.RankCircuits.SQ.Setup
