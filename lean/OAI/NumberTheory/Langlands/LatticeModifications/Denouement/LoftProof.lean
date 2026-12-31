module

public import OAI.NumberTheory.Langlands.LatticeModifications.Denouement.LoftLaw.Loft
public import OAI.NumberTheory.Langlands.LatticeModifications.Capstan.Port
public import OAI.NumberTheory.Langlands.LatticeModifications.Denouement.Salary
public import OAI.NumberTheory.Langlands.LatticeModifications.Paid

import OAI.NumberTheory.Langlands.LatticeModifications.Turret
import OAI.NumberTheory.Langlands.LatticeModifications.Tripwire
import OAI.NumberTheory.Langlands.LatticeModifications.At

/-!
# Diced wages via Capstan
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Denouement

open _root_.CategoryTheory DG Collapse Lab PIT Wall Chord Teller

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false
set_option autoImplicit false

open Calibration Kneeboard

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    [SealLaw] [Price.InitialAPI] [CurtainLaw N]
    [LocalAPI N]

namespace Letter

variable {I D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {P : Counter S σ} {M : Machine I}
    {b : Berth M D P} {n : ℕ}

variable {a : b.feasible}
    {t : Performance (b.scene.sec .full).C N}
    (h : Letter b n a .full)

include h

/-- Paid admission for any script that can pass the Capstan criterion. -/
private theorem climb_loft
    (r : (b.scene.sec .full).Festive t)
    (w : h.Wired t)
    {s} (v : P.dir.Eligible s)
    (earn : Capstan.Earn N P.dir.desk s) :
    charge b a .full s ∈ (b.scene.sec .full).curtain t := by
  obtain ⟨k,hk,zero⟩ := h.top
  choose x thrust backs using h.thrust
  let V := b.scene.sec .full
  let U := (b.till a).home
  let W : Capstan.Wheel P.dir.desk V.C U.C :=
    ⟨look b a .full, _, x, k, h.valid.law, backs,
      fun X => (h.flat k X).map Iso.symm, zero, hk, fun e => h.valid.apart_zero e⟩
  obtain ⟨l,d⟩ := earn W
  obtain ⟨z,hz,low⟩ := climb h.valid.toReady h.on_.bond.healthy.tube_footing
    l (by norm_num : (0:ℝ) < 1 / 1000)
  have q : W.Ready (V.P.price z) (U.P.price z) t.action :=
    ⟨h.shows hz, fun {_ _} => w (thrust _) (thrust _) hz, r.regular⟩
  have staffed := Venue.staffed h.bench
  have complete : ∀ y ∈ P.footing.cone.tube, (V.P.price y).Complete :=
    fun _ hy => (h.ready.complete _ hy).price
  let D := dir t.action (V.P.price z)
  have win (π : ℂ →+ ℝ) (norm : ∀ z, |π z| ≤ ‖z‖)
      (read : ∀ f : Venue.Writer _, (fun X => π (f (V.P.χ X))) ∈ D) :
      (fun X => π (charge b a .full s X)) ∈ D := by
    apply d q low (r.lit hz) (complete z hz)
    · exact fun _ _ _ i => (congrArg π ((h.through v).isCharge i)).trans (map_add ..)
    · obtain ⟨c,-,bound⟩ := h.tariff v hz
      exact ⟨c,fun X => le_trans (norm _) (bound X)⟩
    · exact fun _ f u => ⟨_,read (Venue.symbol f),
        fun X x => congrArg π (h.inscribed v.sound u X x)⟩
  refine enter staffed r complete hz ⟨?_,?_⟩
  · exact win Complex.reAddGroupHom Complex.abs_re_le_norm
      (fun f => (CurtainLaw.writer staffed r f z hz).1)
  · exact win Complex.imAddGroupHom Complex.abs_im_le_norm
      (fun f => (CurtainLaw.writer staffed r f z hz).2)

end Letter

open Supply Emission

public theorem loftLaw [BookLaw] [DepositLaw] [AngleLaw] [LetterLaw]
    [Ocarina.PaidLaw N]
    (earn : ∀ {d : Desk} {s : d.Script} {i}, d.Diced s ((i+1)*128) [] i → Capstan.Earn N d s) :
    LoftLaw N := by
  constructor
  intro _ I K _ T R S x U F m p P D b j k c e h sings f s u i dice
  obtain ⟨t,g⟩ := Ocarina.PaidLaw.patron sings h .full
  have l : Letter D.berth (F.light j) h.sends.feasible .full :=
    LetterLaw.write h.served.on_ h.served.paid
  have tender := l.tender (A := x.scene U F m) (i := D.door)
    f.carnival.acoustic.ready (h.valid c) u
  have festive := g.carnival.toFestive
  have w := l.climb_loft festive (Letter.wired (F := house D) (q := P.bill) l g) u (earn dice)
  refine CurtainLaw.ticket (A := x.scene U F m) (t := t) (W := D.berth.scene.sec .full)
    f.carnival l.license festive ?_ tender (l.through u) w
  exact Hedge.yaw f.curtain k (relief.reindex 0 (fun _ _ => P.costs.E.zero_mem)) g.carnival.rides

end OAI.NumberTheory.Langlands.LatticeModifications.Denouement
