/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Sweep.Run

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Game

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck}
variable [Soundness]

variable {a : Game k I} {f g : a.Profile} {c e : z.G.R} {Z P Q : k.space.Sub}

theorem value_sky (m : k.T.Mod c) (g : a.Profile) (P) :
    k.T.Mod (a.value g c P - k.sky.d P).val := by
  unfold value; vfocus_sum
  intro d; rw [Scale.R.val_sub]
  exact a.b.pay_sky m _ _

theorem value_tilt (g : a.Profile) (c e P) :
    a.value g e P = a.value g c P + (e-c) * P.dim := by
  rw [formula,formula]; ring

/-- Crossing slack for a pair of wins. -/
theorem Win.crossing (w : a.Win f c Z) (v : a.Win g e Q)
    (m : k.f.Mod c) (n : k.f.Mod e) (le : f ≤ g) (p : k.Fixed P) :
    (a.value f c P + (e-c) * P.leak Q).val ≤ₐ[k.T.v] a.value f c Z := by
  by_cases h : k.Safe P
  · have s := (v.regular n).safe
    have sort : (a.value f c P + a.value g c Q).val ≤ₐ[k.J.v]
        (a.value f c (P ⊓ Q) + a.value g c (P ⊔ Q)).val := by
      unfold value; vfocus_sum
      exact fun d => Bank.pay_sort (a.support f d) (a.b.mask_mono (a.state_mono le d))
        le_rfl h s
    have inf := w.bound _ (p.inf v.fixed)
    have sup := v.bound _ (p.sup v.fixed)
    rw [value_tilt g c e,value_tilt g c e] at sup
    rw [Sub.leak_eq]
    xrtrop only [sort,inf,sup]
  · have t : k.T.Mod c := by xtrop only [m]
    have le : z.r.Mod (P.leak Q) := by xrtrop only [P.leak_le_dim Q,P.leak_nonneg Q,P.dim_le,k.dim_space]
    xrtrop only [le,h,(w.regular m).safe,k.sky_upper P,value_sky t f P,value_sky t f Z,m,n]

end OAI.NumberTheory.RankCircuits.SQ.Setup.Game
