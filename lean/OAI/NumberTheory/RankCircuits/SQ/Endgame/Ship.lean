/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Endgame.Canals
public import OAI.NumberTheory.RankCircuits.SQ.Endgame.Settlement

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Eng.Tableau.Study

open Growth NSA Tally HX HX.Obj Square Square.Curve Setup Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums Sweep.SumPlus

variable {z : Station} {k : Setup z} {I : Type} [Fintype I]
variable [Soundness] [Tight]
variable {t : Tableau k I}

variable (s : t.Study)


variable {L : t.Flags} (w : t.Ideal t.ε t.y L) {E : Type}

def loss (w : t.Ideal t.ε t.y L) (i) :=
  (s.u.loss s.draw (t.template w i)).val

omit [Soundness] [Tight] in
private theorem over_le {i} (X Y : t.Flag i) :
    X.over Y ≤ z.G.res (t.s i).mu * X.nd Y := by
  rw [← k.unit_slot (t.good_f i),mul_comm]
  apply le_trans (X.over_le_d₁ Y)
  rw [← div_le_iff₀ (z.X (t.s i)).volumeUnit_pos, ← Flag.nd₁_eq]
  exact X.nd₁_le_nd Y

theorem loss_le (i) :
    0 ≤ s.loss w i ∧
    s.loss w i ≤ (z.G.res (t.s i).mu *
      ((t.y i).nd (s.C i) + (s.T i).nd (L i))).val := by
  constructor
  · show 0 ≤ s.u.loss s.draw _
    exact add_nonneg (Flag.over_nonneg ..) (Flag.over_nonneg ..)
  show s.u.loss s.draw _ ≤ _
  rw [mul_add]
  apply add_le_add (over_le (t.y i) (s.C i))
  change ((s.T i).shift (-t.r i) (by xtrop)).over ((L i).shift (-t.d i) (by xtrop)) ≤ _
  apply le_trans _ (over_le (s.T i) (L i))
  exact le_trans (Flag.over_mono_left
    (Flag.shift_mono (mb := show z.G.Mod (-t.d i) by xtrop) le_rfl (by xtrop)) _)
    (Flag.over_shift ..).le

theorem loss_size (i) : t.m.Mod (s.loss w i) := by
  xrtrop only [s.loss_le w i,(t.y_fits i).nd (s.C_fits i),
    (s.target i).fits.nd (t.ideal_fits w i)]

variable {δ : ℝˢ}

theorem Sharp.C_near {s : t.Study} (h : s.Sharp δ L) (i) :
    ((t.y i).nd (s.C i)).val ≺ t.ε := by
  let r : Span z.G (-t.r i) (t.r i) := t.game.circle (main i)
  have d := r.clamp_move (s.T i) (s.P i) (L i) (t.y i)
  rw [r.clamp_of (h.step i).symm] at d
  change (s.C i).nd (t.y i) ≤ _ at d
  rw [Flag.nd_comm]
  xrtrop only [d,h.near i,s.P_near i]

theorem loss_small (h : s.Sharp δ L) (i) :
    s.loss w i ≺ t.ε ^ 2 := by
  xrtrop only [s.loss_le w i,h.C_near i,h.near i]

def due (w : t.Ideal t.ε t.y L) (e : t.Edge k) :=
  ((t.canal e).rent s.u s.draw (t.template w _) (t.template w _)).val

theorem due_le (e : t.Edge k) :
    s.due w e ≼ s.loss w e.low + s.loss w e.high := by
  simp only [due,Sweep.Canal.rent,Sweep.α,Sweep.r,speed_eq,radius_eq,
    ← mul_add, ← mul_assoc,Scale.R.val_mul,Scale.R.val_add,loss]
  xrtrop only [t.depth e]

variable [Fintype E] (routes : t.Routes k E)

def rent (w : t.Ideal t.ε t.y L) (routes : t.Routes k E) :=
  ((t.lines routes).rent s.u s.draw (t.template w)).val

theorem rent_sum : s.rent w routes = ∑ e, s.due w (routes.edge e) := by
  rw [rent,Sweep.Lines.rent,val_sum]; rfl

theorem rent_size : t.m.Mod (s.rent w routes) := by
  rw [s.rent_sum]
  refine mod_finset_sum _ (fun i _ => ?_)
  xtrop only [s.due_le w (routes.edge i),
    s.loss_size w (routes.edge i).low,s.loss_size w (routes.edge i).high]

theorem rent_small (h : s.Sharp δ L) :
    s.rent w routes ≐[t.ε ^ 2] 0 := by
  rw [s.rent_sum]
  focus_sum; intro i
  xtrop only [s.due_le w (routes.edge i),
    s.loss_small w h (routes.edge i).low,s.loss_small w h (routes.edge i).high]

theorem ship :
    (routes.reward t.y L).val ≤ₐ[k.g.v]
      s.stash (t.lines routes).towns + s.rent w routes := by
  rw [t.value w,stash,rent,← Scale.R.val_add]
  exact (t.lines routes).ship s.u (fun _ _ e => Sum.inl.inj e)
    s.draw (t.template w) s.paid (fun e => t.tag_ok (routes.edge e))

include s w in
theorem reward_bound :
    t.m.Mod (max (routes.reward t.y L).val 0) := by
  xtrop only [s.ship w routes,s.rent_size w routes,s.stash_mod (t.lines routes).stop]

theorem Sharp.ship {s : t.Study} (h : s.Sharp δ L) :
    ∃ stop, Funded k stop ∧
      (routes.reward t.y L).val ≲[t.ε ^ 2] s.stash stop := by
  refine ⟨_,(t.lines routes).stop,?_⟩
  xtrop only [s.ship h.ideal routes,s.rent_small h.ideal routes h]

end OAI.NumberTheory.RankCircuits.SQ.Eng.Tableau.Study
