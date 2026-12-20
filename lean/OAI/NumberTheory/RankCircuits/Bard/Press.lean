module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import OAI.NumberTheory.RankCircuits.Bard.Stamp
public import OAI.NumberTheory.RankCircuits.Bard.Mist
public import OAI.NumberTheory.RankCircuits.MW.Rotor.Flight

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace MW.Palette

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} {R : Rotor C S}
  {w u : C.Loop} {a b : Cabinet.Ink} {v : C.Line}
  {c : ℝˢ} {X P : S.V.Flag}

theorem Blur.place (h : Blur R X (C.lamp w a) (v * C.lamp u b))
    (m : R.Moved w c a X P)
    (box : X.box c)
    (k : R.Mark b)
    (r : R.Ready u P)
    (ok : C.Works v) :
    R.Places u c v b X P where
  mark := k
  box := box
  paid := m.box
  ready := r
  near := by
    have d := h.fog
    rw [Cabinet.play_mul S.live ok (k.works u),
        (Cabinet.comm_play S.live ok (k.works u)).eq,
        HX.Obj.Iso.move_mul] at d
    exact Fog.trans m.near d

end MW.Palette

namespace Archive

open MW Arena ScaleSeq
variable [PlaceAPI] [SQ.Passage] (z : Archive) [z.Ukulele]

open scoped Square.CastFees
local notation "ρ" => topS.res

open Harp Sync
open scoped Cabinet

local notation "C" => z.harpCab
local notation "R" => z.harpRotor
local notation "G" => z.main.G
local notation "g" => gS.v

open Cabinet (Ink)
namespace Bale

variable {z} {u v w : Rod z.E} {α β : Ink}

open Palette

private def matchesLamp (x : z.Bale) (u v w : Rod z.E) (α β : Ink) :=
  (R).Mark β ∧
  Blur (R) x.flag ((C).lamp w α) ((C).lamp v α * (C).lamp u β)

variable {x : z.Bale}

private theorem place {p : z.Bale}
    (a : z.Pigment α)
    (m : (R).Moved w baleCap α x.flag p.flag)
    (le : p.Crackles u)
    (b : x.matchesLamp u v w α β) :
    (R).Places u baleCap ((C).lamp v α) β x.flag p.flag :=
  b.2.place m x.box b.1 ((p.ready _).mpr ⟨((p.ready _).mp m.ready).1, le⟩)
    (a.mark.works v)

private theorem purchase
    (a : z.Pigment α)
    (t : gS.Tiny x.cost)
    (k : x.Crackles u) (h : x.Crackles w)
    (s : x.matchesLamp u v w α β)
    (r : x.matchesLamp u v w (-α) (-β)) :
    x.Stamp u v α β (x.spark w false) := by
  obtain ⟨p,q,d⟩ : ∃ p q : z.Bale, (R).Deal w baleCap α x.flag p.flag q.flag :=
    let ⟨_,_,d⟩ := (R).brokers w z.harpCap a.mark x.box ((x.ready w).mpr ⟨by trop,h⟩)
    ⟨⟨_,d.plus.box⟩,⟨_,d.minus.box⟩,d⟩
  have m (b : Bool) : (R).pulse u b p.flag ≼ₐ[(R).B] 1 ∧
      (R).pulse u b q.flag ≼ₐ[(R).B] 1 := by
    trop -triggers only [Rotor.observer_pulse («R» := z.harpRotor) d.leak u b,(x.crackles_iff u).mp k b,
      (R).pulse_nn u b p.flag,(R).pulse_nn u b q.flag]
  refine ⟨p,q,
    place a d.plus ((p.crackles_iff u).mpr fun b => (m b).1) s,
    place a.neg d.minus ((q.crackles_iff u).mpr fun b => (m b).2) r,?_⟩
  have D := d.main
  rw [harpB] at D
  unfold cost at t ⊢
  xrtrop only [D,t,x.pulse w false,h false,a.charge]

private theorem dim_lamp (t : gS.Tiny x.cost) (k : x.Crackles u) :
    Dim (R) x.flag u :=
  dim_ready z.harpCap x.box ((x.ready u).mpr ⟨by trop,k⟩)

theorem stamp_center
    (a : z.Pigment α) (t : gS.Tiny x.cost)
    (ku : x.Crackles u) (kv : x.Crackles v) :
    x.Stamp u v α 0 (x.spark v false) := by
  have m {β} (b : z.Pigment β) : x.matchesLamp u v v β 0 := by
    refine ⟨(R).mark_zero,?_⟩
    rw [Cabinet.lamp_zero,show (C).lamp v β * 1 = (C).lamp v β by
      standardize; exact mul_one _]
    exact Blur.refl (b.mark.works v)
  exact purchase a t ku kv (m a) (by rw [neg_zero]; exact m a.neg)

theorem stamp_plus
    (a : z.Pigment α) {j : ℕˢ} (m : gS.Mod j) (t : gS.Tiny x.cost)
    (ku : x.Crackles u) (kj : x.Crackles (j • u))
    (kv : x.Crackles v) (kh : x.Crackles (v + j • u)) :
    x.Stamp u v α (j • α) (x.spark (v + j • u) false) := by
  have hit {β} (b : z.Pigment β) : x.matchesLamp u v (v+j • u) β (j • β) :=
    let r := (b.splash m).1
    ⟨r, ((dim_lamp t kv).loop_add (dim_lamp t kj) b.mark).trans
      (((dim_lamp t ku).loop_nsmul m b.mark r).times (b.mark.works v))⟩
  exact purchase a t ku kh (hit a) (by
    rw [show -(j • α) = j • (-α) by standardize; simp]
    exact hit a.neg)

theorem stamp_minus
    (a : z.Pigment α) {j : ℕˢ} (m : gS.Mod j) (t : gS.Tiny x.cost)
    (ku : x.Crackles u) (kj : x.Crackles (j • u))
    (kh : x.Crackles (v - j • u)) :
    x.Stamp u v α (-(j • α)) (x.spark (v - j • u) false) := by
  have hit {β} (b : z.Pigment β) : x.matchesLamp u v (v-j • u) β (j • (-β)) :=
    let r := (b.neg.splash m).1
    ⟨r, ((dim_lamp t kh).loop_sub (dim_lamp t kj) b.mark).trans
      (((dim_lamp t ku).loop_nsmul m b.neg.mark r).times (b.mark.works v))⟩
  refine purchase a t ku kh ?_ ?_
  · rw [show -(j • α) = j • (-α) by standardize; simp]
    exact hit a
  · simpa only [neg_neg] using hit a.neg

end Bale

end Archive
end OAI.NumberTheory.RankCircuits
