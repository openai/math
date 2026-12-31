module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Pair

/-!
# Restricting pairs by masking a slot

At a station p and an endpoint in a single arc, any location mask on
the endpoint can be realized as an orbital mask. Its pane is precisely
the aperture of the smaller slot. This realizes restrictions (masks) for
pairs. On zoned cuts this clipping is exact.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck

open ArithmeticIntersections Seat Filter _root_.MeasureTheory

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
variable {F : Surface K S} {s : Side} {D : SideDeck k b F s}
variable {X Y U V : Shape K} {d : Shot} {w t : ℝ} {A : Alphabet}

open Measure

theorem maskForm (s : Side) (m : U.Mask X) :
    ∀ᵐ z ∂K.κ, s.form U.thick z ≠ 0 → s.form U.thick z = s.form X.thick z := by
  cases s
  · exact m
  · change ∀ᵐ z ∂K.κ, U.thick z ≠ 0 → U.thick z = X.thick z at m
    apply ((measurePreserving_inv K.κ).quasiMeasurePreserving.ae m).mono
    intro z hz ne
    simp [Side.form_high, Profile.dual] at ne ⊢
    rw [hz (by intro e; exact ne (by simp [e]))]

variable {C : R.Bundle} {p : Nat.Primes} {G G' G'' : Profile K.G} {M : k.Mask p}

structure Marks (M : k.Mask p) (G G' : Profile K.G) : Prop where
  orbit : k.Orbital p M
  mask (e) : (M e).indicator G.toFun =ᵐ[K.κ] G'

theorem marks (hm : U.Mask X) (a : Arc K p (s.form X.thick)) :
    ∃ M : k.Mask p, Marks M (s.form X.thick) (s.form U.thick) := by
  obtain ⟨M, h, hm⟩ := k.arc_orbital a (maskForm s hm)
  exact ⟨_, h, hm⟩

namespace Marks

variable (m : Marks M G G')
include m

theorem le (e) : ∀ᵐ z ∂K.κ, z ∈ M e → G z ≤ G' z := by
  filter_upwards [m.mask e] with z hz h
  rw [Set.indicator_of_mem h] at hz
  exact hz.le

theorem compl (h : (G' + G'').toFun =ᵐ[K.κ] G) :
    Marks (fun e => (M e)ᶜ) G G'' where
  orbit := m.orbit.compl
  mask e := by
    filter_upwards [h, m.mask e] with z hz hz'
    change G' z + G'' z = G z at hz
    by_cases h : z ∈ M e
    · rw [Set.indicator_of_mem h] at hz'
      rw [Set.indicator_of_notMem (show z ∉ (M e)ᶜ from not_not_intro h)]
      linarith
    · rw [Set.indicator_of_notMem h] at hz'
      rw [Set.indicator_of_mem (Set.mem_compl h)]
      linarith

variable [Arith.EvalRank]

theorem pane (H : k.Hall p w G) (hg : G'.toFun ≤ᵐ[K.κ] G) {a b} :
    k.pane C w p a b G M = k.aper C w p a b G' := by
  refine le_antisymm (H.pane_le_prefix m.orbit m.le) ?_
  rw [← (H.narrow hg).pane_full C a b m.orbit]
  · exact H.pane_widen C a b m.orbit hg
  · intro e
    filter_upwards [m.mask e] with z hz ne
    by_contra h
    exact ne (hz.symm.trans (Set.indicator_of_notMem h _))

end Marks

namespace Ready

variable [Arith.EvalRank] (r : D.Ready) (h : d.Setting k s X Y w t) (m : U.Mask X)
include r h m

local notation "ap" U:arg => k.aper (b.r.tile A) w d.p (-t) 0 (s.form (Shape.thick U))
local notation "zone" => k.Zoned (b.r.tile A) w d.p (-t) 0 (s.form X.thick)

theorem sp_mask (x : (F.slot X).Cut A) :
    D.sp d.p w t x ⊓ (ap U) = D.sp d.p w t ((F.res m).cut x) := by
  obtain ⟨_, M⟩ := marks (k := k) m (h.aims.form s).left_arc
  have H := r.hall h
  have pane := M.pane (C := b.r.tile A) (a := -t) (b := 0) H (rise s m.starts)
  have eq := SetUp.sp_read_prefix r.slot r.deck H h.broad_left M.orbit M.le
    m.starts x pane.ge
  have le := r.sp_le (t := t) (r.hp h) (grow m.starts h.broad_left) ((F.res m).cut x)
  rw [inf_comm]
  exact eq.trans (inf_eq_right.mpr le)

theorem pair_mask (x : (F.slot X).Cut A) (y : (F.slot Y).Cut A) :
    D.pair d w t x y ⊓ (ap U) = D.pair d w t ((F.res m).cut x) y := by
  rw [pair, inf_right_comm, r.sp_mask h m]
  rfl

theorem zone_sup_mask {x y} (hx : zone x) (hy : zone y) :
    (x ⊔ y) ⊓ (ap U) = (x ⊓ (ap U)) ⊔ (y ⊓ (ap U)) := by
  obtain ⟨_, M⟩ := marks (k := k) m (h.aims.form s).left_arc
  rw [← M.pane (r.hall h) (rise s m.starts)]
  exact (r.hall h).zone_sup hx hy M.orbit

theorem pair_mask_two (n : V.Mask Y) (x : (F.slot X).Cut A) (y : (F.slot Y).Cut A) :
    D.pair d w t x y ⊓ ((ap U) ⊓ (ap V)) =
      D.pair d w t ((F.res m).cut x) ((F.res n).cut y) := by
  rw [pair, pair, inf_inf_inf_comm, r.sp_mask h m]
  exact congrArg (_ ⊓ ·) (r.sp_mask h.flip n y)

theorem rk_pair_two (m' : V.Mask X) (add : (U.thick + V.thick).toFun =ᵐ[K.κ] X.thick)
    (x : (F.slot X).Cut A) (y : (F.slot Y).Cut A) :
    rk (D.pair d w t x y) =
      rk (D.pair d w t ((F.res m).cut x) y) +
      rk (D.pair d w t ((F.res m').cut x) y) := by
  obtain ⟨_, M⟩ := marks (k := k) m (h.aims.form s).left_arc
  have M' := M.compl <| by
    rw [← s.form_add]
    exact (s.form_ae_eq ..).mpr add
  rw [← r.pair_mask h m, ← r.pair_mask h m',
      ← M.pane (r.hall h) (rise s m.starts),
      ← M'.pane (r.hall h) (rise s m'.starts)]
  rw [(Halves.iff_rank ((r.hall h).pane_disjoint _ _ _ M.orbit)).mp
    ((r.zone_pair h x y).halves M.orbit), rk_ap_bot, add_zero]

end Ready
end OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck
