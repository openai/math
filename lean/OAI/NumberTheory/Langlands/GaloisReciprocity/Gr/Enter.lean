module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Trim

/-!
# Entrance criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

open ArithmeticIntersections Arith Mixed
open Filter
open scoped Topology

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
  {r : Base.Relay U A B} {n : I → ℕ}

abbrev ScoreProfile := Profile (⊥ : GField).G

namespace Scene

variable (s : Scene r n)

abbrev slot (w : ℝ) (f : ScoreProfile) : (s.rail w).Cuts :=
  fun i => (s.s i).slot w ⊥ f

variable [∀ i, (A i).R.Coherent]

structure Entered : Prop extends s.Path where
  spindle : ∀ᶠ i in U.f, (s.s i).Valid (A i).pal {⊥} 1
  box {w} (D : Box 0.54) : D.mass < w → D.band.len < 0.01 → ∀ᶠ i in U.f, ∀ j,
    s.k i j * D.mass ≤ rk (s.box w D i ⊓ s.c w i j)

variable {s} {w : ℝ}

theorem Entered.holds (h : s.Entered) (hw : 0 ≤ w) :
    ∀ᶠ i in U.f, ((s.s i).node w).Holds (A i).pal {⊥} 1 w ((s.s i).slot w) :=
  h.spindle.mono fun _ hi => hi.holds hw

theorem Entered.active (h : s.Entered) (hw : 0 ≤ w) :
    ∀ᶠ i in U.f, Price.IsActive ((A i).pal ⊥) _ 1 w ((s.s i).slot w ⊥) :=
  (h.holds hw).mono fun _ hi => hi.active rfl

theorem Entered.slot_rank (h : s.Entered) (hw : 0 ≤ w) (f) :
    ∀ᶠ i in U.f, rk (s.slot w f i) = min w f.mass :=
  (h.active hw).mono fun _ hi => (hi.slot_rank f).trans (one_mul _)

theorem Entered.slot_full (h : s.Entered) (hw : 0 ≤ w) {f : ScoreProfile} (hf : w ≤ f.mass) :
    ∀ᶠ i in U.f, s.slot w f i = ⊤ := by
  filter_upwards [h.slot_rank hw f, (h.ready hw).width] with i hi hr
  refine eq_of_le_of_rk_ge le_top ?_
  rw [hi, min_eq_left hf, Sb.rk_top]
  exact hr.le

theorem Entered.slot_empty (h : s.Entered) (hw : 0 ≤ w) {f : ScoreProfile} (hf : f.mass = 0) :
    ∀ᶠ i in U.f, s.slot w f i = ⊥ := by
  filter_upwards [h.slot_rank hw f] with i hi
  symm
  refine eq_of_le_of_rk_ge bot_le ?_
  rw [hi, hf, min_eq_right hw, rk_bot]

theorem Entered.slot_le (h : s.Entered) (hw : 0 ≤ w) {f g : ScoreProfile} (hle : f ≤ g) :
    ∀ᶠ i in U.f, s.slot w f i ≤ s.slot w g i :=
  (h.active hw).mono fun _ hi => hi.mono hle

theorem Entered.slot_sup (h : s.Entered) (hw : 0 ≤ w) (f g : ScoreProfile) :
    ∀ᶠ i in U.f, s.slot w (f ⊔ g) i = s.slot w f i ⊔ s.slot w g i :=
  (h.active hw).mono fun _ hi => hi.slot_sup f g

namespace Entered

variable (h : s.Entered) (hw : 0 ≤ w)

include h hw

theorem ceiling {ℓ c : ℝ} (hℓ : 0 < ℓ) (hL : ℓ ≤ 0.54) (x : ℝ) (g : (⊥ : GField).G)
    (hc : 0 < c) (hm : c * ℓ < w) :
    let f := Profile.colored x (x + ℓ) {g} c
    (s.rail w).Ceiling U (s.slot w f) (1 * f.moment * (w + c * Price.rate ⊥ ℓ)) := by
  intro f t ht
  filter_upwards [h.active hw] with i hi
  rw [EReal.coe_neg, EReal.neg_le]
  exact (hi.cheap ℓ hℓ hL x c g hc hm).trans (EReal.coe_le_coe ht.le)

variable [∀ i p, ((A i).prime p).canSpec.Good]

theorem cheap :
    Price.Cheap ⊥ (s.final.X w) 1 w (s.final.slot w ⊥) := by
  intro ℓ hℓ hL x c g hc hm f
  have ce := h.ceiling hw hℓ hL x g hc hm
  have hr := h.ready hw
  exact (s.read_send ((s.rack w).visible hr ce)).fee hr ce

theorem visible_box [Subsingleton (⊥ : GField).G] (D : Box 0.54) (hm : D.mass < w) :
    (s.rack w).span.Visible ((s.rack w).dry (s.box w D)) := by
  have ce := h.ceiling hw D.band.len_pos D.band.len_le D.band.lo 1 D.pos hm
  have hv := (s.rack w).visible (h.ready hw) ce
  have e : Profile.colored D.band.lo (D.band.lo + D.band.len) {(1 : (⊥ : GField).G)} D.age =
      D.profile := by
    rw [show ({1} : Set (⊥ : GField).G) = Set.univ from
      Set.eq_univ_of_forall (fun _ => Set.mem_singleton_iff.mpr (Subsingleton.elim ..)),
      FBand.len, add_sub_cancel]
    rfl
  change (s.rack w).span.Visible ((s.rack w).dry (s.slot w D.profile))
  rwa [← e]

end Entered

theorem Entered.strict [∀ i p, ((A i).prime p).canSpec.Good]
    (h : s.Entered) {v a} (g : Hop w v a) {f : ScoreProfile} (hf : f.mass ≤ v)
    (hx : s.Level w (s.slot w f)) (hy : s.Level v (s.slot v f))
    (ex : (s.rack w).Read (s.slot w f) (s.final.slot w ⊥ f))
    (ey : (s.rack v).Read (s.slot v f) (s.final.slot v ⊥ f)) :
    ((s.final.X w).map (s.final.X v) (s.final.rad w v a)).push (s.final.slot w ⊥ f) =
      s.final.slot v ⊥ f := by
  refine Rack.Read.strict (h.admits g) ex ey hx hy
    (Rail.level_bot.congr ?_) (h.spindle.mono fun _ hi => hi.push g rfl f)
  filter_upwards [h.spindle, h.slot_rank g.src f, h.slot_rank g.tgt f] with i hi e1 e2
  let t := ((s.s i).X w).map _ ((s.s i).rad w v a)
  have e : rk (s.slot v f i) + rk (s.slot w f i ⊓ t.ker) = rk (s.slot w f i) := by
    have he : t.push (s.slot w f i) = s.slot v f i := hi.push g rfl f
    rw [← he]
    exact (len (A i).R.G).sb_push_add t _
  rw [e1, e2, min_eq_right hf] at e
  refine eq_of_le_of_rk_ge bot_le ?_
  rw [rk_bot]
  exact nonpos_of_add_le_right (e.le.trans (min_le_right ..))

end Scene

theorem Reel.Good.entered [∀ i, (A i).R.Coherent] [∀ i, (A i).R.Complete]
    {V : ∀ i, View (A i)} {S : Source V} {R : Reel r S} (h : R.Good) :
    R.scene.Entered where
  toPath := h.path
  spindle := h.warp.mono fun _ hi => hi.valid
  box {w} D hD hL := by
    have hw : 0 ≤ w := (D.mass_pos.trans hD).le
    filter_upwards [h.balanced.box D hD hL, h.warp] with i hb hi
    intro j
    change _ ≤ rk ((R.e i).s.box w D ⊓ (R.e i).dry w (S.stair w i j))
    rw [← hi.box hw, ← (hi.dry w).inf, (hi.dry w).rank]
    exact hb j

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
