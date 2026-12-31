module
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Kitchen

import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Sidecar
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Film
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Filming aperture losses

Weather forecast comparisons using the low deck's arithmetic print at
sufficiently broad widths. Mixed peeling is needed only here. Slot costs
already paid for on the board bound the error due to nonsplitting.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections
open Filter Arith

variable {K : Sky} {w : Window} {a : Arc} {F : Profile K.G}

theorem Bandwise.pos (h : Bandwise K w a F) : 0 < F.mass := by
  induction h with
  | base ha hx => rw [layer_mass hx]; exact mul_pos hx (FBand.len_pos _)
  | add _ _ f g => rw [Profile.mass_add]; exact add_pos f g

theorem Bandwise.tracks (h : Bandwise K w a F) : Tracks K w.p a F := by
  induction h with
  | @base b i x ha hx =>
    intro z nz
    have := (lt_of_le_of_ne (Profile.nonneg _ z) (Ne.symm nz)).trans_le
      (layer_le hx ha z)
    exact ⟨i,layer_region this.ne'⟩
  | add _ _ f g => exact f.add g

theorem Bandwise.watch (h : Bandwise K w a F) : Watches K w.p a F :=
  .of_forall h.tracks

namespace Kitchen

variable {B E : Base} {g : Geo} (r : Kitchen B E g) {A : Alphabet}

def film (w : Window) (Y : g.F.board.Cut A) (p : Paint g A) : Film r.k (r.M.r.tile A) w where
  factor := w.len
  shade := w.len * rk Y
  y F v := wet g r.D v w F Y
  tag a F v t := title g r.k r.M v w.p (-w.b) (-w.a) a F (p.tag t)

namespace Valid
variable [Ambient B.R] {r} {C : ℝ} (h : r.Valid C) (hw : g.K.good w.p)
    (Y : g.F.board.Cut A) (p : Paint g A)
    {F G : Profile g.K.G} {v e : ℝ}

include h hw

theorem station : r.k.Station w.p := h.seat.station (h.seat.retained hw)

theorem quality (hf : Bandwise g.K w a F) (vf : F.mass < v) :
    (r.film w Y p).Quality a F v := by
  have t := h.titles hw hf.watch vf
  refine ⟨⟨wet_le h.deck (h.station hw) vf Y, ?_, ?_⟩,
    aper_rank h.deck h.sound.toSlotLaw (h.station hw) A vf, ?_⟩ <;>
    simp only [Film.shot, film]
  · rw [← t.inf, show p.tag false ⊓ p.tag true = ⊥ from funext p.bot,t.bot]
  · rw [← t.sup, show p.tag false ⊔ p.tag true = ⊤ from funext p.top,t.top]
  · rw [wet_rank h.deck h.sound.toSlotLaw (h.station hw) vf]; ring

theorem crop (he : (g.F.cost .low).bill Y ≤ e)
    (hf : Bandwise g.K w a F) (hg : Bandwise g.K w a G)
    (vf : F.mass < v) (vg : G.mass < v)
    (hn : r.k.Nests (r.M.r.tile A) w.p (-w.b) (-w.a) F G) :
    Snap.Crop (w.len*(2*e)) ((r.film w Y p).shot a F v) ((r.film w Y p).shot a G v) := by
  have hp := h.seat.retained hw
  have sub := h.seat.of_nests hp hn vf.le vg.le
  refine ⟨(h.quality hw Y p hf vf).good,(h.quality hw Y p hg vg).good,sub,?_,?_⟩
  · intro t
    exact (h.titles hw hg.watch vg |>.nest hf.watch vf hn (p.tag t)).ge.trans inf_le_left
  · obtain ⟨V,hV,fee⟩ := h.mantle.cover Y he (hf.pos.trans vf)
    have shade : Awning g r.D Y V := fun F vf => hV _ vf
    exact shade.miss h.seat h.deck h.sound.toSlotLaw hp hf.tracks hf.pos vf
      hg.tracks hg.pos vg sub fee

theorem shear (he : (g.F.cost .low).bill Y ≤ e)
    (hf : Bandwise g.K w a F) (hg : Bandwise g.K w a G)
    (vf : F.mass < v) (vg : G.mass < v) (vp : (F+G).mass < v) :
    let t := (r.film w Y p).shot a
    Snap.Peel (w.len*(2*e)) (t F v) (t G v) (t (F+G) v) := by
  have q := h.quality hw Y p hf vf
  have k := h.quality hw Y p hg vg
  have b := h.quality hw Y p (hf.add hg) vp

  refine ⟨h.crop hw Y p he hf (hf.add hg) vf vp ?_,k.good,?_,?_,?_,?_⟩
  · apply h.seat.nests_mono _ (h.seat.retained hw)
    exact Eventually.of_forall fun z => le_add_of_nonneg_right (G.nonneg z)
  · rw [q.rank,k.rank,b.rank,Profile.mass_add,mul_add]
  · rw [q.amount,k.amount,b.amount,Profile.mass_add,mul_add]
  · exact fun t => (h.peel hw hf.watch hg.watch vp _ _ Y (p.tag t)).1
  · exact fun t => (h.peel hw hf.watch hg.watch vp _ _ Y (p.tag t)).2

theorem loss {b : Arc} (ha : b ≤ a) (i : ℤ) {x : ℝ} (hx : 0 < x)
    (vf : (layer g.K w b i x).mass < v) :
    ((r.film w Y p).shot a (layer g.K w b i x) v).loss =
      w.len * lossTable r.κ w Y p b i x := by
  let F := layer g.K w b i x
  let B := pitchedBox w.p b i x
  let X := r.κ w B
  let S := p.snap X i Y
  let T := (r.film w Y p).shot a F v
  obtain ⟨m⟩ := h.views w hw B vf
  have t := h.titles hw (Bandwise.watch (Bandwise.base (le_refl b) hx)) vf
  have y : T.y = m.send S.y := (m.send_beam ((g.F.reduce (cell g.K F)).cut Y)).symm
  have tag (c) : T.tag c = m.send (S.tag c) :=
    (t.up ha _ _ _).symm.trans <| (t.pitch i _ _ _).symm.trans <|
      (m.send_paint (p.tag c ∘ rebase i)).symm
  change T.loss = w.len * ((x*b.len) * S.loss)
  unfold Snap.loss Snap.meet
  rw [y, tag, tag, ← m.send_inf, ← m.send_inf, m.rk_send, m.rk_send, m.rk_send]
  have : (g.box .low B).thick.mass = x*b.len := layer_mass hx
  rw [this]
  ring

theorem runs (he : (g.F.cost .low).bill Y ≤ e) :
    (r.film w Y p).Runs (lossTable r.κ w Y p) e where
  light := w.pos
  quality hf := (eventually_gt_atTop _).mono fun _ => h.quality hw Y p hf
  loss ha i _ hx := (eventually_gt_atTop _).mono fun _ => h.loss hw Y p ha i hx
  crop hf hg hn := ((eventually_gt_atTop _).and (eventually_gt_atTop _)).mono fun _ v =>
    h.crop hw Y p he hf hg v.1 v.2 hn
  peel hf hg := ((eventually_gt_atTop _).and
    ((eventually_gt_atTop _).and (eventually_gt_atTop _))).mono fun _ v =>
      h.shear hw Y p he hf hg v.1 v.2.1 v.2.2
  mono fg := (eventually_gt_atTop _).mono fun _ v =>
    wet_mono h.deck h.sound.toSlotLaw (h.station hw) fg v Y

omit hw in
public theorem forecasts : r.κ.Forecasts := by
  intro w hw A Y p e he
  exact (h.runs hw Y p he).forecast h.seat (h.seat.retained hw) h.cancel
    (EReal.coe_nonneg.mp ((Fee.bill_nonneg ..).trans he))

end Valid
end Kitchen

/-- Given common arithmetic bases, the class of geometries with valid
kitchen presentation is magmatic. -/
public theorem Oven.magma [WeatherProof] {P : Payload} (h : Oven P) (B E : Base)
    [Ambient B.R] [Full B.R] [Trimmed B.R] [B.Valid] [E.Valid] {C : ℝ} (hc : 0 < C) :
    Magma (fun g => ∃ r : Kitchen B E g, r.Valid C) P where
  nest hg := hg.choose_spec.nest
  sound hg := hg.choose_spec.sound
  format := ⟨C, hc, fun _ hg => hg.choose_spec.format⟩
  plate s g strong hg budget := by
    choose r hr using hg
    exact ⟨_, fun i => (hr i).sky, h s g r C strong budget hc hr, fun y hy =>
      WeatherProof.clear s y _ (.of_forall fun i => (hr i).sound)
        (.of_forall fun i => (hr i).sky) (.of_forall fun i => (hr i).forecasts) hy⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
