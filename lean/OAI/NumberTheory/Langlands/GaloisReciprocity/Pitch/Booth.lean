module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.SetUp.Viewport.Mosaic.RayScene
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.CinemaAPI

/-!
# Aperture print, one width

Use ray mosaic on the full aperture visor. This builds an aperture
with a print at that width, from which prints can be transported to
other widths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections Arith Seat OrderDual
open scoped Ac

theorem Window.width (q : Window) : Arith.width (-q.b) (-q.a) = q.len := by
  rw [Arith.width, neg_sub_neg]
  exact max_eq_left q.pos.le

variable {R : Arith} {g : Geo} {k : Seat R g.K} {M : MountOp g.S R} {D : LowDeck k M g.F}
variable [SpCylAPI] (hs : g.F.SlotLaw) (hd : D.Good)
variable (q : Window) (c : Box) {w : ℝ} (T : k.SetUp M w q.p (-q.b) (-q.a))

local notation "X" => g.box Side.low c

variable (H : Showing g k M q.p w c.band (g.box .low c).thick)

namespace Booth

local notation "V" => T.aperVisor (Shape.thick X)

omit [SpCylAPI] in
include H in
theorem size : T.size V = q.len * (X).thick.mass := by
  rw [T.size_aper H.toGeneric H.stop H.broad, q.width]

omit [SpCylAPI] in
include H in
theorem size_pos : 0 < T.size V := by
  rw [size q c T H]
  exact mul_pos q.pos (c.mass_pos.trans_eq (c.mass_profile (G := g.K.G)).symm)

variable [Fintype (Rays g q.p c.band)]
variable (m : (T.viewport_aper H.toHall).Mosaic H.shutters)

variable {q c T} {A : Alphabet}

abbrev room : Aperture g c where
  Pane := Rays g q.p c.band
  ray := Subtype.val
  scene := m.scene
  beam := m.view hs hd X H.wide le_rfl

omit [SpCylAPI] [Fintype (Rays g q.p c.band)] in
theorem full (x : (g.F.slot X).Cut A) :
    T.glass V ((T.input hs hd («X» := X) («V» := V) H.wide le_rfl).cut x) =
      k.sp (M.r.tile A) w q.p (-q.b) (-q.a) (D.read x w) :=
  T.glass_input_full hs hd H.wide x

theorem play (x : (g.F.slot X).Cut A) :
    m.send ((room hs hd H m).beam.cut x) =
      k.sp (M.r.tile A) w q.p (-q.b) (-q.a) (D.read x w) := by
  rw [← full hs hd (T := T) H x]
  refine m.send_splice ?_
  rw [full hs hd (T := T) H]
  exact SetUp.zoned_sp_read hd H.toHall H.wide x


theorem sound [EvalRank] : (room hs hd H m).Sound q.p where
  sound := m.sound
  rank := m.rank
  populated := rays_nonempty ..
  attested u := u.2
  loc := m.local_view hs hd X H.wide le_rfl (by rw [sup_idem]; exact H.broad)
    0 (fun z n => by rw [pitch_zero]; exact Watches.box_support c n)
  rk_beam x := by
    apply mul_left_cancel₀ m.size.ne'
    rw [← m.rk_send, play hs hd H m x, H.stop.rk_sp, size q c T H, q.width, mul_assoc]
    congr 1
    exact (hd.rk_read («X» := X) H.wide x).trans (hs.len_eq x).symm

theorem send_paint (x : Ray g → g.S.Cut A) :
    m.send (m.scene.paint (x ∘ Subtype.val)) =
      title g k M w q.p (-q.b) (-q.a) c.band (X).thick x := by
  rw [SetUp.Viewport.Mosaic.send, H.title_sup]
  refine Finset.sup_congr rfl fun τ _ => ?_
  have eq : (m.atPanel τ).cut (m.scene.paint (x ∘ Subtype.val)) =
      (m.atPanel τ).cut (m.splice.cut ((V).screen.st (x τ))) := by
    rw [m.splice.cut_st, Beam.cut_st]
    exact Scene.Sound.res_paint m.sound _ _
  trans m.piece τ (m.splice.cut ((V).screen.st (x τ)))
  · rw [SetUp.Viewport.Mosaic.piece, eq]
    rfl
  · rw [m.piece_splice, SetUp.glass, Visor.raw_st, T.show_plate]

def reel : (room hs hd H m).Print D q w where
  send := m.send
  send_bot := m.send_bot
  send_top := m.send_top.trans (T.frame_aper ..)
  send_inf := m.send_inf
  send_sup := m.send_sup
  rk_send x := by rw [← size q c T H]; exact m.rk_send x
  send_beam := play hs hd H m
  send_paint := send_paint H m
  send_gate f x := (m.send_push _ _).trans (congrArg toDual (M.r.weaveWin_gate ..))

end Booth

include H T hs hd in
theorem booth [EvalRank] :
    ∃ v : Aperture g c, v.Sound q.p ∧ Nonempty (v.Print D q w) := by
  let := H.rays
  obtain ⟨m⟩ := (T.viewport_aper H.toHall).mosaic H.shutters (Booth.size_pos q c T H)
  exact ⟨_, Booth.sound hs hd H m, ⟨Booth.reel hs hd H m⟩⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
