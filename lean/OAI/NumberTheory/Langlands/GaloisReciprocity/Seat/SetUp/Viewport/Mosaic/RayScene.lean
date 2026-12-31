module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.SetUp.Viewport.Mosaic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Switch
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Showing

/-!
# A scene on true rays

Mosaic for ray shutters. If the visor also sees a slot at some particular
pitch, we get a local beam from that slot into the mosaic.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.SetUp.Viewport.Mosaic

open ArithmeticIntersections Arith Pitch

variable {R : Arith} [SpCylAPI]

section
variable {K : Sky} {S : Static} {k : Seat R K} {M : MountOp S R}
variable {p : Nat.Primes} {w a b : ℝ} {T : k.SetUp M w p a b}
variable {F : Profile K.G} {V : Visor T.win} {ι : Type} [Fintype ι] {L : ι → k.Mask p}
variable {P : T.Viewport F V} {σ : k.Shutters p F L}
variable (m : P.Mosaic σ)

abbrev scene : Scene S ι where
  toScreen := m.screen
  pane := P.panel σ
  res := m.atPanel
  wt := P.wt σ

theorem sound : m.scene.Sound := m.split

end

variable {g : Geo} {k : Seat R g.K} {M : MountOp g.S R} {D : LowDeck k M g.F}
variable {p : Nat.Primes} {w a b : ℝ} {T : k.SetUp M w p a b}
variable {d : Pitch.Arc} [Fintype (Rays g p d)]
variable {F : Profile g.K.G} {V : Visor T.win} {P : T.Viewport F V}
variable {σ : k.Shutters p F (fun τ : Rays g p d => curtain g k p d τ)}
variable (m : P.Mosaic σ)
variable (hs : g.F.SlotLaw) (hd : D.Good)

/-- Feed any visible slot into mosaic. -/
def view (X : Shape g.K) (hw : X.thick.mass < w) (hv : V ≤ T.aperVisor X.thick) :
    Beam (g.F.slot X) m.screen :=
  m.splice.comp (T.input hs hd (X := X) (V := V) hw hv)

set_option backward.isDefEq.respectTransparency.types false in
theorem panel_view (X : Shape g.K) (hw : X.thick.mass < w) (hv : V ≤ T.aperVisor X.thick)
    (τ : Rays g p d) {A} (x : (g.F.slot X).Cut A) :
    (m.atPanel τ).cut ((m.view hs hd X hw hv).cut x) =
      (T.input hs hd (X := X) hw ((P.shard_le (σ.orbital τ)).trans hv)).cut x := by
  rw [view, Beam.cut_comp, m.project_splice, res_input]

theorem local_view [EvalRank] (X : Shape g.K)
    (hw : X.thick.mass < w) (hv : V ≤ T.aperVisor X.thick)
    (hb : (F ⊔ X.thick).mass ≤ w)
    (i : ℤ) (h : ∀ z, X.thick z ≠ 0 → z.1.toAdd ∈ (pitched p d i).region) :
    (g.scene X).Local m.scene (fun τ => τ.val i) (m.view hs hd X hw hv) := by
  intro A τ x y hxy
  change (m.atPanel τ).cut ((m.view hs hd X hw hv).cut x) =
    (m.atPanel τ).cut ((m.view hs hd X hw hv).cut y)
  rw [m.panel_view, m.panel_view]
  refine T.input_local hs hd (X := X) (P.openAt hw.le) hw (σ.orbital τ) ?_ _ ?_
    ((g.C.partition X).mask (τ.val i)).starts hxy
  · intro e
    refine .of_forall fun z hz => ?_
    rw [Side.form_low, Side.form_low]
    by_cases n : X.thick z = 0
    · rw [n]; exact Profile.nonneg ..
    · have tag := curtain_pitch_tag g k p i τ e z hz (h z n)
      simp [Pixel.cell, tag]
  · rw [Side.form_low, P.frame_shard]
    have hp := T.frame_mono hv A
    rw [T.frame_aper] at hp
    rw [P.switch hb (σ.orbital τ) (P.frame A).1 hp]
    exact inf_le_right

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.SetUp.Viewport.Mosaic
