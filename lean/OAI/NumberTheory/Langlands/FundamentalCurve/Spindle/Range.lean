module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Transceiver.Tone
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormUnit

/-!
# Amplifier forms and reordering
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Var Arith
open scoped Ac

section
variable {R : Arith} {X Y Z W : R.G}

private theorem reassoc (x : Form X) (y : Form Y) (z : Form Z) :
    (x.tensor (y.tensor z)).reframe (tAssoc ..).symm = (x.tensor y).tensor z := by
  rw [← Form.reframe_tAssoc, ← Form.reframe_trans, IsoA.self_trans_symm, Form.reframe_refl]

theorem form_interchange (x : Form X) (y : Form Y) (z : Form Z) (w : Form W) :
    ((x.tensor y).tensor (z.tensor w)).reframe (tInterchange ..) =
      (x.tensor z).tensor (y.tensor w) := by
  simp only [tInterchange, Form.reframe_trans, ← Form.tensor_reframe, Form.reframe_tAssoc,
    reassoc, Form.reframe_tBraid, Form.reframe_refl]
end

variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor] [Serre.Available.{0}]
variable {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}

variable [U.CI] {N : Ac.{0}} [Tensor N]
variable [TopologicalSpace G]
variable {M : ModeAlg} {π : TimeGroup G → M.Mat}
variable {b : Rack N U R} {r : Rig M b} {H : r.stage.Horizons}

namespace Transceiver
variable (t : Transceiver D π H)

abbrev quiet (E : N) := t.hush (b.amp E)

/-- Passive domains combine naturally. -/
theorem quiet_tensor (E F : N) :
    ((t.quiet E).tensor (t.quiet F)).reframe (r.stage.amp.mul E F) = t.quiet (E ⊗ₒ F) := by
  change ((t.hush _).tensor (t.hush _)).reframe
    (((amber U R).mul _ _).trans ((amber U R).iso _)) = _
  rw [← t.hush_tensor]
  erw [amber_mul, IsoA.refl_trans]
  exact t.hush_reframe _

variable {w v : Ctx Noise}
abbrev Base (b : Rack N U R) (w : Ctx Noise) := w.eval b.slot

abbrev beam (a : Port D (Base b w)) := (t.form a).reframe (b.liftIso w)

theorem beam_tensor {a : Port D (Base b w)} {d : Port D (Base b v)}
    (ha : a.Valid) (hd : d.Valid) :
    (t.beam a).tensor (t.beam d) = t.beam (w := w.pair v) (a.tensor d) := by
  unfold beam
  erw [Form.tensor_reframe, ← t.tensor _ _ ha hd]
  rfl

def sound (a : Port D (Base b w)) (E : N) : t.A.Form (b.rawRoom w E) :=
  (t.beam a).tensor (t.quiet E)

variable {a : Port D (Base b w)}

theorem sound_tensor {d : Port D (Base b v)} (ha : a.Valid) (hd : d.Valid) (E F : N) :
    ((t.sound a E).tensor (t.sound d F)).reframe (r.stage.join ..) =
      t.sound (w := w.pair v) (a.tensor d) (E ⊗ₒ F) := by
  unfold sound
  erw [Stage.join, Form.reframe_trans, form_interchange, ← Form.tensor_reframe_right,
    t.beam_tensor ha hd, t.quiet_tensor]
  rfl

def amplify (a : Port D (Base b w)) (E : N) : Port D (b.room w E) :=
  a.tensor (.idle D (b.amp E))

include t in
theorem amplify_valid (ha : a.Valid) (E : N) : (amplify a E).Valid :=
  t.law.tensor ha (t.law.idle _)

theorem sound_eq (ha : a.Valid) (E : N) :
    t.sound a E = (t.form (amplify a E)).reframe (b.roomIso ..) := by
  erw [amplify, t.tensor _ _ ha (t.law.idle _), Rack.roomIso, ← Form.tensor_reframe_left]
  rfl

theorem sound_d (ha : a.Valid) (E : N) (K) :
    (t.sound a E).d ((b.roomIso ..).hom.push K) = (amplify a E).d K := by
  erw [t.sound_eq ha, Form.d_reframe_push]
  exact t.degree _ (t.amplify_valid ha E) _

theorem sound_moved (ha : a.Valid) (E : N) {z r'} (p : Pace U z r') :
    t.sound (a.move z) E = (t.form ((amplify a E).move z)).reframe (b.roomIso ..) := by
  erw [amplify, t.moving_tensor ha (t.law.idle _) p, t.moving_idle _ p, Rack.roomIso,
    ← Form.tensor_reframe_left]
  rfl

omit [U.CI] [TopologicalSpace G] in
theorem amplify_c (a : Port D (Base b w)) (E : N) : (amplify a E).c = a.c :=
  funext fun _ => add_zero _

omit [U.CI] [TopologicalSpace G] in
theorem amplify_reset (a : Port D (Base b w)) (c : I → ℝ) (E : N) :
    amplify (a.reset c) E = (amplify a E).reset c := by
  dsimp [amplify, Port.tensor, Port.reset, Port.idle]
  simp only [add_zero]

theorem sound_reset (ha : a.Valid) (c : I → ℝ) {ρ : ℝ} (p : Filter.Tendsto (c - a.c)
    U.f (nhds ρ)) (E : N) (K) :
    (t.sound (a.reset c) E).d K = (t.sound a E).d K + ↑(ρ * rk K) := by
  have h := (t.dockLaw.reset _ _ ha p).1
  obtain ⟨K,rfl⟩ : ∃ K₀, (b.roomIso ..).hom.push K₀ = K := (b.roomIso ..).sub.surjective _
  have e : rk ((b.roomIso ..).hom.push K) = rk K :=
    (len _).sb_push_monic (b.roomIso ..).hom_monic K
  rw [t.sound_d ha, t.sound_d h, amplify_reset, e]
  exact (t.dockLaw.reset _ _ (t.amplify_valid ha E) (by rw [amplify_c]; exact p)).2 _

end Transceiver

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
