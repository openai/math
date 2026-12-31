module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Shear
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TuneNear

/-!
# Button: the Teichmüller-polydisk probe

Tuple version. Right-unipotent shear in each before matrix. Closing-frame
moves in the contracted chart. No analyticity assertions outside button.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open ArithmeticGeometry.Langlands
open Shape Profile

lemma Osc.teich_mem_bracket {G} {F : FieldOver G} (Q : Osc F) {s : ℝ} {a : Q.ball} :
    WittVector.teichmuller G.p a ∈ Q.bracket s ↔ ‖a‖ ≤ Real.exp (-s) := by
  rw [bracket, Tags.integralDepth, Witt.teichmuller_mem_bracket]
  rw [Deep, ← pRad_log (p := G.p) (Real.exp_pos (-s)), Real.log_exp,neg_div,neg_neg]

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {C : Scene S F} {Q Q' : Osc F} {d e : S.Depths}

namespace Shape.Depths

def rung (d : S.Depths) (r : S.Rung) : ℝ :=
  let a := rungEquiv.symm r
  d a.1 ((S.profile _).outIdx a.2.1)

lemma rung_toRung (d : S.Depths) (a) :
    d.rung (toRung a) = d a.1 ((S.profile _).outIdx a.2.1) := by
  change d.rung (rungEquiv _) = _
  unfold rung
  rw [Equiv.symm_apply_apply]

section Button
variable {A : Type} [SeminormedAddCommGroup A] {z : S.Rung → A}

def Button (d : S.Depths) (z : S.Rung → A) : Prop :=
  ∀ r, ‖z r‖ ≤ Real.exp (-d.rung r)

lemma Button.zero : Button d (0 : S.Rung → A) := by simp [Button, Real.exp_nonneg]

lemma Button.mono (h : Button d z) (le : e ≤ d) : Button e z :=
  fun r => (h r).trans (Real.exp_le_exp.mpr (neg_le_neg (le _ _)))

end Button

lemma Button.map {z : S.Rung → Q.ball} (h : Button d z) (f : Osc.Hom Q Q') :
    Button d (f.ball ∘ z) :=
  fun r => (f.bound (z r)).trans (h r)

lemma Button.near {z : S.Rung → Q.ball} (h : Button d z) (x : S.Matrices Q.W) :
    Matrices.Near Q d x (x * rise z) := by
  intro i
  rw [rise,mul_shear]
  refine VertexData.box_shift (fun r => Q.teich_mem_bracket.mpr ?_)
  simpa only [rung_toRung] using h (toRung ⟨i,r⟩)

end Shape.Depths

namespace Scene.Tune

def button (x : C.Tune Q) (z : S.Rung → Q.ball) : C.Tune Q :=
  x.move (x.data * rise z)

variable (x : C.Tune Q) {z : S.Rung → Q.ball}

lemma button_data (hd : d.Native) (hz : d.Button z) :
    (x.button z).data = x.data * rise z :=
  (move_spec hd (hz.near _)).2

lemma button_near (hd : d.Native) (hz : d.Button z) :
    Near d x (x.button z) :=
  (move_spec hd (hz.near _)).1

lemma map_button (hd : d.Native) (hz : d.Button z) (f : Osc.Hom Q Q') :
    (x.button z).map f = (x.map f).button (f.ball ∘ z) := by
  rw [button, map_move hd (hz.near _), map_mul, Osc.Hom.w, map_rise]
  rfl

@[simp] lemma button_zero : x.button 0 = x := by
  rw [button,rise_zero,mul_one]
  exact (Near.refl x).move_eq (.const zero_lt_one)

end Scene.Tune
namespace Scene.Framed

def button (x : C.Framed) (z : S.Rung → unitBall F.K) : C.Framed :=
  ((Tune.ofFramed x).button z).toFramed

lemma button_near (x : C.Framed) {z} (hd : d.Native) (hz : d.Button z) :
    C.Near d x.strings (x.button z).strings :=
  ((Tune.ofFramed x).button_near hd hz).strings hd

@[simp] lemma button_zero (x : C.Framed) : x.button 0 = x := Tune.button_zero _

end Scene.Framed

/-- Teich chart is dense in each native box. Also detects box membership
(against its own center, not a pair of points). -/
structure ButtonAPI : Prop where
  dense {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
    {C : Scene S F} {d : S.Depths} (x : C.Framed) {y : C.Strings}
    (hd : d.Native) (hy : C.Near d x.strings y) (t : ℝ) :
    ∃ z, d.Button z ∧ C.Near (.const t) y (x.button z).strings
  recover {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
    {C : Scene S F} {d e : S.Depths} (x : C.Framed) {z}
    (he : e.Native) (hz : e.Button z)
    (hd : d.Native) (h : C.Near d x.strings (x.button z).strings) :
    d.Button z

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
