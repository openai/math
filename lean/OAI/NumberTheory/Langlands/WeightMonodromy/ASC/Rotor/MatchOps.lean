module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Matches.Match
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree

/-! Rate transport at chosen frames. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity

variable {R Q : Arith} {G : Type} {K : Sky} {S : Static}

@[implicit_reducible] def framed (X : R.Bundle) : Frame X.gen :=
  ⟨X.obj, X.iso, inferInstance⟩

theorem clear_reverse (r : Reversal R Q) {X : R.Bundle} (h : X.Neutral)
    (L : Frame (r.g X.gen)) (hL : L.bundle.form = (r.bundle X).form)
    (u : X.Cut) (hu : X.Clear u) :
    L.bundle.Clear (r.cut u) := by
  unfold Bundle.Clear at *
  rw [← Bundle.d_form, hL, Bundle.d_form, r.d_cut, hu, h.deg]
  simp

variable [Ambient R] [Ambient Q] {V : Reel R G} {away : Set (Place R)} {r : Reversal R Q}
    {k : Seat Q K} {f : K.G → G}

omit [Ambient Q] in
private theorem ht_frame {P : Q.G} {X Y : Frame P} (h : X.bundle.form = Y.bundle.form)
    (w : ℝ) (u : k.Ecut X.bundle w) : k.ht X.bundle w u = k.ht Y.bundle w u := by
  unfold Seat.ht Seat.ET
  rw [← Bundle.d_form, ← Bundle.tensor_form, h, Bundle.tensor_form, Bundle.d_form]

theorem Matches.wind (h : Matches V away r k f) (X : R.Bundle)
    (neutral : X.Neutral) (one : X.rank = 1)
    (L : Frame (r.g X.gen)) (hL : L.bundle.form = (r.bundle X).form)
    {A : Alphabet} (φ : S.Cut A → X.Cut) (b : Plate) (ok : b.OK)
    (D : G → S.Flag A) (d : ℝ → ℝ) :
    rate k L.bundle (fun x => r.cut (φ x)) b (D ∘ f) d =
      V.rate X φ b D d := by
  unfold rate
  rw [ht_frame (Y := r.frame X) hL]
  exact h.price X neutral one b ok (fun g t => φ ((D g).ge t)) d

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
