module

public import OAI.NumberTheory.Langlands.RankHomGrid
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Mount
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Flag
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Feed

/-! Sending marker flags into the arithmetic. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
variable {R : Arith} [R.Coherent] {S : Static} {M : Mount S R}
  (h : M.Valid) {A : Alphabet}

def send (x : S.Flag A) : Score2 (M.r.tile A).Cut :=
  (h.hom A).mapScore2 x

theorem ge_send (x : S.Flag A) (t : ℝ) :
    (send h x).ge t = M.trait (x.ge t) := rfl

theorem send_age {a : ℝ} {x : S.Flag A} (hx : x ∈ Ages (S.Cut A) a) :
    send h x ∈ Ages (M.r.tile A).Cut a :=
  Score.InRange.mapScore (h.hom A) hx

theorem send_const (t : ℝ) :
    send h (A := A) (.constant t) = .constant t :=
  Score2.ext <| congrArg Score.ge ((h.hom A).mapScore_constant t)

theorem send_zero : send h (A := A) 0 = 0 := send_const h _

theorem send_sup (x y : S.Flag A) :
    send h (x ⊔ y) = send h x ⊔ send h y :=
  Score2.ext <| congrArg Score.ge ((h.hom A).mapScore_sup x.toScore y.toScore)

theorem send_inf (x y : S.Flag A) :
    send h (x ⊓ y) = send h x ⊓ send h y :=
  Score2.ext <| congrArg Score.ge ((h.hom A).mapScore_inf x.toScore y.toScore)

theorem send_scale (x : S.Flag A) (t : ℝ) :
    send h (x.scale t) = (send h x).scale t :=
  Score2.ext <| congrArg Score.ge ((h.hom A).mapScore_scale x.toScore t)

theorem send_run {a : ℝ} (m : Motion a) (x : S.Flag A) :
    send h (m.run x) = m.run (send h x) :=
  Score2.ext <| congrArg Score.ge ((h.hom A).mapScore_map x.toScore _ m.mono)

theorem mean_send (x : S.Flag A) : (send h x).mean = x.mean := by
  simp [send]

theorem pair_send (x y : S.Flag A) : (send h x).pair (send h y) = x.pair y := by
  simp [send]

theorem law_send (x : S.Flag A) : (send h x).law = x.law := by
  simp [send]

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
