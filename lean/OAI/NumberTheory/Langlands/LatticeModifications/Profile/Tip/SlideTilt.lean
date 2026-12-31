module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip.Slide
public import OAI.NumberTheory.Langlands.TiltOfCp
public import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip.Slidable.SlideProof

/-! Applicability check at the tilt of Cp. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip

variable {p : ℕ} [Fact p.Prime]
  {n : ℕ} {E : Type} {P : Profile n E} (π : Equiv.Perm E) (t : P.Tip)

local notation "K" => Tilt p (Cp p)

public lemma slide_tilt_cp
    (c : P.Panel → Tag p K) (d : t.dst.Panel → Tag p K)
    (a) (h : t.info = some a)
    (tag : ∀ j, c j = d (t.panel j))
    (x y : unitBall K) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (n : ‖x‖ ≠ ‖y‖)
    (fst : c (.inl (t.fst h)) = Tag.standard p x hx)
    (snd : c (.inl (t.snd h)) = Tag.standard p y hy) :
    t.Correspond π c d (-Real.log (max ‖x‖ ‖y‖)) :=
  (Slidable.standard h tag x y hx hy n fst snd).correspond π

end OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip
