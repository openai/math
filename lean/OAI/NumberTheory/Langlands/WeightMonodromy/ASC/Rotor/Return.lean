module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.FromFactory
public import OAI.NumberTheory.Langlands.StaticReverse
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.MatchOps
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.ForkClear
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.CanopyReverse
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalForm

/-!
Reverse a rotor by reversing each integral structure. Compatibilities
of forms, rather than literal equalities of bundles, suffice.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity

variable {R S : Arith}

namespace Fork

variable {r : Regs finiteKit.groupoid R} {P : Stock} (t : Fork r P) (d : Reversal R S)

@[implicit_reducible] def reverse : Fork (r.reverse d) P :=
  ⟨d.frame t.hot.bundle⟩

private theorem mul (r : Regs finiteKit.groupoid R) (d : Reversal R S)
    {A B : Alphabet} (X : Frame (r.tile A).gen) (Y : Frame (r.tile B).gen)
    (L : Frame (d.g (r.tile A).gen)) (N : Frame (d.g (r.tile B).gen))
    (hl : L.bundle.form = (d.bundle X.bundle).form)
    (hn : N.bundle.form = (d.bundle Y.bundle).form) :
    ((L.bundle.tensor N.bundle).reframe ((r.reverse d).mulIso A B).bdlGen).form =
      (d.bundle ((X.bundle.tensor Y.bundle).reframe (r.mulIso A B).bdlGen)).form := by
  rw (transparency := .instances) [← d.form_form, ← Bundle.reframe_form,
    ← Bundle.reframe_form, d.form_reframe, ← Bundle.tensor_form, ← Bundle.tensor_form,
    d.form_tensor, d.form_form, d.form_form, hl, hn, r.reverse_mulIso, Form.reframe_trans]
  rfl

theorem reverse_core : (t.reverse d).core.form = (d.bundle t.core).form :=
  mul r d t.hot (framed (r.tile P.Rest))
    (d.frame t.hot.bundle) (d.frame (r.tile P.Rest)) rfl rfl

theorem reverse_full : (t.reverse d).full.form = (d.bundle t.full).form :=
  mul r d (A := P.core) (framed t.core) (framed (r.tile P.Fresh))
    (framed (t.reverse d).core) (d.frame (r.tile P.Fresh)) (t.reverse_core d) rfl

theorem reverse_double : (t.reverse d).double.form = (d.bundle t.double).form :=
  mul r d (A := P.core) (B := P.core) (framed t.core) (framed t.core)
    (framed (t.reverse d).core) (framed (t.reverse d).core) (t.reverse_core d) (t.reverse_core d)

end Fork

theorem Runs.reverse [Ambient R] [Ambient S] {d : Reversal R S}
    {T : Static} {M : Mount T R} {G I : Type} {V : Reel R G} {away : Set R.Place}
    {K : Sky} {k : Seat S K} {f : K.G → G} (hm : Matches V away d k f)
    {P : Palette T G I} {t : Fork M.r P.toStock} {C B τ : ℝ}
    (h : Runs V away M P t C B τ) :
    OK k (M.reverse d) (along P f) (t.reverse d) C B τ := by
  have nc := Fork.neutral_core h.neutral
  have clear := clear_reverse d nc (framed (t.reverse d).core) (t.reverse_core d)
  constructor
  · exact d.neutral h.neutral
  · intro p hp
    obtain ⟨v, hv, refl⟩ := hm.places p hp
    have hid (X : R.G) : (d.g.iso (.refl X)).symm = .refl _ :=
      IsoA.ext (d.g.map_aid _)
    have hh := (h.same v hv).reverse refl
    rw [hid] at hh
    exact hh
  · exact fun s => clear _ (h.keep s)
  · exact fun s => clear _ (h.cold s)
  · change (t.reverse d).double.Fits (t.reverse d).double ((M.r.reverse d).iso P.latch).bdlGen
    rw [M.r.reverse_iso, Bundle.fits_iff_form, t.reverse_double]
    exact (d.fits t.double t.double _ h.latch).symm.form_eq
  · exact h.blows.readdress f
      (hm.wind t.core nc (M.r.rank_tile P.core) (framed (t.reverse d).core)
        (t.reverse_core d) M.trait)
      (hm.wind t.full (Fork.neutral_full h.neutral) (M.r.rank_tile P.full)
        (framed (t.reverse d).full) (t.reverse_full d) M.trait)

theorem returnLaw : ReturnLaw := by
  intro R S i j d T M hM
  refine ⟨_, hM.reverse d, ?_⟩
  intro G I V away K k f hm P t C B τ h
  exact ⟨_, h.reverse hm⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
