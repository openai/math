module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Epochs

An epoch of an ultrafilter is a cut exhibiting it as composite:
sample inner ultrafilter first in the exterior ultrafilter, then sample
at that inner ultrafilter. Inner fibers can use the very same index
space. This is useful to express several timing requirements on
sequences, without presenting the ultrafilter as an iterated limit
in a particular syntax. The preorder orders epochs from earlier
(coarse) to later (finer).

`E.Frozen f` if `f` is essentially fixed by epoch E (depends only on
exterior choice; equivalently, constant along fibers).
-/

@[expose] public section

open Filter

namespace OAI.NumberTheory.Langlands.UFrame

variable {I : Type*} {U : UFrame I}

structure Epoch (U : UFrame I) where
  inn : I → UFrame I
  eventually_iff {P : I → Prop} :
    (∀ᶠ i in U.f, P i) ↔ ∀ᶠ i in U.f, ∀ᶠ j in (inn i).f, P j
  fixed : ∀ᶠ i in U.f, ∀ᶠ j in (inn i).f, inn j = inn i

namespace Epoch

variable {E E' : U.Epoch} {X : Type*}

def Frozen (E : U.Epoch) (x : I → X) : Prop :=
  ∀ᶠ i in U.f, ∀ᶠ j in (E.inn i).f, x j = x i

lemma Frozen.comp {Y : Type*} {x : I → X} (h : E.Frozen x) (f : X → Y) :
    E.Frozen (fun i => f (x i)) :=
  h.mono fun _ h => h.mono fun _ => congrArg f

lemma Frozen.congr {x y : I → X} (h : E.Frozen x) (h' : x =ᶠ[U.f] y) :
    E.Frozen y := by
  filter_upwards [h, h', E.eventually_iff.mp h'] with i hx hi hh
  filter_upwards [hx, hh] with j hj hj'
  rw [← hj', hj, hi]

lemma Frozen.factor {x : I → X} (h : E.Frozen x) :
    ∃ f : UFrame I → X, x =ᶠ[U.f] (fun i => f (E.inn i)) := by
  have : Nonempty X := U.nonempty.map x
  let P (V : UFrame I) (a : X) : Prop := ∀ᶠ j in V.f, x j = a
  refine ⟨fun V => Classical.epsilon (P V), ?_⟩
  filter_upwards [h] with i hi
  obtain ⟨_, e, e'⟩ := (hi.and (Classical.epsilon_spec (p := P (E.inn i)) ⟨_,hi⟩)).exists
  exact e.symm.trans e'

instance : LE U.Epoch where
  le E E' := E'.Frozen E.inn

lemma Frozen.mono {x : I → X} (h : E.Frozen x) (h' : E ≤ E') : E'.Frozen x := by
  obtain ⟨f, hf⟩ := h.factor
  exact ((show E'.Frozen E.inn from h').comp f).congr hf.symm

instance : Preorder U.Epoch where
  le_refl E := E.fixed
  le_trans _ _ _ := Frozen.mono

instance : OrderBot U.Epoch where
  bot := ⟨fun _ => U, eventually_const.symm, Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => rfl⟩
  bot_le _ := Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl

instance : OrderTop U.Epoch where
  top := ⟨fun i => ⟨pure i⟩, .rfl, Eventually.of_forall fun _ =>
    by exact show _ = _ from rfl⟩
  le_top _ := Eventually.of_forall fun _ => by exact show _ = _ from rfl

end Epoch
end OAI.NumberTheory.Langlands.UFrame
