module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst.Packet
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Alignment

/-!
# Panels and orderings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst

open CategoryTheory Sites LoomBundle

variable {k l : Type} [Field k] [Field l] {D : Display k} {E : Display l}


variable {X Y Z : D.Test} {W V : Pre.{1} D} {I : Type}
  (p : Panel W I X) (q : Panel V I X) (k' : V.Sheafy)

private def Pair (f : Y ⟶ X) (s : W.obj Y) (t : V.obj Y) : Prop :=
  Locally Y (fun _ g => ∃ i, W.res g s = W.res (g ≫ f) (p.lab i) ∧
    V.res g t = V.res (g ≫ f) (q.lab i))

variable {p q}

private theorem Pair.symm {f : Y ⟶ X} {s t} (l : Pair p q f s t) :
    Pair q p f t s := Locally.mono l (by rintro _ _ ⟨i,a,b⟩; exact ⟨i,b,a⟩)

private theorem Pair.res {f : Y ⟶ X} {s t} (l : Pair p q f s t) (g : Z ⟶ Y) :
    Pair p q (g ≫ f) (W.res g s) (V.res g t) :=
  (Locally.pull l g).mono (by rintro _ _ ⟨i,a,b⟩; exact ⟨i,by simpa using a,by simpa using b⟩)

variable (p q)

include k'

private theorem agree (f : Y ⟶ X) {i j}
    (e : W.res f (p.lab i) = W.res f (p.lab j)) :
    V.res f (q.lab i) = V.res f (q.lab j) := by
  rcases isEmpty_or_nonempty Y.base.space with a|⟨⟨x⟩⟩
  · have := PrimeSpectrum.isEmpty_iff_subsingleton.mp a
    exact k'.ext Locally.of_empty
  rw [p.apart f e x]

private theorem pair (f : Y ⟶ X) s : ∃! t, Pair p q f s t := by
  let a : V.Patch Y := {
    at_ g t := ∃ i, W.res g s = W.res (g ≫ f) (p.lab i) ∧
      t = V.res (g ≫ f) (q.lab i)
    stable := by
      rintro _ _ _ _ ⟨i,h,rfl⟩ _
      exact ⟨i, by rw [W.res_comp,h,← W.res_comp,Category.assoc], by simp⟩
    unique := by
      rintro _ _ _ _ ⟨i,h,rfl⟩ ⟨j,r,rfl⟩
      exact agree p q k' _ (h.symm.trans r)
    covers := (p.hit f s).mono (by rintro _ _ ⟨i,e⟩; exact ⟨_,i,e,rfl⟩)
  }
  obtain ⟨t,r,-⟩ := k'.patch a
  exact ⟨t,a.covers.mono (by rintro _ g ⟨u,d⟩; rw [r g u d]; exact d),
    fun u hu => k'.ext (Locally.mono hu (fun _ g d => (r g _ d).symm))⟩

omit k'

private def iso (h : W.Sheafy) (k' : V.Sheafy) : W.IsoUnder V X where
  run f := {
    toFun s := (pair p q k' f s).exists.choose
    invFun t := (pair q p h f t).exists.choose
    left_inv _ := (pair q p h ..).unique
      (pair q p h ..).exists.choose_spec (pair p q k' ..).exists.choose_spec.symm
    right_inv _ := (pair p q k' ..).unique
      (pair p q k' ..).exists.choose_spec (pair q p h ..).exists.choose_spec.symm
  }
  natural _ _ _ := (pair p q k' ..).unique
      ((pair p q k' ..).exists.choose_spec.res _) (pair p q k' ..).exists.choose_spec

variable [IsPrest D] [TopologicalSpace I] [DiscreteTopology I]

private def samples (X) : Panel (bare D I).up I X where
  lab i := ⟨ContinuousMap.const _ i⟩
  apart _ _ _ e x := DFunLike.congr_fun (congrArg (fun t => (t.down : C(_,I))) e) x
  hit _ s := by
    let c : C(_,I) := s.down
    exact (locally_const (locallyDiscrete c.continuous)).mono fun _ _ ⟨i,h⟩ =>
      ⟨i,ULift.ext _ _ (ContinuousMap.ext h)⟩

private def fromPanel (h : W.Sheafy) : Ordering.Here I W X :=
  let a := iso (samples X) p ((Pre.up_sheafy _).mpr bare_sheafy) h
  ⟨fun f => Equiv.ulift.symm.trans (a.run f), fun g f s => a.natural g f (ULift.up s)⟩

/-- Local panels give local orderings. -/
theorem Splits.splitBy (s : Splits W I) (h : W.Sheafy) : SplitBy I W :=
  ⟨h,fun X => (s X).mono fun _ _ hp => ⟨fromPanel hp.some h⟩⟩

/-- Test admits frames for ordering torsors. -/
def Bright (X : D.Test) : Prop :=
  ∀ (S : Type) [Finite S] (T : Torsor D (Shuffle S)), Nonempty (T.obj X)

omit [IsPrest D] in
theorem bright_universal {G : Type} [Group G] [TopologicalSpace G]
    {V : TransLaw D G} (u : Universal V) (X : D.Test) : Bright X := by
  intro _ _ T
  obtain ⟨_,⟨p⟩⟩ := u.versal T
  exact ⟨p.val X⟩

theorem Bright.order (b : Bright X) (pkt : Packet W) :
    ∃ (I : Type) (_ : TopologicalSpace I), DiscreteTopology I ∧
      Nonempty (Ordering.Here I W X) := by
  obtain ⟨w,I,hI,k⟩ := pkt
  let : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  exact ⟨I,_,this,b I (orderingTorsor (k.splitBy w))⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst
