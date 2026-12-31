module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Audio

/-!
# Coupon invariance on recentering
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

structure Retune {v : Venue l y} (A : Badges) (x y : v.Pose A.slots) : Prop where
  string (k) : (x.pair k).string = (y.pair k).string
  label (a) (ha : a ∈ A) (hk : a.slot ∈ A.slots) :
    (Offset.adel (x.offset a))⁻¹ • x.label ⟨_,hk⟩ =
      (Offset.adel (y.offset a))⁻¹ • y.label ⟨_,hk⟩

namespace Retune

open CategoryTheory.Langlands

variable {A : Badges}

lemma site {v : Venue l y} {x y : v.Pose A.slots}
    (h : Retune A x y) (s) (a) (ha : a ∈ A) (hk) :
    x.site s a hk = y.site s a hk :=
  congrArg₂ Scope.Quake.Site.mk
    (congrFun (h.string _) _) (h.label a ha hk)

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {P : Reserve} {i : I}

section
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {x y' : r.poses A i} (h : Retune A x y') (D : Vox R p C)

include h

lemma cut : r.cut D P A i x = r.cut D P A i y' := by
  refine D.weave.tuck_congr _ _ _ (fun z hz => ?_)
  have ha := (Badges.mem_withZoom.mp hz).1
  have hk : z.1.slot ∈ A.slots := Finset.mem_image_of_mem Badge.slot ha
  rw [D.signalCut_eq _ _ _ _ _ _ hk, D.signalCut_eq _ _ _ _ _ _ hk]
  have e : ∀ m, x.songs (r.s i) z.1 hk m = y'.songs (r.s i) z.1 hk m := by
    intro m; funext j
    simp only [Venue.Pose.songs, h.site _ _ ha]
  rw [e]

lemma drum (d : Drum S I) (t : d.Tape A) :
    d.cut r D P A t i x = d.cut r D P A t i y' := by
  unfold Drum.cut
  rw [h.cut]
  have pins : (fun n : d.Note A => d.pin r D i (x.pair ⟨_,n.2⟩) n) =
      fun n : d.Note A => d.pin r D i (y'.pair ⟨_,n.2⟩) n := by
    funext n
    simp only [Drum.pin, Drum.song, Drum.site, h.string]
  rw [pins]

end

variable [VelocityKit.{0}] {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {v : Viewport U}

lemma ring {X : Role U r} {x y : X.sites i}
    (h : Retune X.A x y) (b : Audio f C P v) (s h') :
    (X.play b s).item v i x h' = (X.play b s).item v i y h' :=
  congrArg (genTail _ _) (drum (r := r.tip (-s)) h (b.vox i) X.d X.t)

end Retune

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
