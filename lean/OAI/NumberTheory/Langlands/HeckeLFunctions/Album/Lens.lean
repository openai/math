module

public import OAI.NumberTheory.Langlands.CohomPrism
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Quiet
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Theme

/-!
# Comparison through grade two
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album

open LinearAlgebra.Langlands

open Harmonic CategoryTheory FundamentalCurve Sites Forms Lift Hyper

variable {k : Type} [Field k] [Points k]
variable {G : Ground} {H : Harmonic G.K} {A : Album k G H}
  {P Q R : Permission G.Z}
  {X : (A.D P).Test} {Y : (A.D Q).Test} {Z : (A.D R).Test}

variable [G.DivPull] [HaveOmega k]

/-- Local family, rays, and entry into the degree-two part. -/
structure Lens (A : Album k G H) where
  lamp : A.Lamp ℂ
  slot (P : _) : (lamp.b P).Entry (A.raw P).complex.A
  ray (N) {P : _} (X : (A.D P).Test) :
    (H.palette G.Pt P N).Ray (A.trial P).complex X ((lamp.b P).fiber X)
  natural {P Q : _} {X : (A.D P).Test} {Y : (A.D Q).Test} {M N} (h : M ≤ N)
      (i : A.Hop X Y) {g}
      (b : (H.palette G.Pt Q N).Bridge (A.trial Q).complex
        (H.palette G.Pt P M) (A.trial P).complex (H.pullB h i.f.sub) g)
      (hg : ∀ x, g x = A.midC.map i x) (x) :
    (lamp.pull i).map ((ray N Y).map x) = (ray M X).map (b.map x)
  move {P Q : _} {X : (A.D P).Test} {Y : (A.D Q).Test} (i : A.Hop X Y) (x) :
    (lamp.pull i).m ((slot Q).m Y x) = (slot P).m X (A.kerC.map i x)
  sign (N) {P : _} (X : (A.D P).Test) (z) (x) :
    z.val.1 = 0 → z.val.2 = (A.trial P).complex.i.app X x →
    (ray N X).m z = (slot P).m X ((A.bareC P).kern.app X x)
  see (N) {P : _} (X : (A.D P).Test) (x) :
    (ray N X).v x = 0 → (A.leaf P).formsAt X (H.legB N P.n x.val) = 0

section

omit [G.DivPull] in
lemma spoke_move (i : A.Hop X Y) (x) :
    i.beam.complex.m ((A.U Q).spoke.complex.m Y x) =
      (A.U P).spoke.complex.m X (A.kerC.map i x) :=
  Complexif.ext (beam_spoke i _) (beam_spoke i _)

omit [G.DivPull] [HaveOmega k] in
lemma seed_entryR (x) :
    A.seed X ((A.trial P).i.app X x) =
      A.smoke X ((A.U P).spoke.m X ((A.bare P).kern.app X x)) := by
  have h (z) : A.smoke X ((A.U P).spoke.m X z) = z.val := rfl
  erw [h]
  exact Eq.trans (b := x.val) rfl
    (((A.U P).ext.reduceIncl (A.U P).star).onA_val X x).symm

omit [G.DivPull] [HaveOmega k] in
lemma seed_entry (x) :
    A.seedC X ((A.trial P).complex.i.app X x) =
      A.smokeC X ((A.U P).spoke.complex.m X ((A.bareC P).kern.app X x)) :=
  Complexif.ext (seed_entryR x.re) (seed_entryR x.im)

omit [G.DivPull] [HaveOmega k] in
lemma flame_sign (N)
    (z : (H.palette G.Pt P N).tie (A.trial P).complex X) (x) (h : z.val.1 = 0)
    (w : z.val.2 = (A.trial P).complex.i.app X x) :
    (A.prism X N).m z = (A.U P).spoke.complex.m X ((A.bareC P).kern.app X x) := by
  refine A.smoke_ext X ?_ ?_
  · rw [Palette.Ray.comm,h,map_zero]
    exact ((A.U P).spoke.complex.zero X _).symm
  · rw [smoke_flame,w]
    exact seed_entry _

omit [G.DivPull] [HaveOmega k] in
lemma wick_see (N x) (h : (A.prism X N).v x = 0) :
    (A.leaf P).formsAt X (H.legB N P.n x.val) = 0 :=
  congrArg Prod.fst
    (Flash.positive_vanishing (A.wick X) (x := H.legB N P.n x.val) h)

def lens (A : Album k G H) : A.Lens where
  lamp := A.lamp
  slot P := (A.U P).spoke.complex
  ray N _ X := A.prism X N
  natural := prism_natural
  move := spoke_move
  sign N _ _ := flame_sign N
  see N _ _ := wick_see N

end

namespace Lens

variable (L : A.Lens) (N : Cutoff)

abbrev band := L.lamp.band

lemma beam_ray (i : A.Hop X Y) (x) :
    (L.band.pull i) ((L.ray N Y).map x) =
      (L.ray N X).map ((A.band N).pull i x) :=
  L.natural le_rfl i (fiber N i) (fun _ => rfl) x

/-- The comparison of DGAs. -/
def compare : (A.band N).Hom L.band where
  app P := {
    app := fun X => (L.ray N X).map
    natural := fun u x => by
      rw [← L.band.up u, ← (A.band N).up u]
      exact L.beam_ray N (.up u) x
  }
  pres _ X := (L.ray N X).internal
  natural := L.beam_ray N

lemma drop {M} (h : M ≤ N) (x) :
    ((L.compare M).app P).app X ((H.dropMap (A.trial P) h).app X x) =
      ((L.compare N).app P).app X x := by
  let i := Hop.up (𝟙 X)
  have e (y) : y = A.midC.map i y :=
    ((A.midC.up (𝟙 X) y).trans
      (DFunLike.congr_fun ((A.trial P).complex.M.res_id X) y)).symm
  exact (L.natural h i (H.dropBridge (A.trial P) h X) e x).symm.trans
    ((L.lamp.up (𝟙 X) _).trans ((L.lamp.b P).id X _))

lemma compare_entry (x) :
    ((L.compare N).app P).app X ((A.score N P).entry.app X x) =
      (L.slot P).cycle.app X ((A.bareC P).kern.app X x) := by
  let z : (H.palette G.Pt P N).tie (A.trial P).complex X :=
    ⟨(0,(A.trial P).complex.i.app X x),
      ((A.trial P).complex.zero X x).trans (map_zero _).symm⟩
  erw [← (H.palette G.Pt P N).ker_knot (A.trial P).complex X z x rfl rfl]
  exact ((L.ray N X).map_knot z).trans (congrArg _ (L.sign N X z x rfl rfl))

lemma pull_cycle (i : A.Hop X Y) (x) :
    L.band.pull i ((L.slot Q).cycle.app Y x) = (L.slot P).cycle.app X (A.kerC.map i x) := by
  change (L.lamp.pull i).map (Flash.slip _ ((L.slot Q).m Y x)) =
    Flash.slip _ ((L.slot P).m X _)
  apply Flash.ext <;> simp [L.move]

end Lens
end OAI.NumberTheory.Langlands.HeckeLFunctions.Album
