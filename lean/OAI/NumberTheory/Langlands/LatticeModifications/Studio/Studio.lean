module

public import OAI.NumberTheory.Langlands.LatticeModifications.SceneBeam
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Pencil

/-! # Studios stage raw readings as scenes -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory Filter DG Probe

/-- Pure data:
* tester presentation,
* abelian coefficients,
* seed quiver,
* semantics of the seeds evaluated on packets (only live tails matter).

Not tied to a particular geometric/raw constructor. -/
structure Studio (ι : Type) where
  test : Test ι
  heart : Heart
  seed : Graph
  roll : Roll seed test.Packet heart.C

namespace Studio

variable {ι : Type}

/-- A model for the house venue on a board. -/
structure Back (L : Lab ι) (G : Graph) where
  venue : L.Venue
  eval : G.Rep venue.C.Obj

open scoped ZeroObject in
instance (L : Lab ι) (G : Graph) : Nonempty (Back L G) := by
  let M : Metal := Classical.ofNonempty
  let V : L.Venue := { C := M.C, P := { price := fun _ => M.price, χ := fun _ => 0 } }
  exact ⟨⟨V, ⟨fun _ => 0, fun _ => 0⟩⟩⟩

variable (U : Studio ι) {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ ι}

/-- The semantics evaluated on a pencil of packets. -/
def film (P : U.test.Pencil d s) := U.roll.via P.f

def High (P : U.test.Pencil d s) : Prop :=
  ∀ i, ∀ᶠ t in probeHigh d, (U.film P).live i t

/-- Everything required of a house model: completeness and probe readings
at one master coefficient realization. Existence to be established in
applications using the actual tester diagram category as house, with prices
from tester tariffs. -/
structure Models (L : Lab ι) (b : Back L U.seed) : Prop where
  complete ⦃z⦄ : z ∈ L.tube → (b.venue.P.price z).Complete
  charge ⦃z⦄ (hz : z ∈ L.tube) (X) :
    (b.venue.P.price z).Z X = MvPolynomial.eval (-z) (b.venue.P.χ X)
  beam {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ ι}
    (P : U.test.Pencil d s) :
    ProbeBeam L s ((U.film P).post U.heart.mint.up)
      b.venue.P.price b.eval 1

def Works (L : Lab ι) : Prop := ∃ b, U.Models L b

/-- Pick one model, with a fallback. -/
def back (L : Lab ι) := Classical.epsilon (U.Models L)

/-- The scene of the studio on a board, always defined. -/
abbrev stage (L : Lab ι) : Scene L where
  house := (U.back L).venue
  seed := U.seed
  eval := (U.back L).eval

variable {U} {L : Lab ι}

theorem Works.models (w : U.Works L) : U.Models L (U.back L) :=
  Classical.epsilon_spec w

theorem Works.ready (w : U.Works L) : (U.stage L).Ready :=
  w.models.complete

theorem Works.beam [SealLaw] (w : U.Works L) (m : Seal.Mode) (P : U.test.Pencil d s) :
    ProbeBeam L s ((U.film P).post U.heart.mint.up)
      ((U.stage L).sec m).P.price ((U.stage L).gen m) 1 := by
  have v := w.ready.see m
  simpa only [one_mul] using! (w.models.beam P).comp v.shows v.gen

/-- For a covering high pencil and a route to another priced category:
sending the generators to a target representation requires

* a beam in target detecting prices along the stencil (at scale a);
* agreement on sufficiently high actual pencil evaluations in a
  realization of the source coefficients.

The realization can vary with the comparison.
Use `ProbeBeam.restrict` to pass to the smaller film (e.g. common
Live tail) and levelwise isomorphisms. -/
theorem Works.matches [MintLaw] [PrismLaw] [PricingAPI] [ComparisonAPI]
    (w : U.Works L) (m : Seal.Mode) (P : U.test.Pencil d s) (cover : s.Covers L)
    {D : DGCat.{0}} [Stable D] {p : (ι → ℂ) → Price D.triCat}
    {a r} {g : U.seed.Rep D.Obj}
    {R : Roll U.seed (Line ℚ d) U.heart.C}
    (e : (U.film P).Match R) (hr : ∀ i, ∀ᶠ t in probeHigh d, R.live i t)
    {Y : Mint U.heart} (y : Y.Good (r * a))
    (b : ProbeBeam L s (R.post Y.up) p g a) :
    (U.stage L).Match m p g r :=
  Scene.match_mint cover m U.heart.master y R hr
    ((w.models.beam P).restrict (e.post _)) b

theorem Works.transfer [MintLaw] [PrismLaw] [PricingAPI] [ComparisonAPI] [SealLaw]
    (w : U.Works L) (m : Seal.Mode) (P : U.test.Pencil d s)
    (cover : s.Covers L) (high : U.High P)
    {D : DGCat.{0}} [Stable D] {p : (ι → ℂ) → Price D.triCat}
    (hp : ∀ ⦃z⦄, z ∈ L.tube → m.Complete (p z))
    {a r} {g : U.seed.Rep D.Obj}
    {Y : Mint U.heart} (y : Y.Good (r * a))
    (b : ProbeBeam L s ((U.film P).post Y.up) p g a) :
    (U.stage L).At m p g r ((U.stage L).go m p g) :=
  w.ready.transfer hp
    (Scene.match_mint cover m U.heart.master y _ high (w.models.beam P) b)

variable (U)

/-- Call it plank if one (high) pencil covers it. -/
def Plank (L : Lab ι) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (d : σ → ℕ) (s : Lab.Stencil σ ι)
    (P : U.test.Pencil d s), s.Covers L ∧ U.High P

def pre {H : Graph} (f : Graph.Map H U.seed) : Studio ι where
  test := U.test
  heart := U.heart
  seed := H
  roll := U.roll.pre f

variable {U}

theorem Works.pre {H : Graph} (w : U.Works L) (f : Graph.Map H U.seed) :
    (U.pre f).Works L :=
  ⟨⟨_,(U.back L).eval.pre f⟩, w.models.complete, w.models.charge,
    fun P => (w.models.beam P).pre f⟩

theorem Plank.pre {H : Graph} (k : U.Plank L) (f : Graph.Map H U.seed) :
    (U.pre f).Plank L := by
  obtain ⟨_,fσ,_,_,P,c,h⟩ := k
  exact ⟨_,fσ,_,_,P,c,fun i => h (f.obj i)⟩

theorem Works.pre_transfer [MintLaw] [PrismLaw] [PricingAPI] [ComparisonAPI] [SealLaw]
    (w : U.Works L) (m : Seal.Mode)
    {H : Graph} (f : Graph.Map H U.seed) (k : (U.pre f).Plank L) :
    let A := (U.pre f).stage L
    let p := ((U.stage L).sec m).P.price
    let g := ((U.stage L).gen m).pre f
    A.At m p g 1 (A.go m p g) := by
  obtain ⟨_,_,_,_,P,c,h⟩ := k
  exact (w.pre f).transfer m P c h (fun _ u => w.ready.complete m u)
    (Y := U.heart.mint) (a := 1) (by rw [one_mul]; exact U.heart.master.toGood)
    ((w.beam m P).pre f)

end Studio
end OAI.NumberTheory.Langlands.LatticeModifications
