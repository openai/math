module
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex.Payment
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Studio
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Crop

/-! # Determination on a single probe -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex
open _root_.CategoryTheory DG Lab
open Probe

variable {κ σ : Type} {M : Lab κ} [Fintype σ] {d : σ → ℕ}
  {G : Graph} {H : Heart}

/-- Through a realization of the coefficients adapted to the model,
the price probes and raw readings agree.
Use any given seal mode for completeness. -/
structure Model (m : Seal.Mode) (s : Stencil σ κ) (R : Roll G (Line ℚ d) H.C)
    (P : Venue M) (y : G.Rep P.C.Obj) : Prop where
  complete ⦃z⦄ : z ∈ M.tube → m.Complete (P.P.price z)
  beam : ∃ (Y : Mint H) (r : ℝ), Y.Good r ∧ ProbeBeam M s (R.post Y.up) P.P.price y r

/-- Initial such model (amongst price-preserving maps commuting on generators,
not requiring specified comparisons). -/
structure Formed (m : Seal.Mode) (s : Stencil σ κ) (R : Roll G (Line ℚ d) H.C)
    (P : Venue M) (y : G.Rep P.C.Obj) : Prop extends Model m s R P y where
  first (P' : Venue M) (y' : G.Rep P'.C.Obj) : Model m s R P' y' →
    ∃! j : P.C ⟶ P'.C, BP.Shows j 1 ∧ Nonempty (y.post j.h ≅ y')

structure Offered (m : Seal.Mode) (s : Stencil σ κ) (R : Roll G (Line ℚ d) H.C)
    (P : Venue M) (y : G.Rep P.C.Obj) : Prop where
  cover : s.Covers M
  high : ∀ i, ∀ᶠ t in probeHigh d, R.live i t
  models {R'} : R.Match R' → (∀ i, ∀ᶠ t in probeHigh d, R'.live i t) → Formed m s R' P y

variable {m : Seal.Mode} {s : Stencil σ κ} {R : Roll G (Line ℚ d) H.C}
  {P : Venue M} {y : G.Rep P.C.Obj}

theorem Offered.formed (h : Offered m s R P y) : Formed m s R P y :=
  h.models (R.matchPost (Iso.refl (𝟭 H.C))) h.high

theorem Formed.receives {P' : Venue M} {y' : G.Rep P'.C.Obj}
    (h : Formed m s R P y) (u : Model m s R P' y') :
    Receives P P' y y' :=
  let ⟨j,a,_⟩ := h.first _ _ u
  ⟨1,j,a⟩

variable [SealLaw] [PricingAPI] [ComparisonAPI] [MintLaw] [PrismLaw]
  {U : Studio κ}

/-- A dense graph and covering high pencil suffice. -/
theorem offer (w : U.Works M)
    (b : U.test.Pencil d s) (c : s.Covers M) (high : U.High b)
    (f : G.Map U.seed) (e : (U.stage M).Dense m f) :
    Offered m s ((U.film b).pre f) ((U.stage M).sec m) (((U.stage M).gen m).pre f) where
  cover := c
  high i := high (f.obj i)
  models {R'} i r := {
    complete _ hx := w.ready.complete m hx
    beam := ⟨_,_,U.heart.master.toGood,((w.beam m b).pre f).restrict (i.post U.heart.mint.up)⟩
    first P' y' u := by
      obtain ⟨Y,a,good,p⟩ := u.beam
      have k : ((U.stage M).pre f).Match m P'.P.price y' 1 :=
        Scene.match_mint c m U.heart.master (by simpa only [one_mul] using good) _ r
          (((w.models.beam b).pre f).restrict (i.post U.heart.mint.up)) p
      have j := e.transfer w.ready u.complete k
      exact ⟨_,j,fun _ j' => e.unique w.ready u.complete j' j⟩
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex
