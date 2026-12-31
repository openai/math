module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScepterBalance
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ScepterWeather
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Sends

/-! # Criterion for a price formula on rigs -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

open Mint AG Space Filter _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type} [Finite σ]

abbrev Edition.qr (E : A.Edition σ) (X : A.Rig) := E.q X.cell

variable {E : A.Edition σ} {X Y : A.Rig}

/-- The usual refinement of certificate desks. -/
def Rig.Arrow.transfer (a : X.Arrow Y) (b : A.Body) (v : E.Valid) (o : E.ok X.cell) :
    (E.qr X).desk.Hom (E.qr Y).desk :=
  have oy := v.up o a.cell
  ((Edition.Into.refl E).token_good b v o oy a.cell).deskHom (v.healthy b oy)

abbrev Rig.register (X : A.Rig) (z : X.farm.special.gd.Pixel) : Node R.k :=
  ⟨_,_,z.set,z.closed,z.stable⟩

/-- A class matches the prices given in every entry of a script
(each on its own support). -/
def Edition.Newser (E : A.Edition σ) {X : A.Rig} {z : X.farm.special.gd.Pixel}
    (j : ℕ) (x : (X.register z).K) (s : (E.qr X).desk.Script) :=
  ∀ ⦃d P⦄, (d,P) ∈ s → (X.register z).MatchOn (E.qr X).H j ((E.qr X).extent d) x P

universe u

/-- **Scepter theorem.** At an activated rig, a linear
combination of classes with coefficients in ℂ; the
support for the group is any pixel lying over the basic locus.
Suppose

* for each class separately we have a script matching
  it (as in the certificate construction),
* we also see a polynomial formula for the linear combination
  (possibly just upon restriction to the *carrier* of interest).

Then: eventually upon ordinary refinement of rigs *that formula
holds* for the linear combination of the scripts, on that carrier.
In particular, when the scripts have whole-support meaning
(are sound), that linear combination of prices, applied to an object
on the refined carrier, reads as the specified differential operator
there (`sum_read`).
-/
def Scepter (A : Ordnance S) (b : A.Body) : Prop :=
  ∀ {σ : Type} [Finite σ] {E : A.Edition σ} (v : E.Valid)
    {X : A.Rig} (o : E.ok X.cell) (i : R.I) (j : ℕ) {z : X.farm.special.gd.Pixel}
    {κ : Type u} [Fintype κ] {r} {x : κ → (X.register z).K}
    {s : κ → (E.qr X).desk.Script} {c p},
    z.set ⊆ X.heath i →
    (∀ k, E.Newser j (x k) (s k)) →
    r ≠ [] →
    (X.register z).BalanceOn (E.qr X).H j ((E.qr X).whereAll r) x c p →
    ∀ᶠ Y : A.Rig in atTop, ∀ a : X.Arrow Y, let f := a.transfer b v o
      (E.qr Y).desk.SumFormula (fun k => f.script (s k)) c (r.map f.depth) (f.poly p)


/-- In particular can take support as large as any finite union
of transferred palette caps. -/
lemma Rig.cap_heath [MarkerAPI R.p R.k R.n R.E] (X : A.Rig) (i : R.I)
    {a : ℕ} {q : Eon} {h : q.Valid S a} {α : Type} (u : X.O.reed.Map (h.reed i α)) :
    ptMap (X.farm.special.map ≫ u.f) ⁻¹' (h.band i α) ⊆ X.heath i := by
  intro y m
  apply u.heath
  apply h.band_heath
  simpa only [Set.mem_preimage, ptMap_comp] using m

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

end
