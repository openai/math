module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool.Cast
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.OfferSample

/-!
# Finale pays horizontally

The part needing care is compatibility of widthwise scan, in both
scenes, with a sale through a boundary route (so a mere
entry-commutation statement wouldn't suffice). `check`: compare on
dense clipping quiver by the loan on clips. Then the ticket theorem
`offers_before_sample` gets the offer in the unfolded scenes directly
from the widthwise offers.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool

open CategoryTheory.Langlands

open Supply _root_.Filter Lander Emission _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory DG
open Wall Wall.Ordnance
open ChartBook.Bounty
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {border : Legend.Patch l}
  {I Kyr : Type} {U : UFrame I} {V : UFrame Kyr}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {b : Album x U} {a a' : b.Snap} {p₀ : a.Photo} {p₁ : a'.Photo}

variable [Serre.Available.{0}]
    (r : Spool x U V)

-- Control projection costs.
set_option backward.isDefEq.lazyProjDelta false

abbrev showAt (j) := (r.frame j).run.years.stage U

variable {r} [LocalCore C] [SemTensor C] [TailTensor C] [DayLaw]
  (h : r.Turning border) (hp : p₀.Admitted border) (hp' : p₁.Admitted border)
  {k : ℝ} (rate : Theme.Records.Augment U p₀.g a.m p₁.g a'.m k)
  (c : Seal.Mode)
include h hp hp' rate

private theorem sell : r.saleAt p₀.g a p₁.g a' c k :=
  h.sale ⟨hp.focus,hp.covers,hp.nonempty⟩ ⟨hp'.focus,hp'.covers,hp'.nonempty⟩ rate c

private theorem rowSell : ∀ᶠ j in V.f, (r.showAt j).Sale c p₀.g a.m p₁.g a'.m k :=
  h.frames.mono fun _ f =>
    (f.age_at (hp.reshoot _)).sale c (f.age_at (hp'.reshoot _)) rate

variable [AlbumLaw] [SealLaw] [BookLaw]

private theorem check :
    (r.hall p₀.g a).CheckAcrossSample c (r.priceCast p₀.g a p₁.g a' c) V
      (r.years.scenes r.split p₀.g (r.records a)) c (r.pass p₁.g a' c)
      (fun j => (r.showAt j).cast c p₀.g a.m p₁.g a'.m)
      (r.scan p₀.g a c) (r.scan p₁.g a' c) := by
  have A := sell h hp hp' rate c
  have B := rowSell h hp hp' rate c
  have P := AlbumLaw.archive c (h.photo_choir hp)
  have Q := AlbumLaw.archive c (h.photo_choir hp')
  refine P.dense.check_across A.source.ready (P.valid.total _) P.samples ?_
  unfold priceCast
  rw [r.stage.cast_eq _ A.includes]
  exact PIT.Clippings.Loan.samples
    (M := r.stage.machine (r.records a))
    (R := (r.stage.machine (r.records a')).R)
    (c := r.years.clips r.split p₀.g (r.records a))
    ⟨A.includes, B.mono fun _ b => b.includes⟩ P.valid Q.valid Q.inStock.inPrint.valid
    (.id _) Q.samples
    (.of_forall fun j i => ⟨eqToIso ((r.showAt j).cast_eq _ i)⟩)

variable [Price.InitialAPI] [PrintLaw]

theorem Turning.offer {J : S.Jog} (jog : J.Runs p₀.g a.t a'.t p₀.j) (d : a.d ⊆ a'.d) :
    (r.bill p₀ c).Offers (p₀.compare p₁ J) (p₀.g.extendTo p₁.g)
      (r.bill p₁ c) (r.priceCast p₀.g a p₁.g a' c) := by
  have A := sell h hp hp' rate c
  have B := rowSell h hp hp' rate c
  let := h.inner
  refine offers_before_sample (p' := r.rush p₀ c) A.source.ready A.source.staffed
    A.target.staffed (h.fleet hp' c)
    ⟨(h.fleet hp c).crew, (h.fleet hp' c).crew, ?_,
      B.mono fun _ b => b.source.ready, k, B.mono fun _ b => b.soldAt⟩
    (AlbumLaw.archive c (h.photo_choir hp)).passport
    (AlbumLaw.archive c (h.photo_choir hp')).passport
    (carries_back ..) (carries_back ..) ⟨k, A.soldAt⟩ (check h hp hp' rate c)
    (h.frames.mono fun _ f =>
      (f.link (hp.reshoot _) (hp'.reshoot _) jog d rate).offer c c)
  exact p₀.g.safe_route _

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool
