module

import OAI.NumberTheory.Langlands.AG.UniversallyClosed

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Landing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LintelCurrent
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WingRoom
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowBasis
public import OAI.NumberTheory.Langlands.AG.Slick
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Separated

/-! The deck over the raw vector atlas. -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

lemma IsoAbove.etale_comp_open {k : Type} [Field k] [ChartedAPI k] {X Y U : Space k}
    {f : X ⟶ Y} {u : U ⟶ X} {s : Set Y.Pt} (h : IsoAbove f s)
    (hs : IsOpen s) (hu : Etale u)
    (hr : Set.range (ptMap u) ⊆ ptMap f ⁻¹' s) :
    Etale (u ≫ f) := by
  have := IsoAbove.iff_isIso.mp h
  have ho : OpenImm ((Y.onSet s).preimage f).ι := by
    rw [← onSet_preimage]
    exact openImm_onSet (hs.preimage (continuous_ptMap f))
  have e := ho.lift_fac u (by rw [← onSet_preimage,range_ptMap_onSet]; exact hr)
  rw [← e, Category.assoc, ((Y.onSet s).isPullback_preimage f).w]
  exact ChartedAPI.etale_comp (ChartedAPI.etale_of_comp (e.symm ▸ hu) ho.etale)
    (ChartedAPI.etale_comp (ChartedAPI.etale_isIso _) (openImm_onSet hs).etale)

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type} {Y : Deck O σ}

section
variable (G : Ground) [MeadowQP G] [ChartedAPI G.k]

lemma Ground.timeline_pqp : PerfectQP G.line :=
  (MeadowQP.pqp _).openImm (.of_isIso G.lineMeadow.hom)

lemma Ground.day_zero : ClosedImm G.origin := by
  have := G.timeline_pqp.qcSepScheme
  refine ClosedImm.of_comp ?_ QcSepScheme.separated
  rw [show _ ≫ _ = 𝟙 _ from Subsingleton.elim ..]
  exact .of_isIso _

lemma Ground.day_open : IsOpen G.generic :=
  G.day_zero.pt.isClosed_range.isOpen_compl

end

namespace Deck

abbrev theatre (O : Layer S) (σ : Type) :=
  (R.line ×ₛ S.atlas O.level) ×ₛ R.meadow σ

def daylit (O : Layer S) (σ : Type) : Set (theatre O σ).Pt :=
  ptMap prod.fst ⁻¹' (ptMap prod.fst ⁻¹' R.generic)

lemma daylit_preimage : Y.generic = ptMap Y.vRaw ⁻¹' daylit O σ := by
  ext x
  cases x
  rfl

lemma Valid.iso_daylit (hy : Y.Valid) : IsoAbove Y.vRaw (daylit O σ) := by
  let g := prod.map O.forget (𝟙 (R.meadow σ))
  have sq : IsPullback prod.fst g O.forget prod.fst := by
    refine isPullback_of_app rfl ?_ ?_
    · intro A x y h h'
      have := congrArg Prod.snd h'
      exact Prod.ext h this
    intro A x y h
    exact ⟨(x,y.2),rfl,Prod.ext h rfl⟩
  refine IsoAbove.comp (f := Y.project) (g := g) ?_ (hy.layer.iso.base sq)
  exact hy.iso.mono (by rintro x; cases x; exact id)

variable [MeadowQP R.toGround] [ChartedAPI R.k]

lemma daylit_open : IsOpen (daylit O σ) :=
  (R.day_open.preimage (continuous_ptMap _)).preimage (continuous_ptMap _)

lemma deck_generic_open : IsOpen Y.generic :=
  by rw [daylit_preimage]; exact daylit_open.preimage (continuous_ptMap Y.vRaw)

lemma Valid.etale_raw (hy : Y.Valid) {X : Space R.k} {u : X ⟶ Y.space}
    (hu : Etale u) (hr : Set.range (ptMap u) ⊆ Y.generic) :
    Etale (u ≫ Y.vRaw) :=
  hy.iso_daylit.etale_comp_open daylit_open hu (daylit_preimage ▸ hr)

lemma theatre_pqp [NeZero O.level] [Finite σ] : PerfectQP (theatre O σ) :=
  (R.timeline_pqp.prod Shape.flightPQP).prod (MeadowQP.pqp _)

end Deck

section
variable (G : Ground) {ι : Type} [IsEmpty ι]

private lemma meadowZeroIso : IsIso (toPt (G.meadow ι)) := by
  rw [Space.isIso_iff_bijective]
  exact fun _ => ⟨fun _ _ _ => funext fun i => isEmptyElim i,
    fun _ => ⟨fun i => isEmptyElim i,rfl⟩⟩

private lemma meadowFiberIso : IsIso (G.meadowFlat ι) := by
  rw [Space.isIso_iff_bijective]
  exact fun _ => ⟨fun _ _ _ => funext fun i => isEmptyElim i,
    fun _ => ⟨fun i => isEmptyElim i,Prod.ext rfl (funext fun i => isEmptyElim i)⟩⟩

variable [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k]
  [FlatBasic G.k] [G.Basis]

lemma Ground.meadow_empty_orientation :
    G.meadowOp ι = flatOp (toPt _) := by
  have := meadowFiberIso (ι := ι) G
  let : Fintype ι := Fintype.ofIsEmpty
  rw [G.meadowOp_eq]
  rw [← flatOp_iso]
  exact flatOp_thenAs (Ground.Basis.ordinary _).flat (BSmooth.iso _).flat _

end

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [FlatBasic R.k] [R.Basis]
  [Good (pt R.k)] [ChartChow R.k] [Slick R.k] [ChartChowAPI R.k]
  [MeadowQP R.toGround] [ChartedAPI R.k] [NeZero O.level]

lemma Model.Flows.deck_rain {T : Trait S} {M : Model O T} {m} {θ : ECy M.space m}
    (h : M.Flows θ) (hv : M.deck.Valid) :
    M.deck.Flow θ := by
  intro U u hu hr
  have hg : Set.range (ptMap (u ≫ M.map)) ⊆ O.generic := by
    rintro _ ⟨x,rfl⟩
    erw [ptMap_comp]
    exact hr ⟨x,rfl⟩
  refine (h u hu hg).trans ?_
  have hvu := (Slick.et_bsmooth hu.domain Deck.theatre_pqp (hv.etale_raw hu.etale hr)).flat
  have := meadowZeroIso (ι := Empty) R.toGround
  have hg' := (BSmooth.iso (toPt (R.meadow Empty))).flat
  have := (R.timeline_pqp.prod (Shape.flightPQP (S := S) (l := O.level))).good
  rw [Deck.deckOp,R.meadow_empty_orientation,boxOp,flatOp_base hg',
    Op.chain_assoc _ _ _ (BMLaws.rep_good _) (hg'.rep.base (prod.isPullback ..).flip)
      hvu.rep (show (u ≫ M.deck.vRaw) ≫ prod.fst = (u ≫ M.map) ≫ O.forget from rfl),
    flatOp_thenAs (hg'.base (prod.isPullback ..).flip) hvu]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
