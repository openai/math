module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.NF
public import OAI.NumberTheory.Transcendence.MixedTate.AV.AV
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageProper
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageDimension
public import OAI.NumberTheory.Transcendence.Geo.Spread.UnifAGp
public import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-!
# Number-field models

We prove `NFTheory` by spreading out; the endomorphism ring in the
abelian-variety case is finite over `ℤ` by complex uniformization so
we only have to spread out finitely many extra morphisms. We do not
have to spread out finiteness properties because goodness and
abelian-variety-ness reflect along extension of the ground field.
-/

public section
noncomputable section

open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

lemma AGp.Cart.desc_abVar {k k' : Type} [Field k] [Field k']
    {G : AGp (Sp k)} {G' : AGp (Sp k')} {u : Sp k' ⟶ Sp k}
    (a : AGp.Cart u G' G) (h : G'.AbVar) : G.AbVar := by
  have : Surjective u := ⟨Function.surjective_to_subsingleton _⟩
  have hp := h.proper
  have : UniversallyClosed G.alg.π := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @UniversallyClosed) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    a.alg.pb.flip ⟨⟨this, inferInstance⟩, inferInstance⟩ inferInstance
  exact G.abVar_iff_of_field.mpr ⟨⟨⟩, (a.desc_good h.toGood).geomIntegral⟩

namespace Spread

structure ComplexNF where
  field : IntermediateField ℚ ℂ
  nf : NumberField field

namespace ComplexNF

attribute [instance] nf

instance : Preorder ComplexNF := Preorder.lift field

instance : Nonempty ComplexNF := ⟨⟨⊥, by constructor⟩⟩

instance : IsDirectedOrder ComplexNF where
  directed i j := by
    refine ⟨⟨i.field ⊔ j.field, ?_⟩, ?_, ?_⟩
    · constructor
    · exact le_sup_left (a := i.field) (b := j.field)
    · exact le_sup_right (a := i.field) (b := j.field)

@[expose, implicit_reducible]
def ringTower : RingTower (WithTop ComplexNF) :=
  (RingTower.intermediateFieldsStages field (fun _ _ h => h)).withTop
    (A := CommRingCat.of qbar)
    (fun i => CommRingCat.ofHom (inclQbar i.field).toRingHom)
    (fun _ _ _ => by ext; rfl)

instance : ringTower.Good := by
  apply RingTower.good_withTop
  · intro (x : qbar)
    let K := IntermediateField.adjoin ℚ ({x.val} : Set ℂ)
    have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional x.property
    exact ⟨⟨K, by constructor⟩, (⟨_, IntermediateField.subset_adjoin ℚ _
      (Set.mem_singleton _)⟩ : K), rfl⟩
  · intro i a b e
    obtain rfl : a = b := inclQbar_injective i.field e
    exact ⟨_, le_rfl, rfl⟩

abbrev tower : Tower (WithTop ComplexNF) := ringTower.spec

end ComplexNF
end Spread

namespace AGp

open Spread

section Marks

variable {k k' : Type} [Field k] [Field k'] {G : AGp (Sp k)} {G' : AGp (Sp k')}
    {u : Sp k' ⟶ Sp k}

private def pointSection (x : G.ratPt) : SFT.base _ ⟶ G.alg :=
  G.ofPt (fun _ => G.ratMap _ x) (by intros; simp)

private lemma desc_point
    (b : Cart u G' G) {a : SFT.Cart u (SFT.base _) (SFT.base _)}
    {y : G'.ratPt} {f : SFT.base _ ⟶ G.alg}
    (hc : a.Comm b.alg (pointSection y) f) :
    ∃ x : G.ratPt, b.liftRat x = y := by
  refine ⟨G.run f (SFT.basePt _), (b.pt rfl).injective ?_⟩
  rw [Cart.pt_liftRat]
  unfold ratMap
  rw [← run_transferPt, SFT.basePt_unique (transferPt ..)]
  have h := hc.pt (SFT.basePt (Sp.pt (.id k')))
  rw [SFT.basePt_unique (a.pt _), ← raw_run, ← raw_run, pointSection, run_ofPt, ratMap_id] at h
  exact (G.rawEquiv _).injective h.symm

end Marks

private lemma fp (G : AGp (Sp qbar)) : IsFP G.alg.π := by
  have : LocallyOfFinitePresentation G.alg.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  constructor

open ComplexNF

variable [BasicFacts.{0}]

private lemma desc_markings {G : AGp (Sp qbar)} (h : G.Good)
    {ι : Type} [Finite ι] (j : (ι → ℤ) →+ G.ratPt) :
    ∀ᶠ K : ComplexNF in atTop,
      ∃ (H : AGp (Sp K.field)) (b : Cart (Sp.map (inclQbar K.field).toRingHom) G H)
        (j' : (ι → ℤ) →+ H.ratPt), H.Good ∧ ∀ x, b.liftRat (j' x) = j x := by
  let r := Pi.basisFun ℤ ι
  obtain ⟨c, L, ⟨U⟩⟩ := (spread_agp tower G (fp G)).exists
  have ev := From.all fun i =>
    (Unif.base tower c).spread_hom U.alg (pointSection (j (r i)))
  refine From.start c (ev.mono ?_)
  intro K hK hpt
  let H : AGp (Sp K.field) := L.val (.of K hK)
  let b : Cart (Sp.map (inclQbar K.field).toRingHom) G H :=
    U.cart (i := Scope.of K hK) le_top
  have desc (i : ι) : ∃ x : H.ratPt, b.liftRat x = j (r i) := by
    obtain ⟨s, hs⟩ := hpt i
    exact desc_point b (hc := hs.comm (le_top (a := ⊥)))
  choose x hx using desc
  have eq : b.liftRat.toIntLinearMap ∘ₗ r.constr ℤ x = j.toIntLinearMap := by
    apply r.ext
    intro i
    simpa using hx i
  exact ⟨H, b, (r.constr ℤ x).toAddMonoidHom, b.desc_good h, DFunLike.congr_fun eq⟩

private lemma desc_av [ExpTheory] {A : AGp (Sp qbar)} (h : A.AbVar) :
    ∀ᶠ K : ComplexNF in atTop,
      ∃ (B : AGp (Sp K.field)) (b : Cart (Sp.map (inclQbar K.field).toRingHom) A B),
        B.AbVar ∧ Function.Bijective b.liftEnd := by
  let s := Sp.pt (algebraMap qbar ℂ)
  have := h.finite_hom s A
  obtain ⟨D, hD⟩ := Module.Finite.fg_top (R := ℤ) (M := A ⟶ A)
  obtain ⟨c, L, ⟨U⟩⟩ := (spread_agp tower A (fp A)).exists
  have ev := From.all fun f : D => U.spread_hom U f.val
  refine From.start c (ev.mono ?_)
  intro K hK hdesc
  let B : AGp (Sp K.field) := L.val (.of K hK)
  let b : Cart (Sp.map (inclQbar K.field).toRingHom) A B :=
    U.cart (i := Scope.of K hK) le_top
  let l : (B ⟶ B) →ₗ[ℤ] (A ⟶ A) := b.liftEnd.toAddMonoidHom.toIntLinearMap
  refine ⟨B, b, b.desc_abVar h, b.liftMap_injective_of_complex b s,
    (LinearMap.range_eq_top (f := l)).mp (top_unique ?_)⟩
  rw [← hD, Submodule.span_le]
  intro f hf
  obtain ⟨g, hg⟩ := hdesc ⟨f, hf⟩
  exact ⟨g.val ⊥, (hg.comm (le_top (a := ⊥))).liftMap_eq⟩

theorem NFTheory.assemblyStep [ExpTheory] : NFTheory where
  desc_marks h _ _ j := by
    obtain ⟨K, s⟩ := eventually_atTop.mp (desc_markings h j)
    exact ⟨K.field, K.nf, fun F _ e => s ⟨F, inferInstance⟩ e⟩
  desc_av h := by
    obtain ⟨K, s⟩ := eventually_atTop.mp (AGp.desc_av h)
    exact ⟨K.field, K.nf, fun F _ e => s ⟨F, inferInstance⟩ e⟩

end AGp
end OAI.NumberTheory.Transcendence
