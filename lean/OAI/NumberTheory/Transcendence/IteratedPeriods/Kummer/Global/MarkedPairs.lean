module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Gm
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Mark
public import OAI.NumberTheory.Transcendence.PeriodSystems.PairTransport
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective

/-!
# Marked pairs and base change

The Kummer pair marks two sections of the multiplicative group. Its markings
commute with base change and give a closed immersion when the difference
between the sections is a unit.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Kummer.Global
open Cell SFT

section Marks

variable {S T : Scheme.{0}} (u : S ⟶ T) (ι : Type) [Finite ι]

def bcIso : markObj S ι ≅ (markObj T ι).baseChange u :=
  (Sigma.mapIso fun _ => (baseChangeBaseIso u).symm) ≪≫
    (PreservesCoproduct.iso (baseChangeFunctor u) fun _ : ι => base T).symm

def markCart : Cart u (markObj S ι) (markObj T ι) :=
  ((Cart.ofIso (bcIso u ι)).comp ((markObj T ι).cart u)).cast (Category.id_comp u)

variable {ι}

lemma markIn_comm (i : ι) :
    (Cart.base u).Comm (markCart u ι) (markIn S i) (markIn T i) := by
  have h : markIn S i ≫ (bcIso u ι).hom =
      (baseChangeBaseIso u).inv ≫ (markIn T i).baseChange u := by
    erw [markIn, bcIso, Iso.trans_hom, Sigma.ι_mapIso_hom_assoc]
    exact congrArg _ (ι_comp_sigmaComparison (baseChangeFunctor u)
      (fun _ => base T) i)
  change (markIn S i).hom ≫ (bcIso u ι).hom.hom ≫ _ = _
  rw [← Category.assoc, ← comp_hom, h, comp_hom, Category.assoc,
    (comm_baseChange (markIn T i) u).eq, baseChangeBaseIso, Cart.iso_inv_assoc]

lemma markMap_comm
    {X : SFT S} {Y : SFT T} (c : Cart u X Y)
    {x : ι → (base S ⟶ X)} {y : ι → (base T ⟶ Y)}
    (h : ∀ i, (Cart.base u).Comm c (x i) (y i)) :
    (markCart u ι).Comm c (markMap x) (markMap y) := by
  suffices markMap x = (markCart u ι).liftMap c (markMap y) from
    this.symm ▸ Cart.comm_liftMap ..
  refine mark_ext fun i => ?_
  rw [markIn_markMap, ← (markIn_comm u i).liftMap_eq, Cart.liftMap_comp,
    markIn_markMap, (h i).liftMap_eq]

lemma closed_markMap
    {X : SFT S} (x : ι → (base S ⟶ X))
    (h : ∀ (K : Type) [Field K] (s : S.pt K),
      Function.Injective (fun i => (x i).pt (basePt s))) :
    IsClosedImmersion (markMap x).hom := by
  have := stalks_mark x
  constructor
  rw [Topology.IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap]
  refine ⟨(markMap x).hom.continuous, ?_, closedMap_mark x⟩
  refine (((tfae_universallyInjective (markMap x).hom).out 2 3 rfl rfl).mp (fun K _ => ?_)).1
  have p : Function.Injective ((markMap x).hom.pt (A := K)) := by
    refine Hom.injective_pt_of_fiberwise _ (fun s z w => ?_)
    obtain ⟨i,rfl⟩ := (markPt s ι).surjective z
    obtain ⟨j,rfl⟩ := (markPt s ι).surjective w
    rw [markMap_pt, markMap_pt]
    exact fun e => congrArg _ (h _ _ e)
  exact fun f g e => congrArg Scheme.pt.hom
    (show (⟨f⟩ : (markObj S ι).X.pt K) = ⟨g⟩ from p (Scheme.pt.ext e))

end Marks

abbrev Label := Option Unit

abbrev spots (S : Scheme.{0}) := markObj S Label

variable {A B : Type} [CommRing A] [CommRing B] (y : Aˣ)

abbrev tag (i : Label) := i.elim 1 (fun _ => y)

abbrev marks : spots (Sp A) ⟶ Gm A :=
  markMap (fun i => Gm.sectionOf (tag y i))

abbrev pair := Cell.pair (marks y)

lemma closed_marks (h : IsUnit ((y : A) - 1)) : IsClosedImmersion (marks y).hom := by
  apply closed_markMap
  intro K _ s i j e
  replace e := congrArg Units.val (congrArg (Gm.ptEquiv s) e)
  have hne : s.toRingHom y ≠ 1 := by
    simpa [sub_eq_zero] using (h.map s.toRingHom).ne_zero
  rcases i with _|⟨⟩ <;> rcases j with _|⟨⟩ <;>
    simp [tag,hne,hne.symm] at e ⊢

variable (t : A →+* B)

abbrev mark := Units.map t.toMonoidHom y

def bcArrow : OAI.NumberTheory.Transcendence.PeriodSystems.PairMorphism (Sp.map t) (marks (mark y t)) (marks y) where
  left := (markCart _ _).hom
  right := (Gm.cart _).hom
  overLeft := Cart.over ..
  overRight := Cart.over ..
  square := markMap_comm _ _ fun i => by
    rw [show tag (mark y t) i = mark (tag y i) t from by cases i <;> simp [tag,mark]]
    exact Gm.cart_comm_sectionOf ..

lemma bcArrow_cart : (bcArrow y t).Cartesian :=
  ⟨(markCart ..).pb, (Gm.cart ..).pb⟩

abbrev step : Along (pair (mark y t)) (pair y) (Sp.map t) := (bcArrow y t).along

lemma step_cart : (step y t).IsCart :=
  Along.isCart_pair _ _ _ _ _ (bcArrow y t).overLeft (bcArrow y t).overRight
    (bcArrow y t).square (bcArrow_cart y t).1 (bcArrow_cart y t).2

end OAI.NumberTheory.Transcendence.IteratedPeriods.Kummer.Global
