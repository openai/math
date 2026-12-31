module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Broad
import OAI.NumberTheory.Langlands.AG.Space.External
import OAI.NumberTheory.Langlands.PerfectionPullback
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.AG.Smooth
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Openness of layer transitions including power ramification

As in `Layer.Map.broad` (Broad), now allowing ramification: positive
power maps on the line are universally open. Indeed this is true for
the ordinary line (flat finitely presented), and projection from
the perfect line is itself universally open, as is its diagonal.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

variable (G : Ground)

namespace Ground

open Polynomial

private abbrev coordinate : CommAlgCat G.k := CommAlgCat.of G.k (Polynomial G.k)

private def ordinary : G.line ⟶ Spec (coordinate G) where
  app {A} t := CommAlgCat.ofHom (aeval ((core.proj G.p A) t))
  naturality {A B} f t := by
    apply CommAlgCat.hom_ext
    apply Polynomial.algHom_ext
    change aeval _ X = f (aeval _ X)
    rw [aeval_X, aeval_X]
    exact ConcreteCategory.congr_hom (core.map_proj G.p f) t

private lemma equivalence : PerfectEquiv G.p (ordinary G) := by
  intro A h
  have hproj := ConcreteCategory.bijective_of_isIso (core.proj G.p A)
  constructor
  · intro x y hxy
    apply hproj.1
    have := ConcreteCategory.congr_hom hxy X
    change aeval _ X = aeval _ X at this
    rwa [aeval_X, aeval_X] at this
  · intro f
    change coordinate G ⟶ A at f
    obtain ⟨x, hx⟩ := hproj.2 (f X)
    refine ⟨x, CommAlgCat.hom_ext (Polynomial.algHom_ext ?_)⟩
    change aeval _ X = _
    rwa [aeval_X]

private def stretch (n : ℕ+) : coordinate G ⟶ coordinate G :=
  CommAlgCat.ofHom (expand G.k n)

private lemma commutes (n : ℕ+) :
    G.ram n ≫ ordinary G = ordinary G ≫ Spec.map (stretch G n) := by
  refine Space.hom_ext fun A t => CommAlgCat.hom_ext (Polynomial.algHom_ext ?_)
  change G.Coord A at t
  change aeval ((core.proj _ _).hom (t ^ (n:ℕ))) X =
    aeval _ (expand _ _ X)
  rw [aeval_X, expand_X, map_pow, map_pow, aeval_X]

private lemma torsion_free {A B : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    [CommRing B] [IsDomain B] {f : A →+* B} (hf : Function.Injective f) : f.Flat := by
  let := f.toAlgebra
  have : Module.IsTorsionFree A B := Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  change Module.Flat A B
  infer_instance

private lemma stretched (n : ℕ+) : UnivOpen (Spec.map (stretch G n)) := by
  have hf : AG.Flat (Spec.map (stretch G n)) := by
    rw [AG.Flat, locally_spec]
    change (expand G.k n).toRingHom.Flat
    exact torsion_free (expand_injective n.pos)
  have hp : LocallyFinitePresentation (Spec.map (stretch G n)) := by
    rw [LocallyFinitePresentation, locally_spec]
    change (expand G.k n).toRingHom.FinitePresentation
    have : (algebraMap G.k (Polynomial G.k)).FinitePresentation :=
      RingHom.finitePresentation_algebraMap.mpr inferInstance
    refine RingHom.FinitePresentation.of_comp_finiteType
      (algebraMap G.k _) ?_ (RingHom.finiteType_algebraMap.mpr inferInstance)
    rwa [show (expand G.k n).toRingHom.comp (algebraMap G.k _) = algebraMap G.k _
      from RingHom.ext (expand G.k n).commutes]
  exact ⟨fun sq => (hf.base sq).isOpenMap (hp.base sq)⟩

private lemma open_of_equiv {Y Z : Space G.k} {f : Y ⟶ Z} (h : PerfectEquiv G.p f) :
    UnivOpen f :=
  ⟨fun sq => (h.base sq).isHomeomorph.isOpenMap⟩

public lemma ram_power_broad (n : ℕ+) : UnivOpen (G.ram n) := by
  apply UnivOpen.cancel (g := ordinary G)
  · rw [G.commutes n]
    exact (open_of_equiv G (equivalence G)).comp (stretched G n)
  · apply open_of_equiv G
    have he : PerfectEquiv G.p (pb.fst (ordinary G) (ordinary G)) :=
      (equivalence G).base (pb.isPullback _ _).flip
    refine PerfectEquiv.of_comp_right ?_ he
    change PerfectEquiv G.p (𝟙 _)
    exact PerfectEquiv.of_isIso _ _

end Ground

variable {R : Roster} {S : Shape R} {O P : Layer S}

public lemma Layer.Map.broad_ram (f : O.Map P) (ho : O.Valid) (hp : P.Valid) :
    UnivOpen f.map := by
  obtain ⟨_, p, hp', hs⟩ := hp.charted.atlas
  refine UnivOpen.cancel_chart ?_ hp'.etale hs (hp.etale hp')
  have eq : f.map ≫ P.forget = O.forget ≫ prod.map (R.ram f.e) (S.forget f.le) :=
    Space.hom_ext fun _ x => Prod.ext (f.t x) (f.base x)
  rw [eq]
  exact ho.broad.comp
    (((R.ram_power_broad f.e).base (prod.map_fst_pb _ _)).comp
     ((S.broad_forget f.le).base (prod.map_snd_pb _ _)))

public lemma Layer.Map.broad_ram_square (f : O.Map P) :
    IsPullback O.spIncl f.sp f.map P.spIncl := by
  refine isPullback_of_app rfl ?_ ?_
  · exact fun _ _ _ h _ => Subtype.ext h
  · intro A x y h
    have t := f.t x
    rw [h] at t
    refine ⟨⟨x, (R.ram_zero_iff _ _).mp (t.symm.trans y.property)⟩, rfl, Subtype.ext h⟩

public lemma Layer.Map.broad_ram_sp (f : O.Map P) (ho : O.Valid) (hp : P.Valid) :
    UnivOpen f.sp :=
  (f.broad_ram ho hp).base f.broad_ram_square

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
