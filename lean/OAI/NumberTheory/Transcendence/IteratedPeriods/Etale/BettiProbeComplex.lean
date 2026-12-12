module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.SimplexProbes
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.BettiTrivialization
public import OAI.NumberTheory.Transcendence.Lefschetz.Stiff
public import OAI.NumberTheory.Transcendence.Geo.Topos.Cohomology
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Vanish

/-!
# Betti complexes of families on probes

Singular cochains of the family give a complex of sheaves on pointed probes.
A trivialization of Betti path transport identifies the corresponding
cohomology sheaf with a constant sheaf.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

open CategoryTheory Betti SpaceOver

lemma generator_act_cohomology {S : Site} {p q : S.pt} (g : S.Gen p q) (X : CxSh S) (i : ℤ) (x) :
    g.act (X.H i).sheets x = (g.actCx X).H i x := by
  obtain ⟨a, rfl⟩ := X.cyclesCl_surjective i p x
  rw [g.act_map (X.cyclesCl i).map, X.cyclesCl_apply, X.cyclesCl_apply,
    Cx.Hom.H_cl _ (X.cycle_cyclesVal i p a)]
  exact congrArg (X.stalk q).cl (g.act_map (X.cyclesVal i).map a).symm

variable {B L : Type} [TopologicalSpace B] [TopologicalSpace L]
  {C : Type*} [Category* C]
  (A : Cell C) (D : C ⥤ SpaceOver L)
  (s : C(B, L)) (R : Type) [Ring R]

abbrev probeBettiComplex : ProbeComplex B where
  complex U := A.coh (via (D ⋙ probe (s.comp U.π)) R)
  restrict f := A.cohNat (viaPull R (Functor.whiskerLeft D (probeNaturalTransformation s f)))
  restrict_id U := by
    rw [show Functor.whiskerLeft D (probeNaturalTransformation s (𝟙 U)) = 𝟙 _ from rfl, viaPull_id]
    rfl
  restrict_comp f g := by
    rw [show Functor.whiskerLeft D (probeNaturalTransformation s (f ≫ g)) =
      Functor.whiskerLeft D (probeNaturalTransformation s f) ≫ Functor.whiskerLeft D (probeNaturalTransformation s g) from rfl, viaPull_comp]
    rfl

theorem probeBettiComplex_isGE (r : ℤ) (hr : ∀ i, r ≤ A.deg i) :
    (probeBettiComplex A D s R).sheaf.IsGE r :=
  fun _ => A.coh_isGE (fun i j _ => Betti.isGE j (by have := hr i; omega))

theorem probeBettiComplex_boundedBelow : (probeBettiComplex A D s R).sheaf.BoundedBelow := by
  obtain ⟨r,h⟩ := (Set.finite_range A.deg).bddBelow
  exact ⟨r, probeBettiComplex_isGE A D s R r (fun i => h (Set.mem_range_self i))⟩

def probeBettiComplex_decomposition (n : ℤ) : (probeBettiComplex A D s R).SectionDecomposition n :=
  let b (i : A.ι) (j : ℤ) := (pullbackLifts s (D.obj (A.X i))).decomposition R j
  { assemble U := {
      toFun x := {
        val i j := (b i j).assemble U (fun p f => (x p f).val i j)
        supp i j h := by
          refine Eq.trans (congrArg ((b i j).assemble U) ?_) (map_zero _)
          exact funext fun p => funext fun f => (x p f).supp i j h }
      map_zero' := Cell.coh_ext fun i j => map_zero ((b i j).assemble U)
      map_add' x y := Cell.coh_ext fun i j => map_add ((b i j).assemble U)
        (fun p f => (x p f).val i j) (fun p f => (y p f).val i j) }
    assemble_restrictToProbes U x := Cell.coh_ext fun i j => (b i j).assemble_restrictToProbes U (x.val i j)
    restrict_assemble f x := Cell.coh_ext fun i j => (b i j).restrict_assemble f (fun p g => (x p g).val i j) }


namespace BettiTrivialization

variable {A D s R} {h : A.Stiff D s} {i : ℤ} (E : BettiTrivialization A D s R h i)

def evaluateProbe (p : PointedProbe B) : ((probeBettiComplex A D s R).complex p.space).H i ≃+ E.M :=
  (h.evEquiv R i p.space.π _ p.collapses rfl).toAddEquiv.trans (E.eqv (p.space.π p.point))

lemma evaluateProbe_at (p : PointedProbe B) (x) (t : p.space.X) {b : B} (hb : p.space.π t = b) :
    E.evaluateProbe p x = E.eqv b (A.evS D R i (s.comp p.space.π) t (congrArg s hb) x) := by
  subst b
  let q : Path.Homotopic.Quotient p.point t := .mk (PathConnectedSpace.somePath _ _)
  erw [← h.tr_map_ev R i p.space.π q x, E.tr]
  rfl

lemma evaluateProbe_restrict (p q : PointedProbe B) (f : p.space ⟶ q.space) (x) :
    E.evaluateProbe p (((probeBettiComplex A D s R).restrict f).H i x) = E.evaluateProbe q x := by
  rw [E.evaluateProbe_at p _ p.point rfl, E.evaluateProbe_at q _ _ (f.over p.point)]
  apply congrArg
  exact A.evS_map D R i _ _ f.hom (fun t => congrArg s (f.over t)) p.point rfl x

def toConstantSheaf :
    ((probeBettiComplex A D s R).sheaf.H i).Hom (AbSh.const _ E.M) where
  app p := (E.evaluateProbe p).toAddMonoidHom
  map := by
    apply isSheafMap_of_generators
    intro p q f x
    rw [generator_act_cohomology, ProbeComplex.actCx_eq_restrict]
    exact ((probeGenerator p q f).act_const (E.evaluateProbe q x)).trans (E.evaluateProbe_restrict p q f x).symm

theorem toConstantSheaf_bijective (p) : Function.Bijective (E.toConstantSheaf.app p) := (E.evaluateProbe p).bijective

end BettiTrivialization

end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale
