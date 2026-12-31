module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Spray
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.PanelFace
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WingRoom

/-! # Local spray input -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

/-- Affine chart has a projection with controlled finite lifting. -/
structure Nozzle {G : Ground} {ι : Type} {A : G.Alg} (f : ι → A) where
  box : G.Alg
  g : MvPolynomial ι G.k →ₐ[G.k] box
  h : box
  map : box →ₐ[G.k] A
  over (a) : map (g a) = MvPolynomial.aeval f a
  inj : Function.Injective map
  unit : IsUnit (map h)
  finite : g.toRingHom.Finite
  horizontal {a} (ha : a ≠ 0) (c) : g a * c = 0 → c = 0
  powers (y : A) : ∃ (e n : ℕ) (c : box), y ^ (G.p ^ e) * map h ^ n = map c

namespace Nozzle
variable {G : Ground} {ι : Type} {A : G.Alg} {f : ι → A}

def spray (s : Spray G (MvPolynomial.aeval f)) : Nozzle (fun i => toAway s.r (f i)) where
  box := s.C
  g := s.g
  h := s.h
  map := s.map
  over a := (s.over a).trans (by
    have : (toAway s.r).hom.comp (MvPolynomial.aeval f) = MvPolynomial.aeval (fun i => toAway s.r (f i)) :=
      MvPolynomial.algHom_ext (fun i => by simp)
    exact DFunLike.congr_fun this a)
  inj := s.inj
  unit := by rw [s.eqn]; exact isUnit_toAway s.r
  finite := s.finite
  horizontal := s.horizontal
  powers := s.powers


private lemma nozzle_iso (x : A ⟶ G.home) (h : ∀ i, x (f i) = 0)
    [TopologicalSpace.NoetherianSpace (PrimeSpectrum A)]
    (cap : CapAt (pin x) (cutBy Set.univ f) 0) :
    IsolatedAt (Spec.map (CommAlgCat.ofHom (MvPolynomial.aeval f) : _ ⟶ A))
      ((ptIso _).hom ≫ Spec.map x) := by
  obtain ⟨s,o,m,l⟩ := isolate_closed (isClosed_cutBy isClosed_univ f) (pin x) (by
    intro q qs gen
    have a := cap q qs ((PrimeSpectrum.le_iff_specializes _ _).mpr gen)
    have : IsMax q := Order.coheight_eq_zero.mp (le_antisymm a (by simp))
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (PrimeSpectrum.isMax_iff.mp this))
  have e : ptSpec _ (bpt ((ptIso _).hom ≫ Spec.map x)) = pin x := by
    rw [bpt_comp,ptSpec_ptMap]
    exact congrArg _ (Subsingleton.elim ..)
  refine ⟨_,o.preimage (ptSpec _).continuous,show ptSpec _ _ ∈ s by rwa [e],?_⟩
  intro y ys eq
  apply (ptSpec _).injective
  rw [e]
  refine l _ ys ⟨Set.mem_univ _,fun i => ?_⟩
  apply_fun ptSpec _ at eq
  rw [ptSpec_ptMap,ptSpec_ptMap,e] at eq
  have v : MvPolynomial.X i ∈ (primeMap (CommAlgCat.ofHom (MvPolynomial.aeval f) : _ ⟶ A) (ptSpec _ y)).asIdeal := by
    rw [eq]
    change x (MvPolynomial.aeval f (MvPolynomial.X i)) = 0
    rw [MvPolynomial.aeval_X,h]
  change MvPolynomial.aeval (R := G.k) f (MvPolynomial.X i) ∈ (ptSpec A y).asIdeal at v
  rwa [MvPolynomial.aeval_X] at v


lemma exists_away [SprayAPI G] [Finite ι]
    [TopologicalSpace.NoetherianSpace (PrimeSpectrum A)]
    (x : A ⟶ G.home) (h : ∀ i, x (f i) = 0)
    (cap : CapAt (pin x) (cutBy Set.univ f) 0)
    (hp : PerfectQP (Spec A)) (pure : PureDim (Spec A) (Nat.card ι)) :
    ∃ a, x a ≠ 0 ∧ Nonempty (Nozzle (fun i => toAway a (f i))) := by
  obtain ⟨s,m⟩ := SprayAPI.exists_spray hp (nozzle_iso x h cap) (by
    intro y hy _
    simp [HasDim,pure y hy])
  exact ⟨_,m,⟨spray s⟩⟩

end Nozzle
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
