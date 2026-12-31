module

public import OAI.NumberTheory.Langlands.LatticeModifications.Jolt
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.DeformDegree
import OAI.NumberTheory.Langlands.LatticeModifications.Teich.TeichOpen
import OAI.NumberTheory.Langlands.AG.Op.Rescale

/-! The unit degree deformation argument applies to our digit coordinates. -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Savanna
open AG Space

variable {G : Savanna} {ι : Type} {X : Space G.k}

/-- Reduction to origin coordinates. -/
private lemma null (x : pt G.k ⟶ G.meadow ι)
    (h : ∀ i, core.proj G.p (baseAlg G.k) (x.app () i) = 0) :
    x = G.meadowOrigin _ := by
  have e : x.app (A := baseAlg G.k) () = (G.meadowOrigin _).app () := funext fun i => by
    apply (ConcreteCategory.bijective_of_isIso (core.proj ..)).injective
    exact (h i).trans (map_zero (core.proj ..).hom).symm
  refine Space.hom_ext fun A _ => (x.naturality (fromBase A) ()).trans ?_
  erw [e, ← Hom.naturality]; rfl


variable {n : ℕ} {E : Type} {l : ℕ}

private def pasture (e : teich G.p G.k n E l ⟶ X) [IsIso e] :
    X ⟶ G.meadow (Teich.Index n E l) :=
  inv e ≫ Hom.perfection _ (Teich.openSub ..).ι ≫ inv (G.meadowPerf _)

private lemma pasture_app {A : G.Alg}
    (e : teich G.p G.k n E l ⟶ X) [IsIso e] (x : X A) (i) :
    core.proj _ _ ((pasture e).app x i) =
      teich.vector ((inv e).app x) i := by
  have g := G.meadowPerf_app _ ((pasture e).app x)
  rw [← Space.comp_app,pasture,Category.assoc,Category.assoc,IsIso.inv_hom_id_assoc] at g
  exact congrArg (fun u => u.2 i) g.symm

private lemma pasture_open [Finite E] (e : teich G.p G.k n E l ⟶ X) [IsIso e] :
    OpenImm (pasture e) :=
  (OpenImm.of_isIso _).comp (((Teich.openImm ..).perfection _).comp (OpenImm.of_isIso _))


variable [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k]
  [FlatAPI G.k] [Good (pt G.k)] [OpenSurjAPI G.k]
  [ChowPointAPI G.k] [LocalDegreeAPI G.k]

variable (homotopy : ∀ (i : Type) [Fintype i], BHomotopy (G.meadow i).toPt)
include homotopy

private lemma clean [Fintype ι] (j : X ⟶ G.meadow ι) (x : pt G.k ⟶ X)
    (ho : OpenImm j)
    (hx : ∀ i, core.proj G.p (baseAlg G.k) (j.app (x.app ()) i) = 0)
    (f : X ⟶ X) (ord : SameOrder j (f ≫ j)) (α : Op X.toPt) :
    ChartAt f x α α := by
  have hz := (ord (baseAlg G.k) (x.app ())
    (fun i => by rw [hx]; exact not_isUnit_zero) 0).mp (fun i => by rw [hx])
  obtain ⟨μ,_,hm⟩ := homotopy ι
  have := hm.rep.source
  have := ho.bsmooth.rep.source
  have h := (chartAt_localDegree hm.toStrong).mpr
    (unit_degree (homotopy Unit) hm.toStrong (null _ hx) (null _ (fun i => zero_dvd_iff.mp (hz i))) ho ord)
  have g : ChartAt j (x ≫ f) (chartOp μ j) μ :=
    ⟨flatOp _, rfl, ho.isolatedAt _, LocalDegreeAPI.degree_open ho _⟩
  rw [g.precede (hm.toStrong.thenAs ho.bsmooth.strong rfl) hm.toStrong] at h
  obtain ⟨c,hc⟩ := (hm.cyclic.restrict ho).gen (α.eval (ptClass _))
  have e : α = c • chartOp μ j := (pt_duality _).ext (by rw [hc]; simp [Op.eval]; rfl)
  obtain ⟨t,w,ct⟩ := h
  exact ⟨t, by rw [e,Op.smul_thenAs,w],ct⟩

variable (G n E)
lemma joltAPI [Finite E] : JoltAPI G.p G.k n E where
  clean {l X α _} _ e _ f h := by
    let := Fintype.ofFinite E
    refine clean homotopy _ _ (pasture_open e) ?_ f ?_ α
    · intro i
      erw [pasture_app, ← Space.comp_app, Category.assoc, IsIso.hom_inv_id,Category.comp_id]
      rfl
    intro A _ _ _ x hx b
    simp only [Space.comp_app,pasture_app] at hx ⊢
    apply h _ _ _ hx
    simp only [← Space.comp_app (inv e), IsIso.inv_hom_id,id_app]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Savanna
