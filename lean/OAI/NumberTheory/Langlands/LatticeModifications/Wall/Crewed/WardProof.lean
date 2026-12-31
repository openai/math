module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ward
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BaseAir
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Umber
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Hoe
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside

/-!
# All model lines vertical; equivariance in the normal case
-/

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}


namespace Crewed

private lemma frame {G : Ground} (X : Job G)
    {B : CommAlgCat.{0} G.k} (g : Nontrivial B → IsDomain B ∧ IsGCDMonoid B)
    (u : X.space B)
    (h : ∀ {A} (x : X.space A), IsUnit (X.param.val x) →
      ∃! φ, X.space.map φ u = x)
    (L : QC.Line X.space) : ∃ V : VLine X.param, V.line.val = L := by
  obtain ⟨t⟩ := gcdFrame L u g
  choose f e using fun {A} x hx => (h (A := A) x hx).exists
  refine ⟨⟨stillLine L, (fun x hx => t.map (f x hx) (e x hx)),?_,?_⟩,rfl⟩
  · intro A C x y φ z hx hy
    have w : f x hx ≫ φ = f y hy :=
      (h y hy).unique (by rw [Space.map_comp,e,z]) (e y hy)
    change L.sheaf.map φ z (t.map (f x hx) _).vec = (t.map (f y hy) _).vec
    rw [← QC.Line.Frame.vec_map, QC.Line.Frame.map_map]
    simp only [w]
  · rintro _ _ _ _ ⟨rfl,rfl⟩ _ _; rfl

private lemma raw {G : Ground} {X Y : Job G} (g : GCDAffine Y.space)
    (f : X.space ⟶ Y.space) (e : ∀ {A} (x : X.space A), Y.param.val (f.app x) = X.param.val x)
    (h : IsoAbove f Y.nz) (L : QC.Line X.space) :
    ∃ V : VLine X.param, V.line.val = L := by
  have nz {A} (y : Y.space A) (hy : IsUnit (Y.param.val y)) (p) : point y p ∈ Y.nz :=
    fun r => p.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ ((Y.param.point_zeroSet _ _).mp r) hy)
  obtain ⟨B,g,⟨i⟩⟩ := g
  let t := Y.param.val (i.hom.app (𝟙 _))
  have coord {A} (a : B ⟶ A) : a t = Y.param.val (i.hom.app a) := by
    erw [Y.param.map,← i.hom.naturality]
    change Y.param.val (i.hom.app (𝟙 _ ≫ a)) = _
    rw [Category.id_comp]
  let u := toAway t
  obtain ⟨v,w⟩ := (h (i.hom.app u) (nz _ (by rw [← coord]; exact isUnit_toAway t))).exists
  refine frame X ?_ v ?_ L
  · intro _
    obtain ⟨_,_⟩ := g (RingHom.domain_nontrivial u.hom.toRingHom)
    exact OpenGCD.preserve (openImm_toAway _)
  intro A x hx
  have nx := nz (f.app x) (by rw [e]; exact hx)
  let a : B ⟶ A := i.inv.app (f.app x)
  have r : i.hom.app a = f.app x := by simp [a]
  obtain ⟨φ,d⟩ := exists_liftAway t a (by rw [coord,r,e]; exact hx)
  have m (b : AwayAlg t ⟶ A) : f.app (X.space.map b v) = i.hom.app (u ≫ b) := by
    erw [f.naturality,w,← i.hom.naturality]
    rfl
  refine ⟨φ,(h.unique_app nx (by rw [m,d,r])).symm,?_⟩
  intro b hb
  apply (cancel_epi u).mp
  rw [d]
  exact app_injective i.hom (by rw [r,← m,hb])

variable {M : Model O T}

/-- Every model line is representable by a vertical line (unsymmetrized).
No normality needed. -/
public lemma vertical_bare (m : M.Valid) (L : QC.Line M.space) :
    ∃ V : VLine M.farm.job.param, V.line.val = L := by
  let X : Job R.toGround := ⟨_,𝟙 _⟩
  let Y : Job R.toGround := ⟨R.line ×ₛ S.atlas O.level, prod.fst⟩
  refine raw (X := M.farm.job) (Y := Y) (total_gcd S _) (M.map ≫ O.forget) (fun _ => rfl) ?_ L
  have ye : Y.nz = ptMap Y.t ⁻¹' R.generic := by
    rw [R.generic_eq]
    exact (Job.Lift.nz (X := X) ⟨_,Y.t⟩)
  rw [ye]
  refine IsoAbove.comp ?_ m.layer.iso
  have p : ptMap Y.t ∘ ptMap O.forget = ptMap O.t :=
    funext fun x => (ptMap_comp O.forget Y.t x).symm
  rw [← Set.preimage_comp,p]
  exact m.iso

variable [ClimateAPI S] [LandAPI S] [ChartedAPI R.k]

public lemma proveWardLaw : WardLaw S where
  vertical {O T M} m n L := by
    have c := Model.climate (M := M)
      ⟨m.charted,n,(M.generic_job ▸ m.dense : Dense M.jobLift.job.nz)⟩ m.layer
    obtain ⟨U,rfl⟩ := vertical_bare m L
    obtain ⟨V,e,-⟩ := c.vertical U
    exact ⟨_,e⟩

end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
