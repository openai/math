module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Fiber
public import OAI.NumberTheory.Langlands.AG.AmpleAPI

import OAI.NumberTheory.Langlands.AG.SpaceScheme
import OAI.NumberTheory.Langlands.AG.PointEq
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! The stellar test via ampleness. Assembly. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait

open AG Space _root_.CategoryTheory

section

variable {k : Type} [Field k] {X Y : Space k}

private lemma lift_field [IsScheme X]
    {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L]
    (φ : CommAlgCat.of k K ⟶ CommAlgCat.of k L) :
    Function.Injective (X.map φ) := by
  intro x y e
  obtain ⟨A,t,h,q,r⟩ := IsScheme.exists_chart (point x ⊥)
  have a : point x ⊥ = point y ⊥ := by
    have v := congrArg (fun z => point z ⊥) e
    simpa only [point_map, show primeMap φ ⊥ = ⊥ from Subsingleton.elim ..] using v
  obtain ⟨f,rfl⟩ := h.factor x (Set.range_subset_iff.mpr (fun _ =>
    ⟨q,r.trans (congrArg _ (Subsingleton.elim ..))⟩))
  obtain ⟨g,rfl⟩ := h.factor y (Set.range_subset_iff.mpr (fun _ =>
    ⟨q,(r.trans a).trans (congrArg _ (Subsingleton.elim ..))⟩))
  rw [← X.map_comp, ← X.map_comp] at e
  have b : f ≫ φ = g ≫ φ := h.map_injective e
  have i : f = g := by
    ext z
    apply φ.hom.injective
    exact congrArg (fun f => f z) b
  rw [i]

private lemma avoid [QcSepScheme X] {K : Type} [Field K] [Algebra k K]
    (x : X (CommAlgCat.of k K)) (y : X (baseAlg k))
    (n : x ≠ X.map (fromBase _) y) :
    ∃ U, IsOpen U ∧ point x ⊥ ∈ U ∧ point y ⊥ ∉ U := by
  have h : ClosedImm (ofPoint y) := by
    refine ClosedImm.of_comp ?_ QcSepScheme.separated
    rw [show ofPoint y ≫ X.toPt = (ptIso k).inv from Subsingleton.elim ..]
    exact .of_isIso _
  refine ⟨_,h.pt.isClosed_range.isOpen_compl,?_,?_⟩
  · rw [range_ptMap_ofPoint]
    rintro ⟨_,e⟩
    obtain ⟨L,_,_,φ,ψ,-,-,i⟩ := (point_eq_iff_field ..).mp e
    apply n
    apply lift_field ψ
    rw [← X.map_comp, ← fromBase_unique (fromBase _ ≫ ψ), fromBase_unique φ, i]
  · rw [range_ptMap_ofPoint]
    exact fun j => j ⟨⊥,rfl⟩

lemma discrete_shade [AmpleAPI] {L : ELine (GD.discrete X)} (h : Ample L.val)
    {U : Set X.Pt} (o : IsOpen U) (p : X.Pt) (i : p ∈ U) :
    ∃ V, EPicR.Shade (EPicR.cls L) V ∧ p ∈ V ∧ V ⊆ U := by
  obtain ⟨n,s,d,a,b,_⟩ := h.basis o i
  lift n to ℕ using d.le
  refine ⟨_, (EPicR.shade_cls ..).mpr ⟨n,by omega,s,?_,rfl⟩,a,b⟩
  rintro _ _ _ _ ⟨rfl,rfl⟩
  exact EQC.act_id _ _

variable {G : GD X} {f : X ⟶ Y}

lemma Lit.stellar [AmpleAPI] [QcSepScheme Y] {F : G.Map (GD.discrete Y) f}
    {L : EPicR G} (h : Lit F L) (j : Honest G f) : G.Stellar L := by
  obtain ⟨n,d,M,a,r⟩ := h
  have cast {V} (v : EPicR.Shade (EPicR.cls M) V) : EPicR.Shade L (ptMap f ⁻¹' V) := by
    rw [← EPicR.Shade.nsmul_iff d, ← r]
    exact v.pull F
  constructor
  · intro x
    obtain ⟨_,v,i,_⟩ := discrete_shade a isOpen_univ (ptMap f x) trivial
    exact ⟨_,cast v,i⟩
  · intro K _ _ _ x y e
    obtain ⟨_,o,i,u⟩ := avoid (f.app x) (f.app y) (by
      rw [← f.naturality]
      exact fun b => e (j _ _ b).exists)
    obtain ⟨_,v,t,k⟩ := discrete_shade a o _ i
    refine ⟨_,cast v,?_,?_⟩
    · rw [Set.mem_preimage,ptMap_point]
      exact t
    · rw [Set.mem_preimage,ptMap_point]
      exact fun t => u (k t)

end

open Wall Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
variable {Y : Special O} {A B : R.Alg}

private lemma inverse_coeff {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {f : M →+ N} {g : N →+ M} (h : Function.LeftInverse g f) :
    Function.LeftInverse (RealCoeff.map g) (RealCoeff.map f) := by
  have e : (RealCoeff.map g).comp (RealCoeff.map f) = .id :=
    RealCoeff.ext (by simp [h _])
  exact LinearMap.congr_fun e

lemma bijective_coeff {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {f : M →+ N} (h : Function.Bijective f) :
    Function.Bijective (RealCoeff.map f) := by
  let e := AddEquiv.ofBijective f h
  let g := e.symm.toAddMonoidHom
  exact ⟨(inverse_coeff (g := g) e.left_inv).injective,
    Function.RightInverse.surjective (inverse_coeff (f := g) e.right_inv)⟩

lemma exhibit [S.DuneLaw] [ChartedAPI R.k] [TargetLocal (k := R.k) Separated] [AmpleAPI]
    (g : Gallery S) (v : Y.Valid)
    -- Discharged in Lamp via `AG.EQCDescent`.
    (desc : ∀ p : Scene Y D, Honest p.piece.gd p.hang →
      Function.Bijective (EPic.pull (relay p.piece.gd))) :
    Exhibit Y D := by
  have h (p : Scene Y D) := p.museum g v
  have i (p : Scene Y D) : Honest p.piece.gd p.hang := p.honest g v (h p)
  constructor
  · intro p
    have e := desc p (i p)
    exact ⟨h p,p.perfect,publish_zarSurj _,publish_edge _,i p,e,bijective_coeff e⟩
  · intro r s x a eclipse dense
    refine ⟨a,eclipse,dense.mono (fun d u => ?_)⟩
    let p : Scene Y D := ⟨r,s,a,d⟩
    have := (h p).qcSep
    exact Lit.stellar (F := relay p.piece.gd) u (i p)

end OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait
