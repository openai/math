module

public import OAI.NumberTheory.Langlands.Reel.Chorus.ChorusSource
public import OAI.NumberTheory.Langlands.Reel.Water
import OAI.NumberTheory.Langlands.Baire
import OAI.NumberTheory.Langlands.GeoDescent
import OAI.NumberTheory.Langlands.FRepMatrix

/-!
# Descending the stage
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel

open RepresentationTheory.Langlands
open _root_.Filter Module Set

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {D : Hub} {I J : Type}

lemma Port.int_embedding (j : Port D ι) : Topology.IsEmbedding j.int :=
  j.isometry.isEmbedding.comp Topology.IsEmbedding.subtypeVal

lemma Port.into (j : Port D ι) {x} (h : ‖x‖ ≤ 1) (r : x ∈ range j.loc) :
    x ∈ range j.int := by
  obtain ⟨y,rfl⟩ := r
  have m := j.isometry.dist_eq y 0
  rw [map_zero,dist_zero_right,dist_zero_right] at m
  exact ⟨⟨y,m.ge.trans h⟩,rfl⟩

variable (w : Water ι)

lemma Water.array [Finite I] [Finite J] {M : Matrix I J (QpBar ℓ)} (b : UnitBox M) :
    ∀ᶠ u in w.flow, ∃ N : Matrix I J (integers u.1.K), N.map u.2.int = M := by
  have t : ∀ᶠ u in w.flow, ∀ i j, M i j ∈ range u.2.int :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (w.loc _).mono fun u => u.2.into (b i j)
  filter_upwards [t] with u h
  choose n e using h
  exact ⟨Matrix.of n,Matrix.ext e⟩


lemma Water.rep {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [Fintype I] [DecidableEq I] {X : FRep (QpBar ℓ) G}
    (c : X.IsContinuous) (x : Basis I (QpBar ℓ) X)
    (b : ∀ g, UnitBox (X.toMatrix x g)) :
    ∀ᶠ u in w.flow, ∃ M : MatRep (integers u.1.K) G I,
      M.map u.2.int = X.toMatrix x := by
  obtain ⟨L,fd,r⟩ := c.exists_finite_matrix ℚ_[ℓ] x
  obtain ⟨y,_,hy⟩ := QpBar.exists_adjoin_of_dense L dense_univ
  have c' : Continuous (X.toMatrix x) := by
    refine continuous_matrix fun i j => ?_
    simp_rw [FRep.toMatrix_apply,LinearMap.toMatrix_apply]
    exact c (x j) (x.coord i)
  filter_upwards [w.loc y] with u mem
  obtain ⟨M,_,e⟩ := descend_matrix u.2.int u.2.int_embedding (X.toMatrix x) c'
    (fun g i j => u.2.into (b g i j)
      (QpBar.adjoin_subset_range u.2.isometry mem (hy (r g i j))))
  exact ⟨M,MonoidHom.ext fun g => (e g).symm⟩

variable [PeriodRings] {F : Type} [Field F] [NumberField F] {n m : ℕ}

def Captured [Fintype I] [DecidableEq I] (j : Port D ι)
    (M : MatRep (integers D.K) (AbsGal F) I) : Prop :=
  (M.map j.int).rep.Geometric

namespace Stage

variable (b : Stage (integers D.K) (AbsGal F) n m)

structure Meets (j : Port D ι) (X : FRep (QpBar ℓ) (AbsGal F)) : Prop where
  valid : b.Valid
  inkV : Captured j b.V
  inkR : Captured j b.R
  model : ∃ x : Basis (Fin n) (QpBar ℓ) X, b.V.map j.int = X.toMatrix x

end Stage

variable [GeoAPI] {X : FRep (QpBar ℓ) (AbsGal F)}

lemma Captured.of_matrix [Fintype I] [DecidableEq I] {j : Port D ι}
    {M : MatRep (integers D.K) (AbsGal F) I} {x : Basis I (QpBar ℓ) X}
    (e : M.map j.int = X.toMatrix x) (h : X.Geometric) : Captured j M := by
  unfold Captured
  rw [e]
  exact (FRep.iso_ofMatrix _ _).geometric_iff.mp h

namespace Chorus

theorem hub (c : Fin m → X.Z1) (h : X.Geometric)
    (ex : ∀ i, (c i).extension.Geometric)
    (x : Basis (Fin n) (QpBar ℓ) X)
    (y : Basis (HiddenDim n m) (QpBar ℓ) (Column X m))
    (b : (stage c x y).Box) :
    ∀ᶠ u in w.flow, ∃ a : Stage (integers u.1.K) (AbsGal F) n m,
      Stage.Maps u.2.int a (stage c x y) ∧ a.Meets u.2 X := by
  have g := geometric c h ex
  filter_upwards [w.rep h.isContinuous x b.V, w.rep g.isContinuous y b.R,
    w.array b.P, w.array b.J, w.array b.T] with u v r p j t
  obtain ⟨V,v⟩ := v
  obtain ⟨R,r⟩ := r
  obtain ⟨P,p⟩ := p
  obtain ⟨J,j⟩ := j
  obtain ⟨T,t⟩ := t
  have z : Stage.Maps u.2.int ⟨V,R,P,J,T⟩ (stage c x y) :=
    ⟨DFunLike.congr_fun v,DFunLike.congr_fun r,p,j,t⟩
  exact ⟨_,z,z.valid u.2.int_injective (stage_valid ..),.of_matrix v h,
    .of_matrix r g,x,v⟩

end Chorus
end OAI.NumberTheory.Langlands.Reel
