module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Force
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.StillSec
public import OAI.NumberTheory.Langlands.AG.ProperDescent
public import OAI.NumberTheory.Langlands.AG.Space.PointValues
public import OAI.NumberTheory.Langlands.RelativeLocal
public import OAI.NumberTheory.Langlands.AG.QC.HomObj
import OAI.NumberTheory.Langlands.AG.BundTensor
import Mathlib.LinearAlgebra.Dual.Lemmas
import OAI.NumberTheory.Langlands.IsBC.AlgebraBasic
public import OAI.NumberTheory.Langlands.AG.QC.DenseTest
public import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Proper still descent
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space _root_.CategoryTheory

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
  {A B : CommAlgCat.{0} k}

variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {I : Type} {Z : I → Space k} {f : ∀ i, Z i ⟶ X}

open QC

variable {g : Y ⟶ X}

variable (p) in
structure Quiet (g : Y ⟶ X) : Prop where
  uc : UniversallyClosed g
  onto (K : Type) [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p] :
    Function.Surjective (g.app (A := CommAlgCat.of k K))
  quiet (K : Type) [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p] :
    ∃ I : Interval (k := k) K, Still I g

namespace Quiet

open Langlands

variable (q : Quiet p g)
include q

omit [PerfectRing k p] in
lemma surj : Function.Surjective (ptMap g) := by
  intro t
  obtain ⟨K,_,_,_,_,x,rfl⟩ := pointPerfect p t
  obtain ⟨y,rfl⟩ := q.onto K x
  exact ⟨_,ptMap_point ..⟩

omit q in
private lemma field_inj {R S : Type} [Field R] [CommRing S] [Nontrivial S]
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {σ : R →+* S} {f : M →ₛₗ[σ] N} (h : IsBC f) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).mpr (fun x hx =>
    (Module.forall_dual_apply_eq_zero_iff R x).mp (fun l => σ.injective ?_))
  let g : M →ₛₗ[σ] S := {
    toFun x := σ (l x)
    map_add' _ _ := by simp
    map_smul' _ _ := by simp [smul_eq_mul]
  }
  change g x = σ 0
  rw [← h.lift_apply g,hx,map_zero,map_zero]

omit [PerfectRing k p] in
private lemma sec_match {M : QC X} (s : (sub g M).Sec)
    (L : CommAlgCat.{0} k) (h : IsField L)
    (x y : Y L) (e : g.app x = g.app y) :
    M.move e (s.eval x) = s.eval y := by
  let := h.toField
  obtain ⟨K,_,_,_,_,φ,_⟩ := residuePerfect p (⊥ : PrimeSpectrum L)
  have e' : g.app (Y.map φ x) = g.app (Y.map φ y) := by rw [g.naturality,g.naturality,e]
  apply field_inj (M.isBC φ (g.naturality φ y).symm)
  obtain ⟨_,st⟩ := q.quiet K
  have z := st.section_eq s _ _ e'
  rw [← s.naturality φ (x := x) rfl, ← s.naturality φ (x := y) rfl] at z
  change M.map φ _ (M.move e _) = _
  erw [map_move]
  change M.move _ (M.map φ (g.naturality φ x).symm _) = _ at z
  erw [move_map] at z
  exact z

omit q in
private def packed {M : Bund X} {N : QC X} (u : M.obj ⟶ N) : (homObj M N).Sec where
  eval x := u.appL x
  naturality {A B x y} φ h := by
    apply (M.obj.isBC φ h).ext
    intro t
    exact (happ_map (E := M) (N := N) φ h (u.appL x) t).trans (u.naturality φ h t).symm

omit q in
private def unpack {M : Bund X} {N : QC X} (s : (homObj M N).Sec) : M.obj ⟶ N where
  app x := happ (s.eval x)
  app_add _ := happ_add _
  app_smul _ _ _ := happ_smul ..
  naturality φ h t := by rw [← s.naturality φ h,happ_map]

lemma all [ProperDescent k] [PerfectLocal p X] [PerfectLocal p Y]
    {M N : QC X} (m : M.IsBundle) (n : N.IsBundle) :
    Function.Bijective ((QC.pull g).map (X := M) (Y := N)) := by
  have hx := PerfectLocal.perfectPresentation p X
  constructor
  · intro u v e
    apply hom_ext_dense hx.reduced n
    intro t
    apply subset_closure
    obtain ⟨K,_,_,_,_,x,rfl⟩ := pointPerfect p t
    obtain ⟨y,rfl⟩ := q.onto K x
    exact ⟨_,g.app y,⊥,rfl,fun w => congrArg (fun a : sub g M ⟶ sub g N => a.app y w) e⟩
  · intro u
    let b : Bund X := ⟨M,m⟩
    let s : (sub g (homObj b N)).Sec := packed (M := (Bund.pull g).obj b) u
    obtain ⟨t,e⟩ := ProperDescent.sec hx q.uc q.surj
      (PerfectLocal.perfectPresentation p Y).reduced (n.homObj b) s (q.sec_match s)
    exact ⟨unpack t, congrArg (fun a : (sub g (homObj b N)).Sec =>
      unpack (M := (Bund.pull g).obj b) (N := sub g N) a) e⟩

omit [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] in
lemma base {X' Y' : Space k} {a : Y' ⟶ Y} {b : X' ⟶ X} {g' : Y' ⟶ X'}
    (sq : IsPullback a g' g b) : Quiet p g' where
  uc := q.uc.base sq
  onto K _ _ _ _ x := by
    obtain ⟨y,e⟩ := q.onto K (b.app x)
    obtain ⟨z,-,ez⟩ := sq.exists_app y x e
    exact ⟨z,ez⟩
  quiet K _ _ _ _ := by
    obtain ⟨I,h⟩ := q.quiet K
    exact ⟨I,h.pull sq⟩

lemma force [ProperDescent k] [PerfectLocal p X] [PerfectLocal p Y] :
    Force p (fun _ : Unit => g) := by
  intro X' _ b Y' g' a sq M N m n
  have : PerfectLocal p (Y' ()) := PerfectLocal.of_iso p
    ((pb.isPullback g b).isoIsPullback _ _ (sq ()))
  have h := (q.base (sq ())).all m n
  refine ⟨fun _ _ e => h.1 (congrFun e ()),fun u => ?_⟩
  obtain ⟨v,e⟩ := h.2 (u ())
  exact ⟨v,funext (fun | () => e)⟩

end Quiet

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
