module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots.Display
import OAI.NumberTheory.Langlands.LatticeModifications.Drop.Correction
import OAI.NumberTheory.Langlands.AG.SpaceScheme
import OAI.NumberTheory.Langlands.LatticeModifications.Drop.Membership
import OAI.NumberTheory.Langlands.AG.PerfectionLocal
import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-!
# Local displays
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots

open AG Function
variable {p : ℕ} [Fact p.Prime]
variable {n : ℕ}
variable {d : ℕ}
variable {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
open _root_.CategoryTheory Space _root_.OAI.NumberTheory.Langlands.Witt Witness
local notation "CC" => CommAlgCat.of k
variable {X Y : Space k}
variable {A : CommAlgCat.{0} k}
open ProjSpace QC
local notation "I" => Index n d
local notation "P" => ProjSpace X I
local notation "O" => O1 X I
local notation "o" => (none : Index n d)
local notation "U" => ProjSpace.Chart X o
local notation "j₀" => chart X o
variable {F : Family p n d X Y} {s : Seed p n d k}
variable {S : Set (ProjSpace X (Index n d)).Pt}
variable {a : Spec A ⟶ X}
open TopologicalSpace
variable [Witness.API p] [RootProjective k] [IsAlgClosed k]

lemma sprout (hs : Screen F s S) (ha : ∀ x, ptMap a x ∈ clearSky s S)
    [PerfectRing A p] [NoetherianSpace (PrimeSpectrum A)]
    (r : A ⟶ CC k) (y₀ : Y (CC k)) (e₀ : F.f.app y₀ = a.app r)
    (v : Witness.Vec p n k) (hv : In (seen F y₀) v) :
    ∃ u : Witness.Vec p n A, go r.hom.toRingHom u = v ∧
      ∀ {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
        [IsAlgClosed K] (t : A ⟶ CC K) (y : Y (CC K)), F.f.app y = a.app t →
        In (seen F y) (go t.hom.toRingHom u) := by
  obtain ⟨B, _, i, b, h, rf⟩ := panels hs ha
  obtain ⟨r',rfl⟩ := h.extend hs ha r y₀ e₀
  let := i.hom.toRingHom.toAlgebra
  have z : Display F _ _ := h.display hs ha
  have sr : Surjective (i ≫ r') := fun x => ⟨_,(i ≫ r').hom.commutes x⟩
  obtain ⟨u,eu,w,ew⟩ := descent rf z.form r'.hom.toRingHom sr v (((z r' y₀ e₀).mem _).mp hv)
  refine ⟨u,eu,?_⟩
  intro K _ _ _ _ _ t y e
  obtain ⟨t',rfl⟩ := h.extend hs ha t y e
  apply ((z t' y e).mem _).mpr
  exact ⟨_, (go_mulVec t'.hom.toRingHom _ w).symm.trans (congrArg _ ew)⟩

variable (F)
variable [IsScheme X] [PerfectLocal p X] [NoetherianSpace X.Pt]

lemma dawn (y : Y (CC k)) :
    ∃ (A : CommAlgCat.{0} k) (_ : PerfectRing A p)
      (a : Spec A ⟶ X) (M : Mat p n A),
      Display F a M ∧ OpenImm a ∧ point (F.f.app y) ⊥ ∈ Set.range (ptMap a) := by
  have : IsPerfect p X := PerfectLocal.isPerfect p
  obtain ⟨s,t⟩ := exists_sun F y
  obtain ⟨S,hs⟩ := screen F s
  obtain ⟨A,x,hx,hp,hc⟩ := IsScheme.exists_chart_subset (open_clear hs) (t.clear hs)
  rw [← range_ptMap_ofPoint] at hp hc
  let a := ofPoint x
  have op : OpenImm a := hx
  have ha : ∀ q, ptMap a q ∈ clearSky s S := fun q => hc ⟨q,rfl⟩
  have := (isPerfect_spec p _).mp (op.isPerfect p)
  have := (op.pt.comp (ptSpec A).symm.isOpenEmbedding).isInducing.noetherianSpace
  obtain ⟨r,e⟩ := op.exists_lift_point (F.f.app y) fun q => (Subsingleton.elim ⊥ q) ▸ hp
  choose u eu hu using fun i => sprout hs ha r y e.symm _ (t.basis.cols i)
  let M := Matrix.of fun i j => u j i
  have mr : mm (show A ⟶ CC k from r).hom.toRingHom M = s.E := by
    apply Matrix.ext
    exact fun i j => congrFun (eu j) i
  let c := M.det.coeff d
  let b := Spec.map (toAway c) ≫ a
  have ob : OpenImm b := (openImm_toAway _).comp op
  refine ⟨_, (isPerfect_spec p _).mp (ob.isPerfect p), b, mm (toAway c).hom.toRingHom M,
    ?_, ob, ?_⟩
  · intro K _ _ _ _ _ φ z ez
    refine shows_of_coeff ?_ (F.box.colength K _) fun i => hu i (toAway c ≫ φ) z ez
    rw [coeff_mm, coeff_mm]
    exact ((isUnit_toAway c).map φ.hom).ne_zero
  · have nz := (t.basis.coeff (F.box.colength k _)).2
    rw [← mr,coeff_mm] at nz
    obtain ⟨r',er⟩ := exists_liftAway c r (isUnit_iff_ne_zero.mpr nz)
    refine ⟨point (X := Spec _) r' ⊥, ?_⟩
    erw [ptMap_point, ← e, ← er]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots
