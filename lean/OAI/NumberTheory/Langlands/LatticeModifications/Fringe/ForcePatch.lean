module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.StrokeAction
public import OAI.NumberTheory.Langlands.AG.Partition
public import OAI.NumberTheory.Langlands.AG.Cocycle
import OAI.NumberTheory.Langlands.AG.BundleDesc
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

/-!
# Descent on partitions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space _root_.CategoryTheory

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
  {A B : CommAlgCat.{0} k}

variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {I : Type} {Z : I → Space k} {f : ∀ i, Z i ⟶ X}

section

variable (part : OpenPartition f)

include part

private lemma indices [Nontrivial A] {i j} {x : Z i A} {y : Z j A}
    (e : (f i).app x = (f j).app y) : i = j :=
  part.uniq (x := point x (Classical.ofNonempty)) (y := point y (Classical.ofNonempty))
    (by rw [ptMap_point,ptMap_point,e])

private lemma fixed {i} {x y : Z i A} (e : (f i).app x = (f i).app y) : x = y :=
  (Space.mono_iff_injective _).mp (part.openImm i).mono _ e

lemma partition_whole : Whole f := by
  intro M N _ _
  have h := part.joint.fpqc
  refine ⟨fun _ _ e => h.qc_ext (congrFun e), fun g =>
    Exists.imp (fun _ e => funext e) (h.exists_qc_hom g ?_)⟩
  intro i j A y z e v
  cases subsingleton_or_nontrivial A
  · exact (Module.subsingleton A _).elim _ _
  · obtain rfl := indices part e
    obtain rfl := fixed part e
    rfl

variable (p) in
lemma partition_force : Force p f :=
  fun _ _ _ _ _ _ sq => partition_whole (part.base sq)

variable (M : ∀ i, QC (Z i))

open Classical in
private def onEqual {i j} (x : Z i A) (y : Z j A) (e : (f i).app x = (f j).app y) :
    (M i).obj x →ₗ[A] (M j).obj y :=
  if h : i = j then by
    subst j
    exact fixed part e ▸ LinearMap.id
  else 0

private lemma same {i} (x : Z i A) (v) : onEqual part M x x rfl v = v := by
  rw [onEqual,dite_eq_left rfl]
  rfl

private def patches : QC.Cocycle f M where
  tr := onEqual part M
  refl := same part M
  trans {i j l A} y z t e g _ := by
    cases subsingleton_or_nontrivial A
    · exact (Module.subsingleton A _).elim _ _
    · obtain rfl := indices part e
      obtain rfl := indices part g
      obtain rfl := fixed part e
      obtain rfl := fixed part g
      rw [same _ _ y]
  naturality {i j A B y z} φ e v := by
    cases subsingleton_or_nontrivial B
    · exact (Module.subsingleton B _).elim _ _
    · have : Nontrivial A := φ.hom.toRingHom.domain_nontrivial
      obtain rfl := indices part e
      obtain rfl := fixed part e
      rw [same,same]

lemma partition_pic (c : ∀ i, Pic (Z i)) :
    ∃ a, ∀ i, Pic.pull (f i) a = c i := by
  choose l e using fun i => pclass (c i)
  obtain ⟨N,iso,_⟩ := (patches part (fun i => (l i).sheaf)).exists_glue part.joint.fpqc
  have r : N.IsLine := FpqcJoint.hasRank part.joint.fpqc
    fun i _ x => ((l i).isLine x).equiv (QC.appEquiv (iso i).symm x)
  exact ⟨QC.Line.cls ⟨N,r⟩, fun i => by rw [← e]; exact QC.Line.cls_eq (iso i)⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
