module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Pose.Play
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Quay
import OAI.NumberTheory.Langlands.LatticeModifications.Columns.ColumnsStep
import OAI.NumberTheory.Langlands.Nested
import OAI.NumberTheory.Langlands.LatticeModifications.TagsColumns

/-!
# Cast layouts over a leg

A tuple of flags is read geometrically as lattices.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile

set_option autoImplicit false

open Mosaic Function Polygon Module Auditorium

variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
  {A B R : Type} [CommRing A] [CommRing B] [CommRing R] [Algebra A R]
  (inj : Injective (algebraMap A R)) (π : A →+* B)

/-- Identify standard coordinates with tag reduction of the standard lattice. -/
def proscenium (n : ℕ) : (Fin n → B) ≃ₗ[B] Change π (shore A R n) :=
  (rowBC π).compare ((isBC_toChange π _).comp
    (IsBC.equiv (Columns.coords inj rfl).symm))

lemma proscenium_row (x : Fin n → A) :
    proscenium inj π n (row π x) =
      toChange π _ ((Columns.coords inj rfl).symm x) :=
  IsBC.compare_apply ..

def Cast.block (x : P.Cast a B) : a.Flags π (fun _ => shore A R n) :=
  fun b => FlagPoint.map (IsBC.equiv (proscenium inj π n)) (x.1 b)

def Cast.aux (x : P.Cast a B) (i : P.Aux) :
    QuotientPoint B (Change π (shore A R (P.dim i + 1))) 1 :=
  QuotientPoint.map (IsBC.equiv (proscenium inj π _)) (x.2 i)

abbrev BoxView (P : Profile n E) (A R : Type) [CommRing A] [CommRing R] [Algebra A R] :=
  (Placements P.word (Submodule A (Fin n → R))) ×
  (∀ i : P.Aux, Submodule A (Fin (P.dim i + 1) → R))

variable {z : A} (h : Inverts z (Fin n → R))

structure Layout (V : P.BoxView A R) (x : P.Cast a B) : Prop where
  block : Assembled h (Cast.block inj π x) V.1
  aux (i : P.Aux) : V.2 i = modify (Cast.aux inj π x i)

variable {inj π h} {V W : P.BoxView A R} {x y : P.Cast a B}

lemma Layout.eq_view (hv : Layout inj π h V x) (hw : Layout inj π h W x) : V = W :=
  Prod.ext (hv.block.unique hw.block)
    (funext fun i => (hv.aux i).trans (hw.aux i).symm)

private lemma span_inj {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module B M] [Module B N]
    (e : M ≃ₗ[B] N) : Injective (spanMap e.toLinearMap) := by
  intro U T h
  rw [spanMap_eq_map, spanMap_eq_map] at h
  exact Submodule.map_injective_of_injective e.injective h

lemma Layout.eq_cast (H : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Leg z π) (hx : Layout inj π h V x)
    (hy : Layout inj π h V y) : x = y := by
  apply Cast.ext
  · have e := assemble_injective H h
      ((hx.block.eq_assemble H).symm.trans (hy.block.eq_assemble H))
    intro b v
    apply span_inj (proscenium inj π n)
    change (Cast.block inj π x b).F v = (Cast.block inj π y b).F v
    rw [e]
  · intro i
    apply span_inj (proscenium inj π _)
    change (Cast.aux inj π x i).kernel = (Cast.aux inj π y i).kernel
    rw [← stepKernel_modify _ H, ← stepKernel_modify _ H, ← hx.aux, ← hy.aux]

def Pose.view (l : a.Levels) (t : Rˣ) (p : P.Pose a A) : P.BoxView A R :=
  (quay A (a.face l (a.sendBases (algebraMap A R) p.1) t),
   fun i => Columns.span A (send (algebraMap A R) (p.2 i) * (P.step (.inr i)).diag t ()))

namespace Auditorium

variable (inj π)

def line (g : Mat n A) : Basis (Fin n) A (shore A R n) :=
  (staff g).map (Columns.coords inj rfl).symm

lemma line_apply (g : Mat n A) (j) :
    (line inj g j : Fin n → R) = (send (algebraMap A R) g).val.col j := by
  rw [line, Basis.map_apply, Columns.coords_symm, Columns.build_apply, staff_apply]
  rw [Units.val_one, Matrix.one_mulVec]
  rfl

lemma line_red (g : Mat n A) (j) :
    proscenium inj π n (staff (send π g) j) =
      (isBC_toChange π _).basis (line inj g) j := by
  rw [← staff_send, proscenium_row, line, IsBC.basis_apply, Basis.map_apply]

lemma block_cast (l : a.Levels) (p : P.Pose a A) (b : a.Block) :
    Cast.block inj π (Pose.cast l (Pose.map π p)) b =
      FlagPoint.split ((isBC_toChange π _).basis (line inj (p.1 b))) (l b) :=
  FlagPoint.map_split _ _ (IsBC.equiv _) _ (line_red inj π (p.1 b))

lemma aux_cast (l : a.Levels) (p : P.Pose a A) (i : P.Aux) :
    Cast.aux inj π (Pose.cast l (Pose.map π p)) i =
      wing ((isBC_toChange π _).basis (line inj (p.2 i))) :=
  map_wing (IsBC.equiv _) _ _ (line_red inj π (p.2 i))

variable {t : Rˣ}

private lemma keel (e : algebraMap A R z = t) (g : Mat n A) (d : Fin n → ℤ) :
    Columns.span A (send (algebraMap A R) g * dial t d) =
      (Inverts.of_unit e).diagSpan (fun j => (line inj g j : Fin n → R)) d := by
  rw [Columns.span_eq, Inverts.diagSpan]
  congr 2
  ext j : 1
  rw [Inverts.vec_of_unit _ e, line_apply]
  ext i
  simp [dial, mul_comm]

variable {π}

private lemma view_block (H : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Leg z π) (e : algebraMap A R z = t)
    (l : a.Levels) (p : P.Pose a A) :
    Assembled (Inverts.of_unit e) (Cast.block inj π (Pose.cast l (Pose.map π p)))
      (Pose.view l t p).1 := by
  obtain ⟨X, hb⟩ := exists_assemble H (Inverts.of_unit e)
    (Cast.block inj π (Pose.cast l (Pose.map π p)))
  suffices X = (Pose.view l t p).1 by rwa [← this]
  refine funext fun v => funext fun i => ?_
  change X v i = quay A _ v i
  revert i v
  rw [forall_comm]
  refine a.vertex_cases ?_ ?_
  · intro i v h
    rw [hb.boundary _ _ h, (a.boundaries_face l e _ _ _ h)]
  · intro s hs v
    let b : a.Block := ⟨s, hs⟩
    refine (hb.split_block a H _ b _ _ (block_cast inj π l p b) v).trans ?_
    change _ = Columns.span A (a.face l _ _ (b.val.vertex v) b.val.factor)
    rw [a.face_vertex _ _ _ _ _ (a.exponents_ruler l)]
    change _ = Columns.span A (send _ (p.1 b) * _ * (send _ (p.1 b))⁻¹)
    rw [← map_inv]
    refine Eq.trans ?_ (Columns.span_mul_map ..).symm
    rw [keel inj e]
    refine congrArg _ (funext fun j => ?_)
    have e1 := a.vertex_exp l (a.exponents_ruler l) b v j
    rw [a.boundary_exp _ (a.exponents_ruler l) _ _ (a.boundary_start b.2)] at e1
    exact e1.symm

private lemma kernel_same {M : Type} [AddCommGroup M] [Module B M] {r : ℕ}
    (u v : QuotientPoint B M r) (hle : u.kernel ≤ v.kernel) : u = v := by
  apply QuotientPoint.ext
  apply le_antisymm hle
  have hh := u.hasRank.subquot v.hasRank hle
  rw [Nat.sub_self] at hh
  have := hh.subsingleton
  intro x hx
  let y : v.kernel := ⟨x, hx⟩
  change y ∈ u.kernel.comap v.kernel.subtype
  exact (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim ..)

private lemma view_diag (H : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Leg z π) (g : Mat (n+1) A) (d : Mat (n+1) R)
    (hd : d.val = Matrix.diagonal (fun i => if i = 0 then algebraMap A R z else 1)) :
    Columns.span A (send (algebraMap A R) g * d) =
      modify (wing ((isBC_toChange π _).basis (line inj g))) := by
  let k := send (algebraMap A R) g
  have hm : IsModification z π 1 (shore A R (n+1)) (Columns.span A (k*d)) := by
    have hs : Columns.span A k = shore A R (n+1) := by
      rw [← one_mul k]
      exact Columns.span_mul_map ..
    rw [← hs]
    have hu := Columns.diag_modification inj H k (· = 0) d hd
    simpa only [show Nat.card {i : Fin (n+1) // i = 0} = 1 by simp] using hu
  suffices wing ((isBC_toChange π _).basis (line inj g)) = hm.point by
    rw [this, hm.modify_point H]
  apply kernel_same
  apply Submodule.span_le.mpr
  rintro _ ⟨j, hj : j ≠ 0, rfl⟩
  rw [IsBC.basis_apply]
  apply change_mem_stepKernel
  rw [line_apply]
  have : (k*d).val.col j = k.val.col j := by
    rw [Units.val_mul, hd]
    ext
    simp [hj]
  change k.val.col _ ∈ _
  rw [← this]
  exact Columns.col_mem ..

end Auditorium

variable (inj)

/-- Reading the flags in a view. Block calculation follows
`Mosaic.Quay`'s calculation of a preimage. -/
lemma Pose.layout_view {t : Rˣ} (H : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Leg z π) (e : algebraMap A R z = t)
    (l : a.Levels) (p : P.Pose a A) :
    Layout inj π (Inverts.of_unit e) (Pose.view l t p) (Pose.cast l (Pose.map π p)) := by
  refine ⟨view_block inj H e l p, ?_⟩
  intro i
  rw [aux_cast]
  refine view_diag inj H (p.2 i) _ ?_
  refine ((P.step (.inr i)).matrix_diag t ()).trans ?_
  congr 1
  funext j
  change (if () = () ∧ j.val < 1 then t.val else 1) = _
  simp [e]

include inj in
lemma Pose.play_eq {t : Rˣ} (H : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Leg z π) (e : algebraMap A R z = t)
    (D : Tags P A R) (hz : ∀ i, D.z i = t)
    {l l' : a.Levels} {p q : P.Pose a A}
    (he : Pose.cast l (Pose.map π p) = Pose.cast l' (Pose.map π q)) :
    (Pose.play l D t hz p).string = (Pose.play l' D t hz q).string := by
  have hp := Pose.layout_view inj H e l p
  rw [he] at hp
  have hv := hp.eq_view (Pose.layout_view inj H e l' q)
  apply Tags.String.ext
  · funext v
    rw [Pose.play_lat, Pose.play_lat]
    apply Coset.sub_injective inj
    change (Pose.view l t p).1 v = (Pose.view l' t q).1 v
    rw [hv]
  · funext i
    rw [Pose.play_aux, Pose.play_aux]
    apply Coset.sub_injective inj
    funext _
    change (Pose.view l t p).2 i = (Pose.view l' t q).2 i
    rw [hv]
