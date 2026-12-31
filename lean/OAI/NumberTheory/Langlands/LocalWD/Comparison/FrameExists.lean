module

public import OAI.NumberTheory.Langlands.LocalWD.FrameOps
import OAI.NumberTheory.Langlands.WD.Dual

/-!
# Existence of comparison frames, closure properties
-/

public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LocalWD.Comparison

open Module

variable {k G W S : Type} [Field k] [CommRing S] [Algebra k S]

private theorem congr_mat {U V m : Type} [AddCommGroup U] [AddCommGroup V]
    [Module k U] [Module k V] [Fintype m] [DecidableEq m]
    (e : U ≃ₗ[k] V) (b : Basis m k U) {f : End k U} {g : End k V}
    (h : ∀ x, e (f x) = g (e x)) :
    mat S (b.map e) (b.map e) g = mat S b b f := by
  ext i j
  change algebraMap k S (LinearMap.toMatrix _ _ g i j) =
    algebraMap k S (LinearMap.toMatrix _ _ f i j)
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Basis.map_apply, ← h]
  simp

variable [CharZero k] [Group G] [Group W] [TopologicalSpace W] [WeilDegree W]
  (C : Comparison k G W S)

@[expose] def HasFrame (X : FRep k G) (D : WD k W) : Prop :=
  Nonempty (C.Frame X D)

namespace HasFrame

variable {C} {X X' : FRep k G} {D D' : WD k W}

theorem iso (h : C.HasFrame X D) (h' : C.HasFrame X D') : D.Iso D' := by
  obtain ⟨F⟩ := h
  obtain ⟨F'⟩ := h'
  exact F.iso F'

theorem congr (h : C.HasFrame X D) (hx : X.Iso X') (hd : D.Iso D') : C.HasFrame X' D' := by
  obtain ⟨F⟩ := h
  obtain ⟨e⟩ := hx
  obtain ⟨f⟩ := hd
  have he (g : G) (x : X) : e (X.ρ g x) = X'.ρ g (e x) :=
    DFunLike.congr_fun (e.toIntertwiningMap.isIntertwining' g) x
  exact ⟨{
    m := F.m
    n := F.n
    b := F.b.map e.toLinearEquiv
    c := F.c.map f.r.toLinearEquiv
    Y := F.Y
    inv := F.inv
    smooth := F.smooth.mono fun j hj => by rwa [congr_mat _ _ (he _)]
    weil := fun w => by
      rw [congr_mat _ _ (he _), congr_mat _ _ (f.intertwine _)]
      exact F.weil w
    mono := by rw [congr_mat _ _ f.map_N]; exact F.mono
  }⟩

theorem tensor (h : C.HasFrame X D) (h' : C.HasFrame X' D') :
    C.HasFrame (X.tensor X') (D.tensor D') := by
  obtain ⟨F⟩ := h
  obtain ⟨F'⟩ := h'
  exact ⟨F.tensor F'⟩

theorem dual (h : C.HasFrame X D) : C.HasFrame X.dual D.dual := by
  obtain ⟨F⟩ := h
  exact ⟨F.dual⟩

theorem linHom (h : C.HasFrame X D) (h' : C.HasFrame X' D') :
    C.HasFrame (X.linHom X') (D.linHom D') :=
  (h.dual.tensor h').congr (X.dual_tensor_hom X') (D.dual_tensor_hom D')

open Matrix

omit [CharZero k] in
private theorem prod_mat {U V m n : Type} [AddCommGroup U] [AddCommGroup V]
    [Module k U] [Module k V] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (b : Basis m k U) (c : Basis n k V) (f : End k U) (g : End k V) :
    mat S (b.prod c) (b.prod c) (f.prodMap g) = fromBlocks (mat S b b f) 0 0 (mat S c c g) := by
  change (LinearMap.toMatrix _ _ (f.prodMap g)).map _ = _
  rw [LinearMap.toMatrix_prodMap, fromBlocks_map,
    Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)]
  rfl

private theorem prod_mul {m n o p q r : Type} [Fintype n] [Fintype q]
    (A : Matrix m n S) (B : Matrix p q S) (U : Matrix n o S) (V : Matrix q r S) :
    fromBlocks A 0 0 B * fromBlocks U 0 0 V = fromBlocks (A * U) 0 0 (B * V) := by
  simp [fromBlocks_multiply]

private theorem prod_map {m n p q : Type}
    (A : Matrix m n S) (B : Matrix p q S) {T : Type} [FunLike T S S] [ZeroHomClass T S S]
    (t : T) :
    (fromBlocks A 0 0 B).map t = fromBlocks (A.map t) 0 0 (B.map t) := by
  rw [fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)]

theorem prod (h : C.HasFrame X D) (h' : C.HasFrame X' D') :
    C.HasFrame (X.prod X') (D.prod D') := by
  obtain ⟨F⟩ := h
  obtain ⟨F'⟩ := h'
  exact ⟨{
    m := F.m ⊕ F'.m
    n := F.n ⊕ F'.n
    b := F.b.prod F'.b
    c := F.c.prod F'.c
    Y := fromBlocks F.Y 0 0 F'.Y
    inv := ⟨fromBlocks F.inv.inv 0 0 F'.inv.inv,
      by rw [prod_mul, F.inv.mul_inv, F'.inv.mul_inv, fromBlocks_one],
      by rw [prod_mul, F.inv.inv_mul, F'.inv.inv_mul, fromBlocks_one]⟩
    smooth := by
      filter_upwards [F.smooth, F'.smooth] with j hj hj'
      rw [show (X.prod X').ρ (C.τ j) = (X.ρ _).prodMap (X'.ρ _) from rfl]
      rw [prod_mat, prod_map, prod_mul, hj, hj']
    weil := fun w => by
      rw [show (X.prod X').ρ (C.π w) = (X.ρ _).prodMap (X'.ρ _) from rfl,
          show (D.prod D').r.ρ w = (D.r.ρ _).prodMap (D'.r.ρ _) from rfl]
      rw [prod_mat, prod_mat, prod_map, prod_mul, prod_mul, F.weil, F'.weil]
    mono := by
      rw [show (D.prod D').N = D.N.prodMap D'.N from rfl]
      rw [prod_mat, prod_mul, prod_map, F.mono, F'.mono]
  }⟩

variable (C) (π : W →* G) (he : C.π = π)

include he

theorem zero : C.HasFrame 0 0 :=
  ⟨Frame.ofSmooth C 0 π he (Filter.Eventually.of_forall fun _ => rfl) FRep.openKer_zero⟩

theorem one : C.HasFrame 1 1 :=
  ⟨Frame.ofSmooth C 1 π he (Filter.Eventually.of_forall fun _ => rfl) FRep.openKer_one⟩

theorem pi {ι : Type} [Finite ι] {X : ι → FRep k G} {D : ι → WD k W}
    (h : ∀ i, C.HasFrame (X i) (D i)) :
    C.HasFrame (FRep.pi X) (WD.pi D) := by
  let := Fintype.ofFinite ι
  suffices ∀ ι : Type, ∀ [Fintype ι] {X : ι → FRep k G} {D : ι → WD k W},
      (∀ i, C.HasFrame (X i) (D i)) → C.HasFrame (FRep.pi X) (WD.pi D) from this _ h
  apply Fintype.induction_empty_option
  · intro α β _ e ih X D h
    let := Fintype.ofEquiv β e.symm
    exact (ih (fun i => h (e i))).congr (FRep.pi_reindex X e).symm (WD.pi_reindex D e).symm
  · intro X D h
    exact (zero C π he).congr (FRep.pi_empty X).symm (WD.pi_empty D).symm
  · intro α _ ih X D h
    exact ((h none).prod (ih (fun i => h (some i)))).congr
      (FRep.pi_option X).symm (WD.pi_option D).symm

end HasFrame
end OAI.NumberTheory.Langlands.LocalWD.Comparison
