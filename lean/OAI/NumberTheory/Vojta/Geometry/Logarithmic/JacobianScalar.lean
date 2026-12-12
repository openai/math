module

public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.DeterminantLine
public import OAI.NumberTheory.Transcendence.Geo.ModSh.ExteriorTop
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Pull
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC
import OAI.NumberTheory.Transcendence.Geo.ModSh.Determinant
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.NumberTheory.Transcendence.Geo.QC.Push

/-!
# The determinant line and Jacobian scalar

For vector bundles of rank n on a scheme, we identify a line representing
the determinant. We deduce multiplicativity of this line in exact sequences.
After a choice of identification, we have volume functions (regular in
this line), with a simple formula under bundle maps. Their conversion factor
is the Jacobian scalar, regular in the ratio of determinant lines.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.ModSh

open LineBundle

variable {X Y : Scheme.{0}} {M N P : ModSh X.𝒪}

variable {n : ℕ}

lemma VBOfRank.detLine_spec (h : M.VBOfRank n) :
    Nonempty ((M.exterior n).Equiv M.detLine.toMod) := by
  obtain ⟨L, ⟨e⟩⟩ := exists_lineBundle_iff.mpr (fun x =>
    (h.exterior_top x).reindex (Fintype.equivOfCardEq (β := Unit) (by simp)))
  cases isEmpty_or_nonempty (↥X)
  · rw [show M.detLine = L from LineBundle.ext (fun x => isEmptyElim x)]
    exact ⟨e.symm⟩
  · let x : X := Classical.ofNonempty
    suffices ∀ n, M.VBOfRank n → Nonempty ((M.exterior n).Equiv M.detLine.toMod)
      from this n h
    unfold detLine
    refine Classical.epsilon_spec (p := fun L : X.Line => ∀ n, M.VBOfRank n →
      Nonempty ((M.exterior n).Equiv L.toMod)) ⟨L, ?_⟩
    intro m hm
    have : Nontrivial (X.𝒪.stalk x) := inferInstanceAs (Nontrivial (X.Os x))
    rw [← hm.finrank x, h.finrank x]
    exact ⟨e.symm⟩

def VBOfRank.detEquiv (h : M.VBOfRank n) :
    (M.exterior n).Equiv M.detLine.toMod :=
  h.detLine_spec.some

lemma detLine_zero_rank (h : M.VBOfRank 0) : M.detLine.Isomorphic 1 := by
  rw [isomorphic_iff_equiv, toMod_one]
  exact ⟨h.detEquiv.symm.trans M.exteriorZero⟩

lemma detLine_exact {a b c : ℕ} (u : M.Hom N) (v : N.Hom P)
    (hu : ∀ x, Function.Injective (u x))
    (he : ∀ x, Function.Exact (u x) (v x))
    (hv : ∀ x, Function.Surjective (v x))
    (hM : M.VBOfRank a) (hN : N.VBOfRank b) (hP : P.VBOfRank c) (hr : a + c = b) :
    N.detLine.Isomorphic (M.detLine * P.detLine) := by
  rw [isomorphic_iff_equiv, toMod_mul]
  exact ⟨hN.detEquiv.symm.trans <|
    (detExact u v hu he hv hM.exists_basis hP.exists_basis hr).symm.trans <|
    (hM.detEquiv.tensor hP.detEquiv).trans <|
    tensorTwist _ _⟩

open Module

namespace VBOfRank

variable (h : M.VBOfRank n) {x : X}

abbrev detLinearEquiv (h : M.VBOfRank n) (x : X) :
    Wedge (X.Os x) n (M x) ≃ₗ[X.Os x] X.Os x :=
  h.detEquiv x

def volume (h : M.VBOfRank n) (x : X) :
    M x [⋀^Fin n]→ₗ[X.Os x] X.Os x :=
  (h.detLinearEquiv x).toLinearMap.compAlternatingMap (Wedge.wedge _ n)

lemma regAt_volume {t : Fin n → M.Raw} (ht : ∀ i, M.RegAt x (t i)) :
    M.detLine.RegAt x (fun y => h.volume y (fun i => t i y)) :=
  h.detEquiv.toHom.regAt (M.regAt_wedge ht)

lemma volume_basis (b : Basis (Fin n) (X.Os x) (M x)) (v : Fin n → M x) :
    h.volume x v = h.volume x b * b.det v :=
  DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b (h.volume x)) v

lemma isUnit_volume_basis (b : Basis (Fin n) (X.Os x) (M x)) :
    IsUnit (h.volume x b) := by
  obtain ⟨w, e⟩ := (h.detLinearEquiv x).surjective 1
  refine isUnit_iff_exists_inv'.mpr ⟨Wedge.volume b w, ?_⟩
  change Wedge.volume b w • h.detLinearEquiv x (Wedge.wedge _ n b) = _
  rw [← map_smul, Wedge.volume_smul, e]

lemma exists_os_basis (h : M.VBOfRank n) (x : X) :
    Nonempty (Basis (Fin n) (X.Os x) (M x)) :=
  h.exists_basis x

lemma isUnit_volume_iff (v : Fin n → M x) :
    IsUnit (h.volume x v) ↔ ∃ b : Basis (Fin n) (X.Os x) (M x), ⇑b = v := by
  refine ⟨?_, by rintro ⟨b, rfl⟩; exact h.isUnit_volume_basis b⟩
  obtain ⟨b⟩ := h.exists_os_basis x
  rw [h.volume_basis b, IsUnit.mul_iff, ← b.is_basis_iff_det]
  rintro ⟨_, hi, hs⟩
  exact ⟨Basis.mk hi hs.ge, Basis.coe_mk ..⟩

end VBOfRank

namespace Map

variable {Q : ModSh Y.𝒪} {p : Y ⟶ X}

abbrev stalkOs (u : Map p.map𝒪 M Q) (y : Y) :
    M (p y) →ₛₗ[p.mapOs y] Q y :=
  u y

section

variable {L : X.Line} {K : Y.Line} (u : Map p.map𝒪 L.toMod K.toMod)

def lineScalar (u : Map p.map𝒪 L.toMod K.toMod) : Y.Raw :=
  fun y => (p.map𝒪.isBC_mapLine L).lift u y (1 : Y.Os y)

lemma reg_lineScalar : (K / p.lineMap L).Reg u.lineScalar := by
  rw [div_eq_mul_inv, mul_comm]
  exact fun x => twRegOn_lineCoeff ((p.map𝒪.isBC_mapLine L).lift u) (Set.mem_univ x)

lemma lineScalar_mul_mapOs (y : Y) (a : X.Os (p y)) :
    u.lineScalar y * p.mapOs y a = u.stalkOs y a := by
  rw [mul_comm]
  exact (lineCoeff_apply ((p.map𝒪.isBC_mapLine L).lift u) y _).trans
    ((p.map𝒪.isBC_mapLine L).lift_apply u y a)

end

variable (u : Map p.map𝒪 M Q) (h : M.VBOfRank n) (k : Q.VBOfRank n)

def detMap (u : Map p.map𝒪 M Q) (h : M.VBOfRank n) (k : Q.VBOfRank n) :
    Map p.map𝒪 M.detLine.toMod Q.detLine.toMod :=
  ((u.exterior n).precomp h.detEquiv.symm.toHom).postcomp k.detEquiv.toHom

def jacobian (u : Map p.map𝒪 M Q) (h : M.VBOfRank n) (k : Q.VBOfRank n) :
    Y.Raw :=
  (u.detMap h k).lineScalar

lemma reg_jacobian : (Q.detLine / p.lineMap M.detLine).Reg (u.jacobian h k) :=
  (u.detMap h k).reg_lineScalar

lemma volume_comp (y : Y) (v : Fin n → M (p y)) :
    k.volume y (u.stalkOs y ∘ v) =
      u.jacobian h k y * p.mapOs y (h.volume (p y) v) := by
  rw [jacobian, lineScalar_mul_mapOs]
  apply congrArg (k.detLinearEquiv y)
  change Wedge.wedge _ _ _ = Wedge.mapₛₗ _ (u.stalkOs y)
    ((h.detLinearEquiv (p y)).symm (h.detLinearEquiv (p y) (Wedge.wedge _ _ _)))
  rw [LinearEquiv.symm_apply_apply, Wedge.mapₛₗ_wedge]

lemma isUnit_jacobian_iff (y : Y) :
    IsUnit (u.jacobian h k y) ↔ OAI.NumberTheory.Transcendence.IsBC (p.mapOs y) (u.stalkOs y) := by
  obtain ⟨b⟩ := h.exists_os_basis (p y)
  refine ((and_iff_left ((h.isUnit_volume_basis b).map (p.mapOs y))).symm).trans ?_
  rw [← IsUnit.mul_iff,
    ← u.volume_comp h k, k.isUnit_volume_iff]
  constructor
  · rintro ⟨c, e⟩
    exact OAI.NumberTheory.Transcendence.IsBC.of_basis b c _ (congrFun e.symm)
  · intro hb
    exact ⟨hb.basis b, funext (hb.basis_apply b)⟩

variable {u}

lemma IsBC.vbOfRank (hu : u.IsBC) (h : M.VBOfRank n) : Q.VBOfRank n :=
  fun _ => hu.isPullOn.freeAt Filter.univ_mem (h _)

lemma IsBC.detLine (hu : u.IsBC) (h : M.VBOfRank n) :
    Q.detLine.Isomorphic (p.lineMap M.detLine) := by
  have k := hu.vbOfRank h
  have : IsUnit (u.jacobian h k) :=
    Pi.isUnit_iff.mpr fun y => (u.isUnit_jacobian_iff h k y).mpr (hu y)
  exact Isomorphic.symm ⟨this.unit, principal_mul_eq_iff.mpr (u.reg_jacobian h k)⟩

end Map

lemma VBOfRank.pull (h : M.VBOfRank n) (p : Y ⟶ X) :
    (p.map𝒪.pullMod M).VBOfRank n :=
  (p.map𝒪.isBC_unitMod M).vbOfRank h

lemma VBOfRank.detLine_pull (h : M.VBOfRank n) (p : Y ⟶ X) :
    (p.map𝒪.pullMod M).detLine.Isomorphic (p.lineMap M.detLine) :=
  (p.map𝒪.isBC_unitMod M).detLine h

end OAI.NumberTheory.Transcendence.ModSh
