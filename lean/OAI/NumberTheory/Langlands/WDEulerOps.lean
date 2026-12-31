module

import Mathlib.Topology.Algebra.Group.Quotient
public import OAI.NumberTheory.Langlands.WD.WDEuler
public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsDefs
import OAI.NumberTheory.Langlands.FRep.Desc
import OAI.NumberTheory.Langlands.FRep.FixedTensor
import OAI.NumberTheory.Langlands.FRep.FixedExact
import OAI.NumberTheory.Langlands.WD.EndOp
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.RootsBasic

/-!
# Euler factors and duality, unramified twists
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open WeilDegree

variable {k W : Type} [Field k] [CharZero k] [Group W] [TopologicalSpace W] [WeilDegree W]

namespace FRep

theorem OpenKer.semisimple_comp_compact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {X : FRep k G} (h : X.OpenKer)
    (S : Subgroup G) (hs : IsCompact (S : Set G)) :
    (X.comp S.subtype).Semisimple := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hs
  let Y := X.comp S.subtype
  have : DiscreteTopology (S ⧸ Y.ρ.ker) :=
    QuotientGroup.discreteTopology (h.comp S.subtype continuous_subtype_val)
  have : Finite (S ⧸ Y.ρ.ker) := finite_of_compact_of_discrete
  suffices Y.Semisimple from this
  rw [← Y.comp_desc _ (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _).le,
    semisimple_comp_iff _ (QuotientGroup.mk'_surjective _)]
  exact semisimple_of_finite _

theorem OpenKer.semisimple_inertia {X : FRep k W} (h : X.OpenKer) :
    (X.comp (inertia W).subtype).Semisimple :=
  h.semisimple_comp_compact _ compact_ker

variable (X : FRep k W)

omit [CharZero k] in
theorem fixed_unram (a : kˣ) :
    ((X.unram a).fixed (inertia W)).Iso ((X.fixed (inertia W)).unram a) :=
  X.fixed_twist _ _ fun g (hg : deg g = 0) => by
    simp [MonoidHom.mem_ker, hg]

theorem fixed_tateWeil (n : ℤ) :
    ((X.tateWeil n).fixed (inertia W)).Iso ((X.fixed (inertia W)).tateWeil n) :=
  X.fixed_unram _

end FRep

namespace WD

open Extensions

variable (D E : WD k W)

theorem eulerPart_dual :
    D.dual.eulerPart.Iso (D.coinv.fixed (inertia W)).dual :=
  (D.ker_dual.fixed _).trans (FRep.fixed_dual _ D.openKer_coinv.semisimple_inertia)

theorem dim_fixed_coinv :
    (D.coinv.fixed (inertia W)).dim = D.eulerPart.dim := by
  have h := (D.ses_ker_range.fixed _ (D.openKer.tateWeil 1).semisimple_inertia).dim
  have h' := (D.ses_range_coinv.fixed _ D.openKer.semisimple_inertia).dim
  rw [(FRep.fixed_tateWeil ..).dim, (FRep.fixed_tateWeil ..).dim,
    FRep.dim_tateWeil, FRep.dim_tateWeil] at h
  unfold eulerPart
  omega

@[simp] theorem dim_eulerPart_dual : D.dual.eulerPart.dim = D.eulerPart.dim := by
  rw [D.eulerPart_dual.dim, FRep.dim_dual, dim_fixed_coinv]

@[simp] theorem unramified_dual : D.dual.Unramified ↔ D.Unramified := by
  rw [unramified_iff, dim_eulerPart_dual, r_dual, FRep.dim_dual, unramified_iff]

theorem Unramified.dual {D : WD k W} (h : D.Unramified) : D.dual.Unramified :=
  D.unramified_dual.mpr h

theorem eulerPart_unram (a : kˣ) :
    (D.unram a).eulerPart.Iso (D.eulerPart.unram a) := by
  rw [eulerPart, ker_unram]
  exact FRep.fixed_unram ..

theorem eulerPart_tate (b : ℤ) :
    (D.tate b).eulerPart.Iso (D.eulerPart.tateWeil b) :=
  D.eulerPart_unram _

@[simp] theorem dim_eulerPart_unram (a : kˣ) :
    (D.unram a).eulerPart.dim = D.eulerPart.dim :=
  (D.eulerPart_unram a).dim

@[simp] theorem unramified_unram (a : kˣ) :
    (D.unram a).Unramified ↔ D.Unramified := by
  rw [unramified_iff, unramified_iff, dim_eulerPart_unram]; rfl

@[simp] theorem unramified_tate (b : ℤ) :
    (D.tate b).Unramified ↔ D.Unramified :=
  D.unramified_unram _

theorem Unramified.eulerPart_tensor {D : WD k W} (h : D.Unramified) :
    (D.tensor E).eulerPart.Iso (D.r.tensor E.eulerPart) :=
  ((D.ker_tensor_left E h.1).fixed _).trans (FRep.fixed_tensor_trivial _ _ _ h.2)

theorem Unramified.tensor {D E : WD k W} (h : D.Unramified) (h' : E.Unramified) :
    (D.tensor E).Unramified := by
  rw [unramified_iff, (h.eulerPart_tensor E).dim, r_tensor,
    FRep.dim_tensor, FRep.dim_tensor, h'.eulerPart.dim]

section
variable [IsAlgClosed k]

theorem Unramified.eulerRoots_tensor {D : WD k W} (h : D.Unramified) :
    (D.tensor E).eulerRoots = D.eulerRoots.tensor E.eulerRoots := by
  rw [WD.eulerRoots, (h.eulerPart_tensor E).roots, FRep.roots_tensor, h.eulerRoots]
  rfl

theorem eulerRoots_unram (a : kˣ) :
    (D.unram a).eulerRoots = D.eulerRoots.map ((a : k)⁻¹ * ·) := by
  rw [eulerRoots, (D.eulerPart_unram a).roots, FRep.unram, FRep.roots_twist,
    unramChar_apply, deg_inv, deg_frob, zpow_neg, zpow_one]
  rfl

theorem eulerRoots_tate (b : ℤ) :
    (D.tate b).eulerRoots = D.eulerRoots.map ((q W : k) ^ (-b) * ·) := by
  rw [tate, eulerRoots_unram, Units.val_zpow_eq_zpow_val, coe_qUnit, zpow_neg]

end

theorem Unramified.comp {D : WD k W} (h : D.Unramified)
    {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']
    (f : W' →* W) (hf : Compatible f) : (D.comp f hf).Unramified :=
  ⟨h.1, fun g (hg : deg g = 0) => h.2 (show deg (f g) = 0 by rw [hf.deg_eq, hg, mul_zero])⟩

variable {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']
    (f : W' →* W) (hf : Compatible f)

theorem eulerPart_comp (hi : (inertia W').map f = inertia W) :
    (D.comp f hf).eulerPart.Iso (D.eulerPart.comp f) := by
  rw [eulerPart, ker_comp]
  exact FRep.fixed_comp _ _ _ _ hi

theorem Unramified.eulerPart_comp {D : WD k W} (h : D.Unramified) :
    (D.comp f hf).eulerPart.Iso (D.eulerPart.comp f) :=
  (h.comp f hf).eulerPart.trans (h.eulerPart.symm.comp f)

theorem unramified_comp (hi : (inertia W').map f = inertia W) :
    (D.comp f hf).Unramified ↔ D.Unramified := by
  rw [unramified_iff, unramified_iff, (D.eulerPart_comp f hf hi).dim]; rfl

theorem euler_comp_of_one (hi : (inertia W').map f = inertia W) (hd : hf.d = 1) :
    (D.comp f hf).euler = D.euler := by
  rw [euler, (D.eulerPart_comp f hf hi).euler, FRep.euler_comp]
  exact (D.euler_of_deg (by simp [hf.deg_eq, hd])).symm

variable [IsAlgClosed k]

private theorem eulerRoots_comp_aux
    (h : (D.comp f hf).eulerPart.Iso (D.eulerPart.comp f)) :
    (D.comp f hf).eulerRoots = D.eulerRoots.map (· ^ hf.d) := by
  rw [eulerRoots, h.roots, FRep.roots_comp, eulerRoots, ← FRep.roots_pow]
  unfold FRep.roots FRep.charpoly
  rw [D.ρ_eulerPart_eq (b := (frob W)⁻¹ ^ hf.d) (by simp [hf.deg_eq])]

theorem eulerRoots_comp (hi : (inertia W').map f = inertia W) :
    (D.comp f hf).eulerRoots = D.eulerRoots.map (· ^ hf.d) :=
  D.eulerRoots_comp_aux f hf (D.eulerPart_comp f hf hi)

theorem Unramified.eulerRoots_comp {D : WD k W} (h : D.Unramified) :
    (D.comp f hf).eulerRoots = D.eulerRoots.map (· ^ hf.d) :=
  D.eulerRoots_comp_aux f hf (h.eulerPart_comp f hf)

end WD
end OAI.NumberTheory.Langlands
