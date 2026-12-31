module

public import OAI.NumberTheory.Langlands.AG.VDivReal
public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Defs
public import OAI.NumberTheory.Langlands.AG.SpaceRed

/-!
# Geometric desks

A list of vertical cost directions and a linear width class map on the special
fiber produce a symbolic desk. The relaxation vector for a cost is its negative.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Collapse Lab
variable {k : Type} [CommRing k]
  {X Y : Space k} {G : GD X} {H : GD Y} {f : Y ⟶ X} {t : Parameter G}
  {σ : Type}

/-- A collection of vertical directions. -/
structure Costs (t : Parameter G) where
  ν : Type
  [fin : Finite ν]
  cost : (ν → ℝ) →ₗ[ℝ] VDivR t
  top : ν → ℚ
  cost_top : cost (qr top) = VDivR.scalar t
  rational (d) : RealCoeff.Rational (cost (qr d))
  bound (d) : ∃ n : ℕ, VDivR.Eff (n • VDivR.scalar t - cost (qr d))

attribute [instance] Costs.fin

namespace Costs

variable (C : Costs t)

def E : Submodule ℚ≥0 (C.ν → ℚ) where
  carrier := {d | VDivR.Eff (C.cost (qr d))}
  zero_mem' := by rw [Set.mem_ofPred_eq,map_zero,map_zero]; exact VDivR.eff_zero
  add_mem' := by
    simp only [Set.mem_ofPred_eq,map_add]
    exact fun {a b} => VDivR.Eff.add
  smul_mem' q d h := by
    rw [Set.mem_ofPred_eq, show q • d = (q:ℚ) • d from rfl,map_smul,C.cost.map_smul_of_tower]
    exact VDivR.Eff.smul h q.2

def eCost : C.E →+ VDivR t :=
  (C.cost.toAddMonoidHom.comp qr.toAddMonoidHom).comp C.E.subtype.toAddMonoidHom

lemma eff (d : C.E) : VDivR.Eff (C.eCost d) := d.property

def supp (d : C.E) : Set X.Pt := VDivR.supp (C.eCost d)

def scalar : C.E :=
  ⟨C.top,show VDivR.Eff _ from C.cost_top.symm ▸ VDivR.eff_scalar t⟩

@[simp] lemma eCost_scalar : C.eCost C.scalar = VDivR.scalar t := C.cost_top

lemma dom_iff (d e : C.E) :
    Dom d e ↔ ∃ n : ℕ, VDivR.Eff (n • C.eCost e - C.eCost d) := by
  constructor
  · rintro ⟨n,g,h⟩
    exact ⟨n,by rw [← map_nsmul, ← h,map_add,add_sub_cancel_left]; exact C.eff g⟩
  · rintro ⟨n,h⟩
    refine ⟨n,⟨n • e.val - d.val, show VDivR.Eff _ from ?_⟩,
      Subtype.ext (add_sub_cancel ..)⟩
    rw [map_sub,map_sub,map_nsmul,map_nsmul]
    exact h

lemma dom_scalar (d : C.E) : Dom d C.scalar := by
  rw [dom_iff,eCost_scalar]
  exact C.bound d

section
variable {R : Type} [CommRing R]

/-- Width projection -/
def width : (σ ⊕ C.ν → R) →ₗ[R] (σ → R) where
  toFun z i := z (.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Vertical projection -/
def vert : (σ ⊕ C.ν → R) →ₗ[R] (C.ν → R) where
  toFun z i := z (.inr i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pair : ((σ → R) × (C.ν → R)) →ₗ[R] (σ ⊕ C.ν → R) where
  toFun z := Sum.elim z.1 z.2
  map_add' _ _ := funext fun i => by cases i <;> rfl
  map_smul' _ _ := funext fun i => by cases i <;> rfl

@[simp] lemma width_pair (x : (σ → R) × (C.ν → R)) : C.width (C.pair x) = x.1 := rfl
@[simp] lemma vert_pair (x : (σ → R) × (C.ν → R)) : C.vert (C.pair x) = x.2 := rfl

@[simp] lemma pair_parts (z : σ ⊕ C.ν → R) : C.pair (C.width z,C.vert z) = z :=
  funext fun i => by cases i <;> rfl

lemma label_ext {z z' : σ ⊕ C.ν → R} (h : C.width z = C.width z')
    (i : C.vert z = C.vert z') : z = z' := by
  rw [← C.pair_parts z,h,i,pair_parts]

end

def vq : C.E →+ (σ ⊕ C.ν → ℚ) :=
  -(((C.pair.comp (LinearMap.inr ..)).toAddMonoidHom).comp C.E.subtype.toAddMonoidHom)

@[simp] lemma width_vq (d : C.E) : C.width (C.vq (σ := σ) d) = 0 :=
  funext fun _ => neg_zero

@[simp] lemma vert_vq (d : C.E) : C.vert (C.vq (σ := σ) d) = -d.val := rfl

@[simp] lemma width_qr (z : σ ⊕ C.ν → ℚ) : C.width (qr z) = qr (C.width z) := rfl
@[simp] lemma vert_qr (z : σ ⊕ C.ν → ℚ) : C.vert (qr z) = qr (C.vert z) := rfl

/-- Special total class from horizontal class and cost list. -/
def total (sp : GD.Map H G f) (L : (σ → ℝ) →ₗ[ℝ] EPicR H) :
    (σ ⊕ C.ν → ℝ) →ₗ[ℝ] EPicR H :=
  L.comp C.width - (EPicR.pull sp).comp (VDivR.cls.comp (C.cost.comp C.vert))

variable (sp : GD.Map H G f) (L : (σ → ℝ) →ₗ[ℝ] EPicR H)

lemma total_apply (z) : C.total sp L z =
    L (C.width z) - EPicR.pull sp (VDivR.cls (C.cost (C.vert z))) := rfl

@[simp] lemma total_v (d) : C.total sp L (qr (C.vq d)) =
    EPicR.pull sp (VDivR.cls (C.eCost d)) := by
  simp [total_apply]
  rfl

abbrev ReducedTest (Z : Space k) := Reduced Z

/-- Geometric desk. We test line relations on all reduced supports in the
special fiber, including the reduced invariant closed locus itself in the
perfect setting. -/
@[instance_reducible] def desk [Finite σ] (sp : GD.Map H G f) (L : (σ → ℝ) →ₗ[ℝ] EPicR H) : Desk where
  ι := σ ⊕ C.ν
  E := C.E
  v d := qr (C.vq d)
  top := C.scalar
  dom_top := C.dom_scalar
  apart d e := Disjoint (C.supp d) (C.supp e)
  trivialOn d z := ∀ ⦃Z : Space k⦄ ⦃I : GD Z⦄ ⦃g : Z ⟶ Y⦄ (a : GD.Map I H g),
    ReducedTest Z → (∀ p, Space.ptMap (g ≫ f) p ∈ C.supp d) →
      EPicR.pull a (C.total sp L z) = 0

end Costs
namespace Costs

/-- Full rational coordinates on vertical divisors -/
structure Full (C : Costs t) : Prop where
  bijective : Function.Bijective C.cost
  range {x} : RealCoeff.Rational x → ∃ d, C.cost (qr d) = x

/-- The scalar costs (fallback). -/
def basic (t : Parameter G) : Costs t where
  ν := Unit
  cost := (LinearMap.proj ()).smulRight (VDivR.scalar t)
  top _ := 1
  cost_top := by change ((1:ℚ) : ℝ) • VDivR.scalar t = _; rw [Rat.cast_one, one_smul]
  rational d := by
    change RealCoeff.Rational ((d () : ℝ) • VDivR.scalar t)
    rw [Rat.cast_smul_eq_qsmul]; exact (VDivR.eff_scalar t).rational.smul (d ())
  bound d := by
    obtain ⟨n,hn⟩ := exists_nat_ge (d ())
    refine ⟨n,?_⟩
    have h := (VDivR.eff_scalar t).smul (sub_nonneg.mpr hn)
    rw [sub_smul, Nat.cast_smul_eq_nsmul] at h
    change VDivR.Eff (n • VDivR.scalar t - (d () : ℝ) • VDivR.scalar t)
    rw [Rat.cast_smul_eq_qsmul]; exact h

/-- Chosen coordinates, full whenever possible. -/
def standard (t : Parameter G) : Costs t :=
  open Classical in if h : ∃ C : Costs t, C.Full then h.choose else basic t

lemma full_standard (h : ∃ C : Costs t, C.Full) : (standard t).Full := by
  rw [standard,dite_eq_left h]; exact h.choose_spec


variable {C : Costs t}

/-- Coordinates, fallback zero -/
def coord (C : Costs t) : VDivR t →ₗ[ℝ] (C.ν → ℝ) :=
  open Classical in
  if h : C.Full then (LinearEquiv.ofBijective _ h.bijective).symm.toLinearMap else 0

lemma Full.coord_cost (h : C.Full) (x) : C.coord (C.cost x) = x := by
  rw [coord,dite_eq_left h]
  exact LinearEquiv.symm_apply_apply _ _

lemma Full.cost_coord (h : C.Full) (x) : C.cost (C.coord x) = x := by
  rw [coord,dite_eq_left h]
  exact LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ h.bijective) _

lemma Full.eCost_inj (h : C.Full) : Function.Injective C.eCost := by
  intro d e i
  have j := h.bijective.1 (show C.cost (qr d.val) = C.cost (qr e.val) from i)
  exact Subtype.ext (funext fun k => Rat.cast_injective (α := ℝ) (congrFun j k))

lemma Full.range_eCost (h : C.Full) {x} (hx : VDivR.Eff x) : ∃ d, C.eCost d = x := by
  obtain ⟨d,rfl⟩ := h.range hx.rational
  exact ⟨⟨d,hx⟩,rfl⟩

end Costs
end OAI.NumberTheory.Langlands.LatticeModifications
