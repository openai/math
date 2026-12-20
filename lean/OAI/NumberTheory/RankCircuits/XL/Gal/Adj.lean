module

public import OAI.NumberTheory.RankCircuits.XL.Gal.GRep

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North

/-- Trace-zero matrices over the residue field. -/
def sl (p : Nat.Primes) : Submodule (ZMod p) (Mat (ZMod p)) :=
  LinearMap.ker (Matrix.traceLinearMap _ _ _)

variable {p q : Nat.Primes}

lemma mem_sl (x : Mat (ZMod p)) : x ∈ sl p ↔ x.trace = 0 := Iff.rfl

lemma sl_trace (x : sl p) : x.1.trace = 0 := x.property

lemma finrank_sl (p : Nat.Primes) : Module.finrank (ZMod p) (sl p) = 3 := by
  let f := Matrix.traceLinearMap (Fin 2) (ZMod p) (ZMod p)
  have surj : Function.Surjective f := fun c =>
    ⟨Matrix.single 0 0 c, Matrix.trace_single_eq_same (0 : Fin 2) c⟩
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj, finrank_top, Module.finrank_matrix,
      Fintype.card_fin, Module.finrank_self] at h
  change Module.finrank (ZMod p) f.ker = 3
  omega

/-- Adjoint action on trace-zero matrices. -/
def slAdj (p : Nat.Primes) : (Mat (ZMod p))ˣ →* Module.End (ZMod p) (sl p) where
  toFun g :=
    { toFun x := ⟨g.val * x.val * (g⁻¹).val, (mem_sl _).mpr ((Matrix.trace_units_conj g x.val).trans (sl_trace x))⟩
      map_add' x y := by
        apply Subtype.ext
        simp only [Submodule.coe_add, mul_add, add_mul]
      map_smul' a x := by
        apply Subtype.ext
        simp only [Submodule.coe_smul_of_tower, mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (1 : (Mat (ZMod p))ˣ).val * x.val * ((1 : (Mat (ZMod p))ˣ)⁻¹).val = x.val
    rw [inv_one, Units.val_one, one_mul, mul_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (g*h).val * x.val * ((g*h)⁻¹).val = g.val * (h.val * x.val * (h⁻¹).val) * (g⁻¹).val
    simp only [mul_inv_rev, Units.val_mul, mul_assoc]

lemma slAdj_val (g : (Mat (ZMod p))ˣ) (x : sl p) :
    (slAdj p g x).val = g.val * x.val * (g⁻¹).val := rfl

variable {G : Type} [Group G] [TopologicalSpace G] {χ : G →* ℤ_[p]ˣ}

namespace Resid

variable (r : Resid χ)

def adj : G →* Module.End (ZMod p) (sl p) := (slAdj p).comp r.rho.toHomUnits

lemma adj_val (g : G) (x : sl p) :
    (r.adj g x).val = r.rho g * x.val * r.rho g⁻¹ := rfl

lemma adj_val_mul (g : G) (x : sl p) :
    (r.adj g x).val * r.rho g = r.rho g * x.val := by
  rw [adj_val, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

/-- H⁰ invariants in the adjoint module. -/
def fixSl : Submodule (ZMod p) (sl p) where
  carrier := {x | ∀ g, r.adj g x = x}
  zero_mem' := fun _ => map_zero _
  add_mem' {x y} hx hy g := by rw [map_add, hx, hy]
  smul_mem' a x hx g := by rw [map_smul, hx]

lemma mem_fixSl {x : sl p} : x ∈ r.fixSl ↔ ∀ g, r.adj g x = x := Iff.rfl

lemma mem_fixSl_comm {x : sl p} :
    x ∈ r.fixSl ↔ ∀ g, r.rho g * x.val = x.val * r.rho g := by
  constructor
  · intro h g
    rw [← adj_val_mul, r.mem_fixSl.mp h g]
  · intro h g
    apply Subtype.ext
    rw [adj_val, h, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

def h0 : ℕ := Module.finrank (ZMod p) r.fixSl

lemma h0_le : r.h0 ≤ 3 := r.fixSl.finrank_le.trans (finrank_sl p).le

def IsCocycle (c : G → sl p) : Prop :=
  Continuous c ∧ ∀ g h, c (g*h) = c g + r.adj g (c h)

def cocycles : Submodule (ZMod p) (G → sl p) where
  carrier := {c | r.IsCocycle c}
  zero_mem' := by
    refine ⟨continuous_const, fun g h => ?_⟩
    rw [Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, map_zero, add_zero]
  add_mem' {c d} hc hd := by
    refine ⟨hc.1.add hd.1, fun g h => ?_⟩
    simp only [Pi.add_apply]
    rw [hc.2, hd.2, map_add, add_add_add_comm]
  smul_mem' a c hc := by
    refine ⟨hc.1.const_smul _, fun g h => ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, hc.2, smul_add, map_smul]

lemma mem_cocycles {c : G → sl p} : c ∈ r.cocycles ↔ r.IsCocycle c := Iff.rfl

def cobd : sl p →ₗ[ZMod p] (G → sl p) where
  toFun x g := r.adj g x - x
  map_add' x y := by
    funext g
    rw [Pi.add_apply, map_add, add_sub_add_comm]
  map_smul' a x := by
    funext g
    rw [RingHom.id_apply, Pi.smul_apply, map_smul, smul_sub]

lemma cobd_apply (x : sl p) (g : G) : r.cobd x g = r.adj g x - x := rfl

lemma ker_cobd : r.cobd.ker = r.fixSl := by
  apply Submodule.ext
  intro x
  simp only [LinearMap.mem_ker, funext_iff, cobd_apply, Pi.zero_apply, sub_eq_zero, mem_fixSl]

lemma finrank_cobd_add : Module.finrank (ZMod p) r.cobd.range + r.h0 = 3 := by
  rw [h0, ← ker_cobd, r.cobd.finrank_range_add_finrank_ker, finrank_sl]

lemma adj_continuous [IsTopologicalGroup G] (x : sl p) :
    Continuous (fun g => r.adj g x) :=
  ((r.continuous.mul continuous_const).mul (r.continuous.comp continuous_inv)).subtype_mk _

lemma cobd_isCocycle [IsTopologicalGroup G] (x : sl p) : r.IsCocycle (r.cobd x) := by
  refine ⟨(r.adj_continuous x).sub continuous_const, fun g h => ?_⟩
  rw [cobd_apply, cobd_apply, cobd_apply, map_mul, Module.End.mul_apply, map_sub]
  abel

end Resid

end OAI.NumberTheory.RankCircuits.XL.Gal
