module

public import OAI.NumberTheory.Transcendence.Deep.Relative.Point
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Tate
public import OAI.NumberTheory.Transcendence.Deep.Vertical.Boundary
public import OAI.NumberTheory.Transcendence.Deep.Vertical.PDLocal

/-!
# Gauss-point period rings

* How Teichmüller lifts and Tate period map for valuation rings.
* `PX.BTGauss`: rational PD ring of the integers of the completed algebraic closure
  of the Gauss field. A chosen root sequence for the variable gives its
  lifted value here (`XRoot.valueBT`).
* Probe functions with values there extending on a disc: `Side.functions`.
  The lifts just mentioned give such functions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Deep
open Arith.Local

variable {p : ℕ} [Fact p.Prime] {K E : Type*} [Field K] [Field E]
  {V : ValuationSubring K} {W : ValuationSubring E} {L L' : ℕ∞}

namespace RootsOf

variable {x : K} {y : E} (xs : RootsOf p x)

theorem map_restrict (g : V →+* W) (f : K →+* E)
    (hg : ∀ a, (g a : E) = f a) (hf : f x = y) (hx : x ∈ V) (hy : y ∈ W) :
    (xs.restrict V hx).map g = (xs.map f hf).restrict W hy :=
  RootSeq.ext fun _ ↦ Subtype.ext (hg _)

theorem restrict_zero (hx : x ∈ V) :
    (xs.restrict V hx).z 0 = ⟨x,hx⟩ :=
  Subtype.ext xs.init

variable [FontaineBase p V] [FontaineBase p W]

variable (V) in
def teich (hx : x ∈ V) (L : ℕ∞) : BT p V L :=
  BT.inc ((xs.restrict V hx).teich L ⊤)

theorem theta_teich (hx : x ∈ V) (hl : 0 < L) :
    BT.theta hl (xs.teich V hx L) = Invert.of p _ (PadicFinish.of p V ⟨x,hx⟩) := by
  rw [teich, BT.theta_inc, RootSeq.θ_teich, restrict_zero]

theorem lower_teich (hx : x ∈ V) (hl : L' ≤ L) :
    BT.lower hl (xs.teich V hx L) = xs.teich V hx L' := by
  rw [teich, BT.lower_inc, RootSeq.lower_teich]; rfl

theorem map_teich (g : V →+* W) (f : K →+* E)
    (hg : ∀ a, (g a : E) = f a) (hf : f x = y) (hx : x ∈ V) (hy : y ∈ W) :
    BT.map p L g (xs.teich V hx L) = (xs.map f hf).teich W hy L := by
  rw [teich, teich, BT.map_inc, RootSeq.map_teich, xs.map_restrict g f hg hf hx hy]

theorem teich_inv (hx : x ∈ V) (hi : x⁻¹ ∈ V) (hne : x ≠ 0) :
    xs.teich V hx L * xs.inv.teich V hi L = 1 := by
  have h : xs.restrict V hx * xs.inv.restrict V hi = 1 :=
    RootSeq.ext fun n ↦ Subtype.ext (mul_inv_cancel₀
      ((xs.seq.z_ne n).mpr (by rw [xs.init]; exact hne)))
  rw [teich, teich, ← map_mul, ← RootSeq.teich_mul, h, RootSeq.teich_one, map_one]

end RootsOf

namespace Cyclo

variable (e : Cyclo p K)

theorem bijective_map [IsAlgClosed K] (f : K →+* E) :
    Function.Bijective (fun e : Cyclo p K ↦ e.map f) := by
  refine ⟨fun _ _ h ↦ ext fun n ↦ f.injective (congrArg (fun e : Cyclo p E ↦ e.z n) h), fun d ↦ ?_⟩
  obtain ⟨u,hu,he⟩ := d.seq.descends f (d.start.trans (map_one f).symm)
  have hz (n) : f (u.z n) = d.z n := congrArg (fun u ↦ u.z n) he
  refine ⟨⟨u.z, hu, u.compat, f.injective ?_⟩, ext hz⟩
  simp only [map_sum,map_pow,hz,d.primitive,map_zero]

theorem map_restriction (g : V →+* W) (f : K →+* E)
    (hg : ∀ a, (g a : E) = f a) :
    (e.valuationRestriction V).map g = (e.map f).valuationRestriction W :=
  ext fun _ ↦ Subtype.ext (hg _)

variable [FontaineBase p V] [FontaineBase p W]

variable (V) in
def t (L : ℕ∞) : BT p V L :=
  BT.t (e.valuationRestriction V) L

theorem lower_t (h : L' ≤ L) :
    BT.lower h (e.t V L) = e.t V L' :=
  BT.lower_t ..

theorem map_t (g : V →+* W) (f : K →+* E)
    (hg : ∀ a, (g a : E) = f a) :
    BT.map p L g (e.t V L) = (e.map f).t W L := by
  rw [t, t, BT.map_t, e.map_restriction g f hg]

end Cyclo

namespace PX

abbrev BTGauss (p : ℕ) [Fact p.Prime] (l : ℕ) :=
  BT p (integers (C p)) l

theorem Xc_mem (p : ℕ) [Fact p.Prime] : Xc p ∈ integers (C p) := by simp

theorem Xc_inv_mem (p : ℕ) [Fact p.Prime] : (Xc p)⁻¹ ∈ integers (C p) := by simp

namespace XRoot

variable (xs : XRoot p) (l : ℕ)

def valueBT : BTGauss p l :=
  xs.teich (integers (C p)) (Xc_mem p) l

def invBT : BTGauss p l :=
  xs.inv.teich (integers (C p)) (Xc_inv_mem p) l

theorem mul_invBT : xs.valueBT l * xs.invBT l = 1 :=
  xs.teich_inv _ _ (by simp)

theorem map_valueBT (f : C p →+* C p)
    (hf : Isometry f) (h : f (Xc p) = Xc p) :
    BT.map p l (mapInt f hf) (xs.valueBT l) = XRoot.valueBT (xs.map f h) l :=
  xs.map_teich _ _ (coe_mapInt f hf) ..

variable {l}

theorem lower_valueBT {l' : ℕ} (h : (l' : ℕ∞) ≤ l) :
    BT.lower h (xs.valueBT l) = xs.valueBT l' :=
  xs.lower_teich ..

end XRoot

namespace Probe

variable (σ : Probe p)

def roots (xs : RootsOf p Xd) : XRoot p :=
  xs.map σ.toRingHom (probe_X p σ)

def cyclo (e : Cyclo p D) : Cyclo p (C p) :=
  e.map σ.toRingHom

@[simp] theorem roots_z (xs : RootsOf p Xd) (n) :
    (σ.roots xs).z n = σ (xs.z n) := rfl

@[simp] theorem cyclo_z (e : Cyclo p D) (n) :
    (σ.cyclo e).z n = σ (e.z n) := rfl

theorem bijective_roots : Function.Bijective σ.roots :=
  RootsOf.bijective_map ..

theorem bijective_cyclo : Function.Bijective σ.cyclo :=
  Cyclo.bijective_map ..

theorem valueBT_roots (xs : RootsOf p Xd) (l) :
    (σ.roots xs).valueBT l =
      BT.map p l σ.int (xs.teich σ.point.ring (Side.left.probe_mem σ) l) :=
  (xs.map_teich σ.int σ.toRingHom (fun _ ↦ rfl) ..).symm

theorem invBT_roots (xs : RootsOf p Xd) (l) :
    (σ.roots xs).invBT l =
      BT.map p l σ.int (xs.inv.teich σ.point.ring (Side.right.probe_mem σ) l) := by
  rw [XRoot.invBT, roots, ← RootsOf.map_inv]
  exact (xs.inv.map_teich σ.int σ.toRingHom (fun _ ↦ rfl) ..).symm

theorem t_cyclo (e : Cyclo p D) (L) :
    (σ.cyclo e).t (integers (C p)) L = BT.map p L σ.int (e.t σ.point.ring L) :=
  (e.map_t σ.int σ.toRingHom (fun _ ↦ rfl)).symm

end Probe


namespace Side
open RZ

variable {l : ℕ} (d : Side)

/-- Probe evaluation on PD families. -/
def restriction : PDFamily p d.disc l ⊤ →+* (Probe p → BTGauss p l) :=
  RingHom.pi fun σ ↦ (BT.map p l σ.int).toRingHom.comp
    (BT.inc.toRingHom.comp (Pi.evalRingHom
      (fun v : d.disc ↦ PD p v.val.ring l ⊤) ⟨σ.point,d.probe_mem σ⟩))

theorem restriction_apply (s : PDFamily p d.disc l ⊤) (σ : Probe p) :
    d.restriction s σ =
      BT.map p l σ.int (BT.inc (s ⟨σ.point,d.probe_mem σ⟩)) :=
  rfl

variable (p l) in
/-- Integral probe functions. -/
def whole : Subring (Probe p → BTGauss p l) :=
  (PDAdic.subring p d.disc l).map d.restriction

theorem whole_iff (f : Probe p → BTGauss p l) :
    f ∈ d.whole p l ↔ ∃ s : PDFamily p d.disc l ⊤, PDAdic s ∧ d.restriction s = f :=
  Iff.rfl

theorem whole_zp (c : ℤ_[p]) : algebraMap _ _ c ∈ d.whole p l := by
  refine ⟨_, (PDLocal.zp l ⊤ c).adic, funext fun σ ↦ ?_⟩
  rw [restriction_apply, AlgHom.commutes]
  exact AlgHom.map_algebraMap ..


open Filter

theorem whole_eventually {f : Probe p → BTGauss p l} {n : ℕ}
    (hf : (p : Probe p → BTGauss p l)^n * f ∈ d.whole p l) :
    ∀ᶠ m : ℕ in atTop, (p : Probe p → BTGauss p l)^m * f ∈ d.whole p l := by
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm,pow_add,mul_assoc]
  exact mul_mem (pow_mem (natCast_mem _ _) _) hf

private theorem qp_eventually (c : ℚ_[p]) :
    ∀ᶠ m : ℕ in atTop,
      (p : Probe p → BTGauss p l)^m * algebraMap _ _ c ∈ d.whole p l := by
  obtain ⟨n,a,ha⟩ := (PA.inv_Qp p).clear c
  refine d.whole_eventually (n := n) ?_
  rw [map_natCast] at ha
  rw [← map_natCast (algebraMap ℚ_[p] (Probe p → BTGauss p l)), ← map_pow, ← map_mul, ha,
    ← IsScalarTower.algebraMap_apply]
  exact d.whole_zp a

variable (p l) in
/-- Probe functions extending (after p denominator) as PD sections over the disc. -/
def functions : Subalgebra ℚ (Probe p → BTGauss p l) where
  carrier := {f | ∀ᶠ m : ℕ in atTop, (p : Probe p → BTGauss p l)^m * f ∈ d.whole p l}
  algebraMap_mem' c := by
    rw [IsScalarTower.algebraMap_apply ℚ ℚ_[p]]
    exact d.qp_eventually _
  add_mem' := by
    rintro f g hf hg
    simp only [Set.mem_ofPred_eq] at *
    filter_upwards [hf,hg] with _ hm hm'
    rw [mul_add]
    exact add_mem hm hm'
  mul_mem' := by
    rintro f g hf hg
    simp only [Set.mem_ofPred_eq] at *
    obtain ⟨m,hm⟩ := hf.exists
    obtain ⟨n,hn⟩ := hg.exists
    exact d.whole_eventually (n := m+n) (by rw [pow_add,mul_mul_mul_comm]; exact mul_mem hm hn)

theorem qp_mem (c : ℚ_[p]) : algebraMap _ _ c ∈ d.functions p l :=
  d.qp_eventually c

variable {d} {f : Probe p → BTGauss p l}

theorem mem_of_whole (hf : f ∈ d.whole p l) : f ∈ d.functions p l :=
  d.whole_eventually (n := 0) (by simpa)

theorem clears (hf : f ∈ d.functions p l) :
    ∀ᶠ m : ℕ in atTop, (p : Probe p → BTGauss p l)^m * f ∈ d.whole p l := hf

theorem mem_extend {s : PDFamily p d.disc l ⊤} (hs : PDAdic s) (m : ℕ)
    (h : ∀ σ : Probe p, (p : BTGauss p l)^m * f σ =
      BT.map p l σ.int (BT.inc (s ⟨σ.point,d.probe_mem σ⟩))) :
    f ∈ d.functions p l :=
  d.whole_eventually (n := m) ⟨s,hs,funext fun σ ↦ by
    rw [restriction_apply, Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply, h]⟩

theorem mem_extend' {s : PDFamily p d.disc l ⊤} (hs : PDAdic s)
    (h : ∀ σ : Probe p, f σ =
      BT.map p l σ.int (BT.inc (s ⟨σ.point,d.probe_mem σ⟩))) :
    f ∈ d.functions p l :=
  mem_extend hs 0 (by simpa)

theorem mem_lower {l' : ℕ} (h : (l' : ℕ∞) ≤ l) (hf : f ∈ d.functions p l) :
    (fun σ ↦ BT.lower h (f σ)) ∈ d.functions p l' := by
  obtain ⟨m,s,hs,e⟩ := (clears hf).exists
  refine mem_extend (s := fun v ↦ PD.lower h le_rfl (s v)) ?_ m ?_
  · intro n
    simpa only [PD.proj, PD.lower_lower] using (hs n).lower h le_rfl
  · intro σ
    rw [← BT.lower_inc, ← BT.lower_map, ← restriction_apply, e,
      Pi.mul_apply, map_mul, Pi.pow_apply, Pi.natCast_apply, map_pow, map_natCast]

theorem mem_teich {x : D} (xs : RootsOf p x) (hx : x ∈ regular d.disc)
    (h : ∀ σ : Probe p, f σ =
      BT.map p l σ.int (xs.teich σ.point.ring (hx _ (d.probe_mem σ)) l)) :
    f ∈ d.functions p l := by
  have hs := (PDLocal.teich l ⊤ xs.seq
    (show xs.seq.z 0 ∈ regular d.disc by rw [xs.init]; exact hx)).adic
  exact mem_extend' hs h

theorem valueBT_mem (xs : RootsOf p Xd) :
    (fun σ : Probe p ↦ (σ.roots xs).valueBT l) ∈ left.functions p l :=
  mem_teich xs (fun _ h ↦ h) (fun _ ↦ Probe.valueBT_roots ..)

theorem invBT_mem (xs : RootsOf p Xd) :
    (fun σ : Probe p ↦ (σ.roots xs).invBT l) ∈ right.functions p l :=
  mem_teich xs.inv (fun _ h ↦ h) (fun _ ↦ Probe.invBT_roots ..)

theorem t_mem (d : Side) (e : Cyclo p D) :
    (fun σ : Probe p ↦ (σ.cyclo e).t (integers (C p)) l) ∈ d.functions p l :=
  mem_extend'
    (PDLocal.cyclo_value _ _ (F := fun _ ↦ PD.t _ _) (fun _ _ ↦ PD.map_t ..) e).adic
    (fun σ ↦ by rw [σ.t_cyclo,BT.inc_t]; rfl)

end Side
end PX
end OAI.NumberTheory.Transcendence.Deep
