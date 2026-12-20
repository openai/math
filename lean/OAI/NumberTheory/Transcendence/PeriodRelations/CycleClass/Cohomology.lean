module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Total
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.BundleFormula
public import OAI.NumberTheory.Transcendence.Geo.Cycle.Chow

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Function
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

def SP {k : Type} [CommRing k] (X : SchFT k) : Prop :=
  Smooth X.π ∧ IsProjective X.π

namespace Coh

universe u

variable {k : Type} [Field k]

section

variable {R : Type} [CommRing R]
variable (H : Coh.{u} k R)

/-- Cycle class operator type. -/
abbrev Cl := ∀ (X : SchFT k) (r : ℕ), X.Cycles r →+ H.g X (2*r)

abbrev Trace := ∀ (X : SchFT k), H.Total X →ₗ[R] R

end

variable {E : Type} [Field E] (H : Coh.{u} k E)

section

variable (cl : H.Cl) (X : SchFT k)

def classes (r : ℕ) : AddSubgroup (H.g X (2*r)) where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ ∃ Z, cl X r Z = n • x}
  zero_mem' := ⟨1, by decide, 0, by rw [map_zero, smul_zero]⟩
  neg_mem' := by
    rintro x ⟨n,hn,Z,hZ⟩
    exact ⟨n, hn, -Z, by rw [map_neg, hZ, smul_neg]⟩
  add_mem' := by
    rintro x y ⟨m,hm,Z,hZ⟩ ⟨n,hn,W,hW⟩
    exact ⟨m*n, Nat.mul_pos hm hn, n • Z + m • W, by
      rw [map_add, map_nsmul, map_nsmul, hZ, hW, ← mul_smul, ← mul_smul,
        mul_comm n m, smul_add]⟩

def alg : AddSubgroup (H.Total X) :=
  AddSubgroup.closure {z | ∃ r : ℕ, ∃ x ∈ H.classes cl X r, z = H.incl X _ x}

lemma mem_classes (r : ℕ) (x : H.g X (2*r)) :
    x ∈ H.classes cl X r ↔ ∃ n : ℕ, 0 < n ∧ ∃ Z, cl X r Z = n • x := Iff.rfl

lemma cl_mem_classes (r : ℕ) (Z : X.Cycles r) :
    cl X r Z ∈ H.classes cl X r :=
  ⟨1, by decide, Z, (one_smul _ _).symm⟩

variable {H cl X} {r : ℕ}

lemma incl_mem_alg {x : H.g X (2*r)} (hx : x ∈ H.classes cl X r) :
    H.incl X _ x ∈ H.alg cl X :=
  AddSubgroup.subset_closure ⟨r, x, hx, rfl⟩

lemma proj_mem_classes {x : H.Total X} (hx : x ∈ H.alg cl X) (r : ℕ) :
    H.proj X (2*r) x ∈ H.classes cl X r := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨s,y,hy,rfl⟩ := hx
    obtain rfl | h := eq_or_ne s r
    · rwa [proj_incl]
    · rw [proj_incl_ne _ _ (by omega)]
      exact AddSubgroup.zero_mem _
  | zero => simp
  | add _ _ _ _ h g => rw [map_add]; exact AddSubgroup.add_mem _ h g
  | neg _ _ h => rw [map_neg]; exact AddSubgroup.neg_mem _ h

lemma supported_of_mem_alg {x : H.Total X} (hx : x ∈ H.alg cl X) :
    H.supportedIn X (fun i => ∃ r : ℕ, i = 2*r) x := by
  change x ∈ (H.supported X (fun i => ∃ r : ℕ, i = 2*r)).toAddSubgroup
  refine ((AddSubgroup.closure_le (H.supported X _).toAddSubgroup).mpr ?_) hx
  rintro _ ⟨r,y,_,rfl⟩
  exact H.supportedIn_incl X ⟨r,rfl⟩ _

lemma incl_mem_alg_iff (x : H.g X (2*r)) :
    H.incl X _ x ∈ H.alg cl X ↔ x ∈ H.classes cl X r :=
  ⟨fun h => by simpa using proj_mem_classes h r, incl_mem_alg⟩

@[elab_as_elim] lemma algInduction {p : H.Total X → Prop} (x : H.Total X)
    (hx : x ∈ H.alg cl X)
    (incl : ∀ (r : ℕ) (y) (_ : y ∈ H.classes cl X r), p (H.incl X _ y))
    (add : ∀ y z, y ∈ H.alg cl X → z ∈ H.alg cl X → p y → p z → p (y+z)) :
    p x := by
  suffices p x ∧ p (-x) from this.1
  induction hx using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨r,y,hy,rfl⟩ := h
    rw [← map_neg]
    exact ⟨incl r y hy, incl r (-y) (AddSubgroup.neg_mem _ hy)⟩
  | zero =>
    rw [neg_zero, and_self]
    simpa only [map_zero] using incl 0 0 (AddSubgroup.zero_mem _)
  | add y z hy hz ih jh =>
    rw [neg_add]
    exact ⟨add y z hy hz ih.1 jh.1, add (-y) (-z)
      (AddSubgroup.neg_mem _ hy) (AddSubgroup.neg_mem _ hz) ih.2 jh.2⟩
  | neg _ _ ih => rw [neg_neg]; exact ih.symm

lemma classes_rat [CharZero E] (q : ℚ) {x : H.g X (2*r)} (hx : x ∈ H.classes cl X r) :
    (q : E) • x ∈ H.classes cl X r := by
  obtain ⟨n,hn,Z,hZ⟩ := hx
  refine ⟨n*q.den, Nat.mul_pos hn q.den_pos, q.num • Z, ?_⟩
  have h : (q.den : E) * q = q.num := by exact_mod_cast q.den_mul_eq_num
  rw [map_zsmul, hZ, mul_smul, ← Nat.cast_smul_eq_nsmul E q.den,
      ← mul_smul (q.den : E), h, Int.cast_smul_eq_zsmul, smul_comm]

lemma alg_rat [CharZero E] (q : ℚ) {x : H.Total X} (hx : x ∈ H.alg cl X) :
    (q : E) • x ∈ H.alg cl X := by
  refine algInduction x hx ?_ ?_
  · intro r y hy
    rw [← map_smul]
    exact incl_mem_alg (classes_rat q hy)
  · intro _ _ _ _ h g; rw [smul_add]; exact AddSubgroup.add_mem _ h g

end

variable {X Y Z : SchFT k}

/-- External product. Here and below we allow the two arrows to be arbitrary
rather than fixed product projections. When they do exhibit a product, we
use the `IsPullback` condition on underlying schemes. -/
def cross (f : Z ⟶ X) (g : Z ⟶ Y) :
    H.Total X ⊗[E] H.Total Y →ₗ[E] H.Total Z :=
  TensorProduct.lift ((LinearMap.mul E _).compl₁₂ (H.pullTotal f) (H.pullTotal g))

@[simp] lemma cross_tmul (f : Z ⟶ X) (g : Z ⟶ Y) (x : H.Total X) (y : H.Total Y) :
    H.cross f g (x ⊗ₜ y) = H.pullTotal f x * H.pullTotal g y := rfl

variable (tr : H.Trace)

/-- Poincaré pairing out of a trace. -/
def pairing (X : SchFT k) : H.Total X →ₗ[E] Module.Dual E (H.Total X) :=
  (LinearMap.mul E _).compr₂ (tr X)

@[simp] lemma pairing_apply (x y : H.Total X) : H.pairing tr X x y = tr X (x*y) := rfl

open Classical in
/-- Pushforward via Poincaré duality. -/
def push (f : X ⟶ Y) : H.Total X →ₗ[E] H.Total Y :=
  if h : Bijective (H.pairing tr Y) then
    (LinearEquiv.ofBijective _ h).symm.toLinearMap ∘ₗ
      (H.pullTotal f).dualMap ∘ₗ H.pairing tr X
  else 0

lemma push_spec (f : X ⟶ Y) (h : Bijective (H.pairing tr Y))
    (x : H.Total X) (y : H.Total Y) :
    tr Y (H.push tr f x * y) = tr X (x * H.pullTotal f y) := by
  let e := LinearEquiv.ofBijective _ h
  rw [push, dite_eq_left h]
  exact LinearMap.congr_fun (e.apply_symm_apply ((H.pullTotal f).dualMap (H.pairing tr X x))) y

structure Duality : Prop where
  finite {X : SchFT k} (hx : SP X) : Module.Finite E (H.Total X)
  perfect {X : SchFT k} (hx : SP X) : Bijective (H.pairing tr X)
  kunneth {X Y Z : SchFT k} (hx : SP X) (hy : SP Y)
      (f : Z ⟶ X) (g : Z ⟶ Y) (sq : IsPullback f.hom g.hom X.π Y.π) :
    Bijective (H.cross f g)
  trace_prod {X Y Z : SchFT k} (hx : SP X) (hy : SP Y)
      (f : Z ⟶ X) (g : Z ⟶ Y) (sq : IsPullback f.hom g.hom X.π Y.π)
      (x : H.Total X) (y : H.Total Y) :
    tr Z (H.pullTotal f x * H.pullTotal g y) = tr X x * tr Y y
  trace_partition {X : SchFT k} (hx : SP X) {ι : Type} [Fintype ι] {U : ι → SchFT k}
      (f : ∀ i, U i ⟶ X) (hf : Partition (fun i => (f i).hom)) (x : H.Total X) :
    tr X x = ∑ i, tr (U i) (H.pullTotal (f i) x)
  trace_off {X : SchFT k} (hx : SP X) {d : ℕ} (hd : SmoothOfRelativeDimension d X.π)
      {i : ℤ} (hi : i ≠ 2*d) (x : H.g X i) :
    tr X (H.incl X _ x) = 0

variable {tr}

structure Theory (c : H.C1) (cl : H.Cl) (tr : H.Trace) : Prop
    extends BundleFormula H c SP, Duality H tr where
  h0 {X : SchFT k} (hx : SP X) (conn : ConnectedSpace X.X) :
    Bijective (fun a : E => a • H.one X)
  trace_pt {X : SchFT k} (hx : SP X) {r : ℕ} (x : X.X) (h : Order.coheight x = r)
      (closed : IsClosed ({x} : Set X.X)) :
    tr X (H.incl X _ (cl X r (.prime x h))) = 1
  alg_one {X : SchFT k} (hx : SP X) : (1 : H.Total X) ∈ H.alg cl X
  alg_c1 {X : SchFT k} (hx : SP X) (L : X.X.Line) :
    H.incl X 2 (c X L) ∈ H.alg cl X
  alg_mul {X : SchFT k} (hx : SP X) {x y} (h : x ∈ H.alg cl X) (g : y ∈ H.alg cl X) :
    x * y ∈ H.alg cl X
  alg_pull {X Y : SchFT k} (hx : SP X) (hy : SP Y) (f : X ⟶ Y)
      {y} (h : y ∈ H.alg cl Y) : H.pullTotal f y ∈ H.alg cl X
  alg_push {X Y : SchFT k} (hx : SP X) (hy : SP Y) (f : X ⟶ Y)
      {x} (h : x ∈ H.alg cl X) : H.push tr f x ∈ H.alg cl Y
  trace_alg {X : SchFT k} (hx : SP X) {x} (h : x ∈ H.alg cl X) :
    ∃ q : ℚ, tr X x = (q : E)

variable {H}

namespace Duality

variable (D : H.Duality tr)
include D

lemma finite_g (hx : SP X) (i : ℤ) : Module.Finite E (H.g X i) := by
  have := D.finite hx
  exact Module.Finite.of_surjective (H.proj X i) fun x => ⟨_,H.proj_incl X x⟩

lemma ext_left (hx : SP X) {x y : H.Total X}
    (h : ∀ z, tr X (x*z) = tr X (y*z)) : x = y :=
  (D.perfect hx).1 (LinearMap.ext h)

lemma ext_right (hx : SP X) {x y : H.Total X}
    (h : ∀ z, tr X (z*x) = tr X (z*y)) : x = y := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff E]
  intro l
  rw [map_sub, sub_eq_zero]
  obtain ⟨z,rfl⟩ := (D.perfect hx).2 l
  exact h z

lemma trace_push_mul (hy : SP Y) (f : X ⟶ Y) (x : H.Total X) (y : H.Total Y) :
    tr Y (H.push tr f x * y) = tr X (x * H.pullTotal f y) :=
  H.push_spec tr f (D.perfect hy) x y

variable {d : ℕ} {i j : ℤ} (hx : SP X) (hd : SmoothOfRelativeDimension d X.π)
include hx hd

lemma trace_eq_top (x : H.Total X) :
    tr X x = tr X (H.incl X (2*d) (H.proj X _ x)) := by
  induction x using Total.induction with
  | zero => simp
  | add _ _ h g => simp only [map_add]; exact congrArg₂ _ h g
  | incl i x =>
    obtain rfl | hi := eq_or_ne i (2*d)
    · rw [proj_incl]
    · simp [D.trace_off hx hd hi, hi]

lemma trace_incl_mul (e : i+j=2*d) (x : H.g X i) (y : H.Total X) :
    tr X (H.incl X _ x * y) =
      tr X (H.incl X _ (H.cup X e x (H.proj X j y))) := by
  rw [D.trace_eq_top hx hd, H.proj_incl_mul X e]

lemma trace_mul_incl (e : i+j=2*d) (x : H.Total X) (y : H.g X j) :
    tr X (x * H.incl X _ y) =
      tr X (H.incl X _ (H.cup X e (H.proj X i x) y)) := by
  rw [D.trace_eq_top hx hd, H.proj_mul_incl X e]

lemma perfect_g (e : i+j=2*d) :
    Bijective ((H.cup X e).compr₂ (tr X ∘ₗ H.incl X _)) := by
  constructor
  · intro x y h
    refine H.incl_injective X _ (D.ext_left hx fun z => ?_)
    rw [D.trace_incl_mul hx hd e, D.trace_incl_mul hx hd e]
    exact LinearMap.congr_fun h (H.proj X _ z)
  · intro l
    obtain ⟨x,hx'⟩ := (D.perfect hx).2 (l ∘ₗ H.proj X _)
    refine ⟨H.proj X _ x, LinearMap.ext fun y => ?_⟩
    have h := LinearMap.congr_fun hx' (H.incl X _ y)
    rw [pairing_apply, D.trace_mul_incl hx hd e, LinearMap.comp_apply, proj_incl] at h
    exact h

/-- Pushforward respects the grading with the usual shift. -/
lemma push_incl {d' : ℕ} (hy : SP Y) (hd' : SmoothOfRelativeDimension d' Y.π)
    (f : X ⟶ Y) (e : i - 2*d + 2*d'=j) (x : H.g X i) :
    ∃ y : H.g Y j, H.push tr f (H.incl X i x) = H.incl Y j y := by
  refine ⟨H.proj Y j (H.push tr f (H.incl X i x)), D.ext_left hy fun z => ?_⟩
  let m := 2*(d:ℤ)-i
  have h : j+m=2*d' := by omega
  have h' : i+m=2*d := by omega
  rw [D.trace_incl_mul hy hd' h, ← D.trace_mul_incl hy hd' h,
    D.trace_push_mul hy, D.trace_push_mul hy,
    D.trace_incl_mul hx hd h', D.trace_incl_mul hx hd h',
    proj_pullTotal, pullTotal_incl, proj_incl]

end Duality

/-! ## Functoriality -/

namespace Duality

variable (D : H.Duality tr) (hl : H.Law SP)
include D hl

lemma trace_push (hx : SP X) (hy : SP Y) (f : X ⟶ Y) (x : H.Total X) :
    tr Y (H.push tr f x) = tr X x := by
  simpa [hl.pullTotal_one hx hy] using D.trace_push_mul hy f x 1

lemma push_pull (hx : SP X) (hy : SP Y) (f : X ⟶ Y) (x : H.Total X) (y : H.Total Y) :
    H.push tr f (x * H.pullTotal f y) = H.push tr f x * y :=
  D.ext_left hy fun z => by
    rw [D.trace_push_mul hy, mul_assoc, mul_assoc, D.trace_push_mul hy, hl.pullTotal_mul hx hy]

lemma push_id (hx : SP X) : H.push tr (𝟙 X) = LinearMap.id :=
  LinearMap.ext fun _ => D.ext_left hx fun z => by
    rw [D.trace_push_mul hx, hl.pullTotal_id hx]
    rfl

lemma push_comp (hx : SP X) (hy : SP Y) (hz : SP Z) (f : X ⟶ Y) (g : Y ⟶ Z) :
    H.push tr (f ≫ g) = H.push tr g ∘ₗ H.push tr f :=
  LinearMap.ext fun _ => D.ext_left hz fun z => by
    rw [D.trace_push_mul hz, LinearMap.comp_apply, D.trace_push_mul hz,
      D.trace_push_mul hy, hl.pullTotal_comp hx hy hz]
    rfl

lemma push_snd (hx : SP X) (hy : SP Y) (hz : SP Z)
    (f : Z ⟶ X) (g : Z ⟶ Y) (sq : IsPullback f.hom g.hom X.π Y.π)
    (x : H.Total X) (y : H.Total Y) :
    H.push tr g (H.pullTotal f x * H.pullTotal g y) = tr X x • y :=
  D.ext_left hy fun z => by
    rw [D.trace_push_mul hy, mul_assoc, ← hl.pullTotal_mul hz hy,
      D.trace_prod hx hy f g sq, smul_mul_assoc, map_smul, smul_eq_mul]

end Duality

/-! ## Top degree -/

namespace Theory

variable {c : H.C1} {cl : H.Cl} (T : H.Theory c cl tr)
include T

lemma high (hx : SP X) {d : ℕ} (hd : SmoothOfRelativeDimension d X.π)
    {i : ℤ} (hi : 2*d < i) : Subsingleton (H.g X i) := by
  have := T.neg hx (show 2*(d:ℤ)-i < 0 by omega)
  exact (T.toDuality.perfect_g hx hd (show i+(2*d-i)=2*d by omega)).1.subsingleton

lemma trace_top (hx : SP X) (conn : ConnectedSpace X.X)
    {d : ℕ} (hd : SmoothOfRelativeDimension d X.π) :
    Bijective (tr X ∘ₗ H.incl X (2*d)) := by
  let e : E ≃ₗ[E] H.g X 0 :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton E _ (H.one X)) (T.h0 hx conn)
  have ee : e 1 = H.one X := one_smul E (H.one X)
  have h := T.toDuality.perfect_g hx hd (add_zero _)
  constructor
  · intro x y he
    refine h.1 (LinearMap.ext fun z => ?_)
    obtain ⟨a,rfl⟩ := (T.h0 hx conn).2 z
    simpa using congrArg (a • ·) he
  · intro a
    obtain ⟨x,hx⟩ := h.2 (a • e.symm.toLinearMap)
    refine ⟨x,?_⟩
    have he : e.symm (H.one X) = 1 := by rw [← ee, e.symm_apply_apply]
    simpa [he] using LinearMap.congr_fun hx (H.one X)

end Theory

end Coh
end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
