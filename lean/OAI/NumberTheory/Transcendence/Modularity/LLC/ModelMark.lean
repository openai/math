module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Law
public import OAI.NumberTheory.Transcendence.Modularity.LLC.ModelLevel
public import OAI.NumberTheory.Transcendence.Torsion.QZ
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# Full-level markings

Pairs of points on a Weierstrass elliptic curve killed by n, equivalently
an additive map from vectors mod n. We take GL₂ acting on the right on
markings, by the left action on column vectors in the source. This file:

* `Vec`: reduction/inclusion between levels; GL₂ transitivity on surjections.
* `Mark`: base change, level change; fullness (étale-case notion); onto.
* `Lvl.Good`: scope of moduli description for a local ring.

Mark operations (`restrict`, `change`, `map`) compute definitionally
on underlying EC (`restrict_E` etc., not simp lemmas) and marked
points (`restrict_mark` etc., also registered as simp lemmas).
As usual with dependent rewrites exercise some care combining
simplifications of curve projections with point equations in a
single `simp`; if a lemma does not fire this may be why.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC
open Function
open scoped Matrix

abbrev Vec (n : ℕ) := Fin 2 → ZMod n

namespace Vec
variable {m n l : ℕ}

/-- Reduction. -/
def reduce (h : m ∣ n) : Vec n →+ Vec m where
  toFun x i := ZMod.castHom h _ (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add ..

lemma reduce_apply (h : m ∣ n) (x : Vec n) (i) : reduce h x i = (x i).cast := rfl

lemma reduce_surjective (h : m ∣ n) : Surjective (reduce h) := by
  intro x
  choose v hv using fun i => ZMod.ringHom_surjective (ZMod.castHom h (ZMod m)) (x i)
  exact ⟨v, funext hv⟩

/-- Inclusion of level vectors (multiply by n/m). -/
def inc (h : m ∣ n) : Vec m →+ Vec n where
  toFun x i := QZ.toLevel m n h (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add ..

lemma inc_apply (h : m ∣ n) (x : Vec m) (i) :
    inc h x i = QZ.toLevel m n h (x i) := rfl

@[simp] lemma inc_reduce (h : m ∣ n) (x : Vec n) :
    inc h (reduce h x) = (n / m) • x := by
  funext i
  rw [inc_apply, reduce_apply, Pi.smul_apply]
  obtain ⟨z,hz⟩ := ZMod.intCast_surjective (x i)
  rw [← hz, ZMod.cast_intCast h, QZ.toLevel_intCast, nsmul_eq_mul, mul_comm]

lemma order (x : Vec n) : n • x = 0 := by
  funext i
  simp [nsmul_eq_mul]

section
variable [NeZero n]

lemma inc_injective (h : m ∣ n) : Injective (inc h) := by
  have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) h⟩
  intro x y e
  funext i
  simpa [inc_apply] using congrArg (QZ.ofZMod n) (congrFun e i)

@[simp] lemma inc_refl (x : Vec n) : inc (dvd_refl n) x = x := by
  funext i
  apply QZ.injective_ofZMod
  simp [inc_apply]

@[simp] lemma inc_inc (h : m ∣ n) (g : l ∣ m) (x : Vec l) :
    inc h (inc g x) = inc (g.trans h) x := by
  have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) h⟩
  have : NeZero l := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne m) g⟩
  funext i
  apply QZ.injective_ofZMod
  simp [inc_apply]

lemma mem_range_inc (h : m ∣ n) (x : Vec n) :
    x ∈ Set.range (inc h) ↔ m • x = 0 := by
  have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) h⟩
  constructor
  · rintro ⟨y,rfl⟩
    rw [← map_nsmul, order, map_zero]
  · intro hx
    have hp : m • (QZ.ofZMod n ∘ x) = 0 := by
      funext i
      simpa only [Pi.smul_apply, Pi.zero_apply, map_nsmul, map_zero, comp_apply] using
        congrArg (QZ.ofZMod n) (congrFun hx i)
    obtain ⟨y,hy⟩ := QZ.exists_ofZMod_vec hp
    refine ⟨y, ?_⟩
    funext i
    apply QZ.injective_ofZMod
    rw [inc_apply, QZ.ofZMod_toLevel]
    exact congrFun hy i

end

lemma reduce_mulVec (h : m ∣ n) (a : Matrix (Fin 2) (Fin 2) (ZMod n)) (x : Vec n) :
    reduce h (a *ᵥ x) = (a.map (ZMod.castHom h (ZMod m))) *ᵥ reduce h x :=
  funext fun i => RingHom.map_mulVec (ZMod.castHom h (ZMod m)) a x i

lemma mulVec_inc (h : m ∣ n) (a : Matrix (Fin 2) (Fin 2) (ZMod n)) (x : Vec m) :
    a *ᵥ inc h x = inc h ((a.map (ZMod.castHom h (ZMod m))) *ᵥ x) := by
  obtain ⟨y,rfl⟩ := reduce_surjective h x
  rw [← reduce_mulVec, inc_reduce, inc_reduce, Matrix.mulVec_smul]

/-- Standard basis vector. -/
def e (i : Fin 2) : Vec n := Pi.single i 1

lemma reduce_e (h : m ∣ n) (i : Fin 2) : reduce h (e i) = e i := by
  funext j
  change ZMod.castHom h (ZMod m) (e i j) = _
  simp [e, Pi.single_apply]

lemma inc_e (h : m ∣ n) (i : Fin 2) : inc h (e i) = (n / m) • e i := by
  rw [← reduce_e h, inc_reduce]

lemma decomp (x : Vec n) : x 0 • e 0 + x 1 • e 1 = x := by
  funext i
  fin_cases i <;> simp [e]

lemma decomp_int (x : Vec n) : ∃ i j : ℤ, i • e 0 + j • e 1 = x := by
  obtain ⟨i,hi⟩ := ZMod.intCast_surjective (x 0)
  obtain ⟨j,hj⟩ := ZMod.intCast_surjective (x 1)
  refine ⟨i, j, ?_⟩
  simpa only [← hi, ← hj, Int.cast_smul_eq_zsmul] using decomp x

lemma map_apply {G : Type*} [AddCommGroup G] [NeZero n] (f : Vec n →+ G) (x : Vec n) :
    f x = (x 0).val • f (e 0) + (x 1).val • f (e 1) := by
  rw [← map_nsmul, ← map_nsmul, ← map_add]
  simp only [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_zmod_val, decomp]

variable {G : Type*} [AddCommGroup G]

lemma map_ext (f g : Vec n →+ G) (h : ∀ i, f (e i) = g (e i)) : f = g := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨i,j,rfl⟩ := decomp_int x
  simp only [map_add, map_zsmul, h]

def lift1 (p : G) (hp : n • p = 0) : ZMod n →+ G :=
  ZMod.lift _ ⟨AddMonoidHom.mk' (fun i => i • p) (fun _ _ => add_smul ..), by simp [hp]⟩

private lemma lift1_one (p : G) (hp : n • p = 0) : lift1 p hp 1 = p := by
  rw [← Int.cast_one]
  simp [lift1, -Int.cast_one]

/-- Build an additive map on vectors from images of basis. -/
def lift (p : Fin 2 → G) (hp : ∀ i, n • p i = 0) : Vec n →+ G :=
  AddMonoidHom.mk' (fun x => lift1 _ (hp 0) (x 0) + lift1 _ (hp 1) (x 1))
    (by simp; intros; abel)

@[simp] lemma lift_e (p : Fin 2 → G) (hp : ∀ i, n • p i = 0) (i) :
    lift p hp (e i) = p i := by
  fin_cases i <;> simp [lift, e, lift1_one]

/-! ## Transitivity on surjections

Suppose we want lifts `x,y` under `f` of the two generators
from `g`, with `det(x,y)` a unit. It suffices to solve avoiding any one
maximal ideal by CRT. If impossible then all these determinants vanish
mod this ideal. Bilinearity shows then all determinants vanish mod it,
a contradiction.
-/

private def pairing (I : Ideal (ZMod n)) (x : Vec n) : Vec n →+ ZMod n ⧸ I :=
  AddMonoidHom.mk' (fun y => Ideal.Quotient.mk I (x 0 * y 1 - x 1 * y 0)) (by
    intro _ _; rw [← map_add]; congr 1; simp; ring)

private lemma pair_flip (I : Ideal (ZMod n)) {x y : Vec n}
    (h : pairing I y x = 0) : pairing I x y = 0 := by
  simp only [pairing, AddMonoidHom.mk'_apply] at *
  rw [show x 0 * y 1 - x 1 * y 0 = -(y 0 * x 1 - y 1 * x 0) by ring, map_neg, h, neg_zero]

private lemma span_test {H : Type*} [AddCommGroup H]
    {f g : Vec n →+ G} (eq : Set.range f = Set.range g) (b : Vec n →+ H)
    {x y : Vec n} (hx : f x = g (e 0)) (hy : f y = g (e 1))
    (bx : b x = 0) (by' : b y = 0) (anchor : Vec n)
    (hz : ∀ z, f z = f anchor → b z = 0)
    (v : Vec n) : b v = 0 := by
  obtain ⟨w,he⟩ := eq.le (Set.mem_range_self v)
  obtain ⟨i,j,rfl⟩ := decomp_int w
  have h := hz (anchor + (v - (i • x + j • y))) (by
    rw [map_add, map_sub, map_add, map_zsmul, map_zsmul, hx, hy, ← map_zsmul, ← map_zsmul,
      ← map_add, he, sub_self, add_zero])
  rwa [map_add, map_sub, map_add, map_zsmul, map_zsmul, hz anchor rfl,
    bx, by', smul_zero, smul_zero, zero_add, zero_add, sub_zero] at h

private lemma solve_one {f g : Vec n →+ G} (eq : Set.range f = Set.range g)
    (I : Ideal (ZMod n)) (hI : I ≠ ⊤) :
    ∃ x y, f x = g (e 0) ∧ f y = g (e 1) ∧ pairing I x y ≠ 0 := by
  obtain ⟨a,ha⟩ := eq.ge (Set.mem_range_self (e 0))
  obtain ⟨b,hb⟩ := eq.ge (Set.mem_range_self (e 1))
  by_contra! h
  have self (x) : pairing I x x = 0 := by simp [pairing, mul_comm]
  have h0 (x) (hx : f x = g (e 0)) (v) : pairing I v x = 0 :=
    pair_flip I (span_test eq _ hx hb (self x) (h _ _ hx hb) b
      (fun _ he => h _ _ hx (he.trans hb)) v)
  have h1 (v) : pairing I v b = 0 :=
    pair_flip I (span_test eq _ ha hb (h0 a ha b) (self b) a
      (fun _ he => h0 _ (he.trans ha) b) v)
  have := span_test eq (pairing I (e 0)) ha hb (h0 a ha _) (h1 _) a
    (fun _ he => h0 _ (he.trans ha) _) (e 1)
  have hnt : Nontrivial (ZMod n ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  simp [pairing, e] at this

private abbrev Maxes (n : ℕ) := {I : Ideal (ZMod n) // I.IsMaximal}

private lemma paste [NeZero n] (f : Vec n →+ G) (v : Vec n)
    (x : Maxes n → Vec n) (h : ∀ i, f (x i) = f v) :
    ∃ w : Vec n, f w = f v ∧ ∀ i j,
      Ideal.Quotient.mk i.val (w j) = Ideal.Quotient.mk i.val (x i j) := by
  classical
  let := Fintype.ofFinite (Maxes n)
  have cop : Pairwise (IsCoprime on (Subtype.val : Maxes n → _)) := by
    intro i j h
    exact Ideal.isCoprime_iff_sup_eq.mpr (i.2.coprime_of_ne j.2 (Subtype.coe_injective.ne h))
  have (i : Maxes n) : ∃ r : ℤ, ∀ j : Maxes n, (r : ZMod n ⧸ j.val) = if i = j then 1 else 0 := by
    obtain ⟨r,hr⟩ := Ideal.quotientInfToPiQuotient_surj cop (fun j => if i = j then 1 else 0)
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨r,rfl⟩ := ZMod.intCast_surjective r
    refine ⟨r, fun j => ?_⟩
    rw [← map_intCast (Ideal.Quotient.mk j.val)]
    exact congrFun hr j
  choose r hr using this
  refine ⟨v + ∑ i, r i • (x i - v), ?_, ?_⟩
  · simp only [map_add, map_sum, map_zsmul, map_sub, h, sub_self, smul_zero,
      Finset.sum_const_zero, add_zero]
  · intro i j
    simp [Finset.sum_apply, hr]

/-- Right `GL₂`-transitivity on maps with given image. -/
theorem exists_GL [NeZero n] (f g : Vec n →+ G) (eq : Set.range f = Set.range g) :
    ∃ a : GL (Fin 2) (ZMod n), ∀ v, f (a.val *ᵥ v) = g v := by
  choose x y x0 y1 h using fun i : Maxes n => solve_one eq i.val i.2.ne_top
  obtain ⟨v,hv⟩ := eq.ge (Set.mem_range_self (e 0))
  obtain ⟨w,hw⟩ := eq.ge (Set.mem_range_self (e 1))
  obtain ⟨u,fu,ux⟩ := paste f v x (fun i => (x0 i).trans hv.symm)
  obtain ⟨z,fz,zy⟩ := paste f w y (fun i => (y1 i).trans hw.symm)
  let a := Matrix.of (fun i j => ![u,z] j i)
  have ha : IsUnit a := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    change IsUnit (u 0 * z 1 - z 0 * u 1)
    rw [mul_comm (z 0)]
    by_contra H
    obtain ⟨I,hI,hmem⟩ := exists_max_ideal_of_mem_nonunits H
    let i : Maxes n := ⟨I,hI⟩
    apply h i
    have hzero : Ideal.Quotient.mk i.val _ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    simpa only [pairing, AddMonoidHom.mk'_apply, map_sub, map_mul, ux, zy] using hzero
  refine ⟨ha.unit, DFunLike.congr_fun (map_ext (f.comp a.mulVecLin.toAddMonoidHom) g ?_)⟩
  intro i
  change f (a *ᵥ Pi.single i 1) = _
  rw [Matrix.mulVec_single_one]
  fin_cases i
  · exact fu.trans hv
  · exact fz.trans hw

theorem GL_surjective [NeZero n] (h : m ∣ n) :
    Surjective (Matrix.GeneralLinearGroup.map (n := Fin 2) (ZMod.castHom h (ZMod m))) := by
  intro a
  obtain ⟨b,hb⟩ := exists_GL (reduce h)
    (a.val.mulVecLin.toAddMonoidHom.comp (reduce h)) (by
      rw [Set.range_eq_univ.mpr (reduce_surjective h)]
      exact (Set.range_eq_univ.mpr
        ((Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_,a.val_inv⟩).comp
        (reduce_surjective h))).symm)
  refine ⟨b, Units.ext ?_⟩
  ext i j
  have h' : reduce h (b.val *ᵥ e j) = a.val *ᵥ reduce h (e j) := hb _
  rw [reduce_mulVec, reduce_e, e, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h'
  exact congrFun h' i

end Vec

/-- Elliptic curve marked at level n, with no condition on the marking. -/
structure Mark (n : ℕ) (R : Type) [CommRing R] where
  E : EC R
  mark : Vec n →+ E.Pt

variable {n m l : ℕ} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace Mark

lemma ext {α β : Mark n R} (he : α.E = β.E)
    (h : ∀ v, (α.mark v).val = (β.mark v).val) : α = β := by
  rcases α with ⟨E,p⟩
  rcases β with ⟨F,q⟩
  change E = F at he
  subst F
  exact congrArg _ (AddMonoidHom.ext fun v => EC.Pt.ext (h v))

@[simp]
lemma mk_inj (E : EC R) (p q : Vec n →+ E.Pt) : mk E p = mk E q ↔ p = q := by
  simp

variable (α : Mark n R)

/-- Postcompose. -/
@[implicit_reducible]
def post {F : EC S} (f : α.E.Pt →+ F.Pt) : Mark n S :=
  ⟨F, f.comp α.mark⟩

lemma post_E {F : EC S} (f : α.E.Pt →+ F.Pt) : (α.post f).E = F := rfl
@[simp] lemma post_mark {F : EC S} (f : α.E.Pt →+ F.Pt) (v) : (α.post f).mark v = f (α.mark v) := rfl

/-- Base change. -/
@[implicit_reducible]
def map (f : R →+* S) : Mark n S := α.post (α.E.mapPt f)

lemma map_E (f : R →+* S) : (α.map f).E = α.E.map f := rfl
@[simp] lemma map_mark (f : R →+* S) (v) :
    (α.map f).mark v = (α.mark v).map f := rfl

@[simp] lemma map_id : α.map (RingHom.id R) = α :=
  ext rfl (fun _ => by simp)

lemma map_map (f : R →+* S) (g : S →+* T) :
    (α.map f).map g = α.map (g.comp f) :=
  ext rfl (fun _ => by simp)

lemma map_injective {f : R →+* S} (hf : Injective f) :
    Injective (fun α : Mark n R => α.map f) := by
  rintro ⟨E,p⟩ ⟨F,q⟩ h
  have : E = F := EC.map_injective hf (congrArg Mark.E h)
  subst F
  apply (mk_inj ..).mpr
  apply AddMonoidHom.ext
  intro v
  apply EC.Pt.map_injective hf
  exact EC.Pt.ext (congrArg (fun β => (β.mark v).val) h)

/-- Premark by an additive map. -/
@[implicit_reducible]
def pre (f : Vec m →+ Vec n) : Mark m R := ⟨α.E, α.mark.comp f⟩

lemma pre_E (f : Vec m →+ Vec n) : (α.pre f).E = α.E := rfl

@[simp] lemma pre_mark (f : Vec m →+ Vec n) (v) :
    (α.pre f).mark v = α.mark (f v) := rfl

lemma map_pre (f : Vec m →+ Vec n) (g : R →+* S) :
    (α.pre f).map g = (α.map g).pre f := rfl

/-- Restrict marking to lower level. -/
@[implicit_reducible]
def restrict (h : m ∣ n) : Mark m R := α.pre (Vec.inc h)

lemma restrict_E (h : m ∣ n) : (α.restrict h).E = α.E := rfl

@[simp] lemma restrict_mark (h : m ∣ n) (v) :
    (α.restrict h).mark v = α.mark (Vec.inc h v) := rfl

lemma restrict_mark_reduce (h : m ∣ n) (v) :
    (α.restrict h).mark (Vec.reduce h v) = (n / m) • α.mark v := by
  rw [restrict_mark, Vec.inc_reduce, map_nsmul]

lemma map_restrict (h : m ∣ n) (g : R →+* S) :
    (α.restrict h).map g = (α.map g).restrict h := rfl

@[simp] lemma restrict_refl [NeZero n] : α.restrict (dvd_refl n) = α :=
  ext rfl (fun _ => by simp)

@[simp] lemma restrict_restrict [NeZero n] (h : m ∣ n) (g : l ∣ m) :
    (α.restrict h).restrict g = α.restrict (g.trans h) :=
  ext rfl (fun _ => by simp)

/-- Change marking by matrix. -/
@[implicit_reducible]
def change (g : GL (Fin 2) (ZMod n)) : Mark n R :=
  α.pre g.val.mulVecLin.toAddMonoidHom

lemma change_E (g : GL (Fin 2) (ZMod n)) : (α.change g).E = α.E := rfl

@[simp] lemma change_mark (g : GL (Fin 2) (ZMod n)) (v) :
    (α.change g).mark v = α.mark (g.val *ᵥ v) := rfl

lemma map_change (g : GL (Fin 2) (ZMod n)) (f : R →+* S) :
    (α.change g).map f = (α.map f).change g := rfl

@[simp] lemma change_one : α.change 1 = α :=
  ext rfl (fun _ => by simp)

lemma change_change (g g' : GL (Fin 2) (ZMod n)) :
    (α.change g).change g' = α.change (g * g') :=
  ext rfl (fun _ => by simp)

lemma restrict_change (g : GL (Fin 2) (ZMod n)) (h : m ∣ n) :
    (α.change g).restrict h =
      (α.restrict h).change (Matrix.GeneralLinearGroup.map (ZMod.castHom h _) g) :=
  ext rfl (fun _ => by simp only [restrict_mark, change_mark, Vec.mulVec_inc]; rfl)

lemma killed (v) : n • α.mark v = 0 := by
  rw [← map_nsmul, Vec.order, map_zero]

/-- Full in the étale sense: injective fiberwise. -/
def Full : Prop := ∀ v, v ≠ 0 → (α.mark v).IsAff

/-- Surjective on n-torsion of R-points. Mainly for algebraically closed fields. -/
def Onto : Prop := ∀ P : α.E.Pt, n • P = 0 → ∃ v, α.mark v = P

lemma full_field {k : Type} [Field k] (α : Mark n k) :
    α.Full ↔ Injective α.mark := by
  simp only [Full, EC.Pt.isAff_iff, injective_iff_map_eq_zero α.mark]
  exact forall_congr' (fun _ => not_imp_not)

lemma full_map_iff [IsLocalRing R] [IsLocalRing S] (f : R →+* S) [IsLocalHom f] :
    (α.map f).Full ↔ α.Full := by
  simp only [Full, map_mark, EC.Pt.isAff_map_iff f]

lemma full_residue [IsLocalRing R] :
    α.Full ↔ Injective (α.map (IsLocalRing.residue R)).mark := by
  rw [← full_field, full_map_iff]

variable {α}

namespace Full

lemma map (ha : α.Full) (f : R →+* S) : (α.map f).Full :=
  fun v hv => (ha v hv).map f

lemma injective [Nontrivial R] (ha : α.Full) : Injective α.mark :=
  (injective_iff_map_eq_zero α.mark).mpr (fun v => not_imp_not.mp fun hv => (ha v hv).ne_zero)

lemma restrict [NeZero n] (ha : α.Full) (h : m ∣ n) : (α.restrict h).Full :=
  fun _ hv => ha _ (by simpa using (Vec.inc_injective h).ne hv)

lemma change (ha : α.Full) (g : GL (Fin 2) (ZMod n)) : (α.change g).Full :=
  fun _ hv => ha _ (by simpa using (Matrix.mulVec_injective_of_isUnit g.isUnit).ne hv)

end Full

namespace Onto

lemma range (ha : α.Onto) : Set.range α.mark = {P | n • P = 0} :=
  Set.ext (fun P => ⟨by rintro ⟨v,rfl⟩; exact α.killed v, ha P⟩)

lemma change (ha : α.Onto) (g : GL (Fin 2) (ZMod n)) : (α.change g).Onto := by
  intro P hP
  obtain ⟨v,hv⟩ := ha P hP
  refine ⟨g⁻¹.val *ᵥ v, ?_⟩
  rw [change_mark, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  exact hv

lemma restrict (ha : α.Onto) (h : m ∣ n)
    (surj : Surjective (fun P : α.E.Pt => (n / m) • P)) :
    (α.restrict h).Onto := by
  intro P hP
  obtain ⟨Q,hQ⟩ := surj P
  change (n / m) • Q = P at hQ
  obtain ⟨v,rfl⟩ := ha Q (by rwa [← hQ, ← mul_smul, Nat.mul_div_cancel' h] at hP)
  exact ⟨_, (α.restrict_mark_reduce h v).trans hQ⟩

lemma of_map (f : R →+* S) (hf : Injective f) (ha : (α.map f).Onto) : α.Onto := by
  intro P hP
  obtain ⟨v,hv⟩ := ha (P.map f) (by simpa using congrArg (fun Q => EC.Pt.map Q f) hP)
  exact ⟨v, EC.Pt.map_injective hf hv⟩

lemma exists_change [NeZero n] {β : Mark n R}
    (ha : α.Onto) (hb : β.Onto) (hE : α.E = β.E) :
    ∃ g, α.change g = β := by
  rcases α with ⟨E,p⟩
  rcases β with ⟨F,q⟩
  change E = F at hE
  subst F
  obtain ⟨g,hg⟩ := Vec.exists_GL p q (ha.range.trans hb.range.symm)
  exact ⟨g, ext rfl (fun v => congrArg EC.Pt.val (hg v))⟩

end Onto
end Mark

/-! ## Auxiliary levels 4 and 5 -/

namespace Lvl

/-- Some auxiliary level 4 or 5 divides `m` and is invertible.
For local rings of residue characteristic q this is `Safe q`. -/
def Good (m : Lvl) (R : Type*) [CommRing R] : Prop :=
  ∃ d : ℕ, (d = 4 ∨ d = 5) ∧ d ∣ (m : ℕ) ∧ IsUnit (d : R)


section
variable {A B : Type*} [CommRing A] [CommRing B] {a b : Lvl}

lemma Good.map (h : a.Good A) (f : A →+* B) : a.Good B :=
  let ⟨d,h1,h2,h3⟩ := h
  ⟨d,h1,h2,by simpa using h3.map f⟩

lemma Good.mono (h : a.Good A) (hab : a ≤ b) : b.Good A :=
  let ⟨d,h1,h2,h3⟩ := h
  ⟨d,h1,dvd_trans h2 hab,h3⟩

lemma good_of_unit (hu : IsUnit ((a : ℕ) : A)) : a.Good A := by
  obtain ⟨d,h1,h2⟩ : ∃ d : ℕ, (d = 4 ∨ d = 5) ∧ d ∣ (a : ℕ) :=
    a.neat.elim (fun h => ⟨_,.inl rfl,h⟩) (fun h => ⟨_,.inr rfl,h⟩)
  refine ⟨d,h1,h2,?_⟩
  obtain ⟨k,hk⟩ := h2
  rw [hk, Nat.cast_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

lemma good_rat (a : Lvl) (A : Type*) [CommRing A] [Algebra ℚ A] : a.Good A := by
  apply good_of_unit
  simpa using (isUnit_iff_ne_zero.mpr ((Nat.cast_ne_zero (R := ℚ)).mpr a.ne)).map (algebraMap ℚ A)

variable [IsLocalRing A] {q : Nat.Primes}

lemma isUnit_of_residue (hq : ¬ IsUnit ((q : ℕ) : A)) {d : ℕ} :
    IsUnit (d : A) ↔ ¬ (q : ℕ) ∣ d := by
  refine ⟨fun hu hd => hq (isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) hu), fun hd => ?_⟩
  obtain ⟨x,y,h⟩ : IsCoprime ((q : ℕ) : A) d := by
    simpa using (q.prop.coprime_iff_not_dvd.mpr hd).isCoprime.map (Int.castRingHom A)
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one h with h|h
  · exact (hq (isUnit_of_mul_isUnit_right h)).elim
  · exact isUnit_of_mul_isUnit_right h

lemma good_iff_safe (hq : ¬ IsUnit ((q : ℕ) : A)) : a.Good A ↔ Safe q a := by
  unfold Good Safe
  simp only [isUnit_of_residue hq, or_and_right, exists_or, exists_eq_left]

lemma Safe.good (h : Safe q a) (hq : ¬ IsUnit ((q : ℕ) : A)) : a.Good A :=
  (good_iff_safe hq).mpr h

lemma Safe.away_unit (h : Safe q a) (hq : ¬ IsUnit ((q : ℕ) : A)) :
    IsUnit ((h.away : ℕ) : A) :=
  (isUnit_of_residue hq).mpr h.not_dvd_away

end

end Lvl
end OAI.NumberTheory.Transcendence.Modularity.LLC
