module

public import OAI.NumberTheory.Transcendence.Geo.Betti.ZoneDiagonal
public import OAI.NumberTheory.Transcendence.Geo.Betti.PD

/-!
# Künneth + diagonal implies Poincaré duality

Integrate out the second variable in both slide identities.
-/

@[expose] public section
noncomputable section

open Set Function TensorProduct

namespace OAI.NumberTheory.Transcendence.Betti.Zone

open Cx

variable {R : Type} [CommRing R]
  {X : Type} [TopologicalSpace X]
  {i k l u v w : ℤ}

local notation "L" => (ContinuousMap.fst : C(X × X, X))
local notation "P" => (ContinuousMap.snd : C(X × X, X))

section

variable {r s r' a : Zone X} {t t' : Zone (X × X)}
  {p : pre (ContinuousMap.fst : C(X×X,X)) r * pre (ContinuousMap.snd : C(X×X,X)) s ≤ t}
  {p' : pre (ContinuousMap.fst : C(X×X,X)) r' * pre (ContinuousMap.snd : C(X×X,X)) s ≤ t'}
  (m : (crossZ R .fst .snd p).Kunneth R)
  (m' : (crossZ R .fst .snd p').Kunneth R)
  (tr : H R s k →ₗ[R] R)

/-- Integration over the second factor. -/
def integrateRight (m : (crossZ R .fst .snd p).Kunneth R)
    (tr : H R s k →ₗ[R] R) (h : i+k=l) : H R t l →ₗ[R] H R r i :=
  (sliceLast.flip tr) ∘ₗ m.component h

lemma integrate_cross (h : i+k=l) (x : H R r i) (y : H R s k) :
    integrateRight m tr h (crossZH _ _ p h x y) = tr y • x := by
  simp [integrateRight,crossZH_apply,m.component_H]

lemma integrate_cross_ne (h : i+k=l) (e : u+v=l) (ne : i ≠ u) (x : H R r u) (y : H R s v) :
    integrateRight m tr h (crossZH _ _ p e x y) = 0 := by
  rw [integrateRight,LinearMap.comp_apply,crossZH_apply,m.component_H_ne _ _ ne,map_zero]

@[elab_as_elim] theorem cross_induction (m : (crossZ R L P p).Kunneth R)
    {motive : H R t l → Prop} (z : H R t l)
    (zero : motive 0)
    (cup : ∀ i k (h : i+k=l) (x : H R r i) (y : H R s k), motive (crossZH _ _ p h x y))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive z := by
  induction z using m.induction_on with
  | zero => exact zero
  | cup i k h x y => exact cup i k h x y
  | add => apply add <;> assumption

lemma first_cross (p' : pre L r' * pre P s ≤ t')
    (e : pre L a * t ≤ t') (f : a*r ≤ r')
    {j : ℤ} (h : i+k=l) (hi : j+i=u) (hl : j+l=v)
    (z : H R a j) (x : H R r i) (y : H R s k) :
    cupZH e hl (pullZH L le_rfl z) (crossZH _ _ p h x y) =
      crossZH _ _ p' (by omega) (cupZH f hi z x) y := by
  rw [crossZH_eq, crossZH_eq, pullZH_cup f (pre_mono L f) L le_rfl le_rfl]
  exact (cupZH_assoc (pre_mono L f) p p' e hi h (by omega)
    (pullZH L le_rfl z) (pullZH L le_rfl x) (pullZH P le_rfl y)).symm

lemma integrate_first (e : pre L a * t ≤ t') (f : a*r ≤ r')
    {j : ℤ} (h : i+k=l) (hi : j+i=u) (hl : j+l=v)
    (z : H R a j) (c : H R t l) :
    integrateRight m' tr (show u+k=v by omega) (cupZH e hl (pullZH L le_rfl z) c) =
      cupZH f hi z (integrateRight m tr h c) := by
  induction c using cross_induction m with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | cup d g hh x y =>
    by_cases ne : i = d
    · subst d; obtain rfl : k=g := by omega
      rw [first_cross p' e f hh hi,integrate_cross,integrate_cross,map_smul]
    · rw [first_cross p' e f hh rfl,integrate_cross_ne,integrate_cross_ne _ _ h hh ne,map_zero]
      omega

lemma second_cross (e : pre P a * t ≤ t) (f : a*s ≤ s)
    {j : ℤ} (h : i+k=l) (hk : j+k=u) (hl : j+l=v)
    (z : H R a j) (x : H R r i) (y : H R s k) :
    cupZH e hl (pullZH P le_rfl z) (crossZH _ _ p h x y) =
      sign (j*i) • crossZH _ _ p (by omega) x (cupZH f hk z y) := by
  have g : pre P a * pre L r * pre P s ≤ t := by
    rw [mul_assoc]; exact (mul_le_mul_right p _).trans e
  have g' : pre L r * pre P a ≤ pre P a * pre L r := (mul_comm ..).le
  rw [crossZH_eq,crossZH_eq,pullZH_cup f (pre_mono P f) P le_rfl le_rfl,
    ← cupZH_assoc le_rfl p g e rfl h (show j+i+k=v by omega),
    ← cupZH_assoc g' (pre_mono P f) g p (show i+j=j+i by omega) hk (show j+i+k=v by omega),
    cupZH_comm le_rfl,
    map_zsmul,LinearMap.smul_apply]

lemma swap_cross {p : pre L r * pre P r ≤ t} (g : pre (τ X) t ≤ t)
    (h : i+k=l) (x : H R r i) (y : H R r k) :
    pullZH _ g (crossZH _ _ p h x y) =
      sign (i*k) • crossZH _ _ p (by omega) y x := by
  rw [pullZH_cross,crossZH_eq,cupZH_comm,crossZH_eq]
  rfl

end

end OAI.NumberTheory.Transcendence.Betti.Zone

namespace OAI.NumberTheory.Transcendence.Betti

open Cx Analytic Zone

variable {R : Type} [Field R]
  {X : Type} [TopologicalSpace X] {i k l : ℤ}

local notation "L" => (ContinuousMap.fst : C(X × X, X))
local notation "P" => (ContinuousMap.snd : C(X × X, X))


namespace CompactPair

variable {U D : Type} [TopologicalSpace U] [TopologicalSpace D] [Plots U]
  {b : C(D, X)} {j : C(U, X)} {d : ℕ}
  (p : CompactPair b j d)
include p

local notation "O" => ord (range j)
local notation "V" => rel (range b)
local notation "M" => mix (range j) (range b)
local notation "N" => rel (comb (range b) (range b))
local notation "n" => 2 * (d : ℤ)

local notation "mM" => pre_mix (range j) (range b)
local notation "mN" => pre_comb (range b) (range b)

lemma zmix_cross (h : i+k=l) (x : H R O i) (y : H R V k) :
    p.zmix (crossZH _ _ mM h x y) =
      relExtCupRightH h (p.zOrd x) (p.zRel y) :=
  p.openPair.readMix_cross p.boundaryPair h x y

def slicePoint (x : U) : relCohom R ((ContinuousMap.id U).prodMap b) l →ₗ[R] relCohom R b l :=
  relPullH R _ _ ((ContinuousMap.const X x).prodMk (.id X))
    ((ContinuousMap.const D x).prodMk (.id D)) rfl l

lemma slicePoint_cross (a : U) (h : i+k=l) (x : H R O i) (y : H R V k) :
    slicePoint a (p.zmix (crossZH _ _ mM h x y)) =
      relCupRightH h (pullH R (.const X a) i (p.zOrd x)) (p.zRel y) := by
  rw [zmix_cross, relExtCupRightH_eq, slicePoint]
  erw [relPullH_relCupRightH, ← pullH_comp_apply, relPullH_comp_apply]
  change relCupRightH h (pullH R (.const X a) i (p.zOrd x))
    (relPullH R b b (.id X) (.id D) rfl k (p.zRel y)) = _
  rw [relPullH_id]; rfl

lemma vu : V * O ≤ V := by rw [mul_comm]; exact p.zone_cov

omit [TopologicalSpace D] [Plots U] p in
lemma oo : O * O ≤ O := (Zone.mul_self _).le

omit [TopologicalSpace D] [Plots U] p in
lemma one_le_o : (1 : Zone X) ≤ O := ord_le_ord (subset_univ _)

def trZ (p : CompactPair b j d) : H R V n →ₗ[R] R :=
  traceMap R b j d ∘ₗ p.zRel.toLinearMap

def pairZ (p : CompactPair b j d) (h : i+k=n) : H R O i →ₗ[R] H R V k →ₗ[R] R :=
  (cupZH p.zone_cov h).compr₂ p.trZ

lemma pairZ_apply (h : i+k=n) (x : H R O i) (y : H R V k) :
    p.pairZ h x y = p.trZ (cupZH p.zone_cov h x y) := rfl

variable (fx : MVFinite X) (fd : MVFinite D)
include fx fd

variable (R) in
lemma kunM : (crossZ R L P mM).Kunneth R :=
  p.openPair.kun_mix p.boundaryPair (kun_compact R b fx fd)

variable (R) in
lemma kunN : (crossZ R L P mN).Kunneth R :=
  p.boundaryPair.kun_comb p.boundaryPair fx fd (fun _ => inferInstance)
    (Or.inr ⟨p.closedEmbedding.isClosed_range,p.closedEmbedding.isClosed_range⟩)

local notation "im" => integrateRight (p.kunM R fx fd) p.trZ
local notation "ic" => integrateRight (p.kunN R fx fd) p.trZ

lemma value_integrate (a : U) (c : H R M n) :
    value a (p.zOrd (im (zero_add _) c)) =
      traceMap R b j d (slicePoint a (p.zmix c)) := by
  induction c using cross_induction (p.kunM R fx fd) with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | cup i k h x y =>
    rw [slicePoint_cross]
    by_cases hi : i=0
    · subst i; obtain rfl : k=n := by omega
      have e : pullH R (.const X a) 0 (p.zOrd x) = constClass X (value a (p.zOrd x)) :=
        value_ext fun z => by rw [value_constClass]; exact value_pull ..
      rw [integrate_cross,e,relCupRightH_constClass,map_smul,value_smul,map_smul,
        smul_eq_mul,mul_comm]
      rfl
    · have := cohom_subsingleton_contractible (X := Unit) (A := R) hi
      have e : pullH R (.const X a) i (p.zOrd x) = 0 := by
        rw [show ContinuousMap.const X a = (ContinuousMap.const Unit a).comp (.const X ()) from rfl,
          pullH_comp_apply, Subsingleton.elim (pullH R (.const Unit a) i (p.zOrd x)) 0,map_zero]
      rw [integrate_cross_ne _ _ _ h (Ne.symm hi),e]; simp

variable (R) in
lemma mass [TracePurity] :
    im (zero_add _) (p.delta R) = relaxH (one_le_o (j := j)) (unitZ R X) := by
  apply p.zOrd.injective
  refine value_ext fun a => ?_
  rw [p.value_integrate fx fd, p.zmix_delta R, slicePoint, p.diagonalClass_fiber R,
    p.traceMap_point R, p.toSupportPair.zOrd_apply]
  erw [readAbs_relax (one_le_o (j := j)) j (fun u => mem_range_self u), readAbs_unit, value_constClass]

lemma slide_integral_left [TracePurity] (x : H R O i) :
    im rfl (cupZH p.rm rfl (pullZH P le_rfl x) (p.delta R)) = x := by
  rw [← p.slide_ord,
    integrate_first (p.kunM R fx fd) _ _ (lm (b := b) (j := j)) (oo (j := j)) (zero_add _) (add_zero i) rfl,
    p.mass R fx fd,cup_relaxH_right,cupZH_unit]

lemma slide_integral_right [TracePurity] (y : H R V k) :
    ic rfl (pullZH _ (flipN (b := b))
      (cupZH p.lc rfl (pullZH L le_rfl y) (p.delta R))) = y := by
  rw [← p.slide_rel,
    integrate_first (p.kunM R fx fd) _ _ p.lc p.vu (zero_add _) (add_zero k) rfl,
    p.mass R fx fd,cup_relaxH_right,cupZH_unit]


omit p fx fd in
lemma sign_sq (i : ℤ) : sign (i*i) = sign i := by
  apply sign_eq_of_even
  rw [show i*i-i = (i-1)*(i-1+1) by ring]
  exact Int.even_mul_succ_self _

lemma slice_left (h : i+k=n) (x : H R O i) (c : H R M n) :
    sliceLast (sign i • (p.kunM R fx fd).component h c) (p.pairZ h x) =
      im rfl (cupZH p.rm rfl (pullZH P le_rfl x) c) := by
  induction c using cross_induction (p.kunM R fx fd) with
  | zero => simp
  | add u v hu hv => simp only [map_add,smul_add,LinearMap.add_apply,hu,hv]
  | cup u v e a y =>
    by_cases ne : i=u
    · subst u; obtain rfl : k=v := by omega
      rw [second_cross _ p.zone_cov e h,sign_sq,map_zsmul (im _),integrate_cross,
        crossZH_apply,(p.kunM R fx fd).component_H,map_zsmul,
        LinearMap.smul_apply,sliceLast_tmul,pairZ_apply]
    · rw [second_cross _ p.zone_cov e rfl,map_zsmul (im _),integrate_cross_ne _ _ _ _ ne,
        crossZH_apply,(p.kunM R fx fd).component_H_ne _ _ ne]
      simp

omit p fx fd in
lemma sign_top (d : ℕ) (i : ℤ) : sign ((2*(d : ℤ))*i) = 1 := by
  rw [mul_assoc,two_mul,sign_add,sign_mul_self]

omit p fx fd in
lemma sign_rev (h : i+k=n) : sign (k*i) = sign i := by
  rw [show k = n-i by omega, sub_mul,sign_sub,sign_top,one_mul,sign_sq]

lemma slice_right (h : i+k=n) (y : H R V k) (c : H R M n) :
    sliceFirst (sign i • (p.kunM R fx fd).component h c) ((p.pairZ h).flip y) =
      ic rfl (pullZH _ (flipN (b := b)) (cupZH p.lc rfl (pullZH L le_rfl y) c)) := by
  rw [map_zsmul,LinearMap.smul_apply]
  induction c using cross_induction (p.kunM R fx fd) with
  | zero => simp
  | add u v hu hv => simp [smul_add,hu,hv]
  | cup u v e x z =>
    by_cases ne : i=u
    · subst u; obtain rfl : k=v := by omega
      rw [first_cross mN _ p.vu e (show k+i=n by omega),swap_cross,sign_top,one_smul,
        integrate_cross,crossZH_apply,(p.kunM R fx fd).component_H,sliceFirst_tmul,
        LinearMap.flip_apply,pairZ_apply,cupZH_comm p.vu,map_zsmul,sign_rev h,
        smul_assoc]
    · rw [first_cross mN _ p.vu e rfl,swap_cross,map_zsmul,integrate_cross_ne,
        crossZH_apply,(p.kunM R fx fd).component_H_ne _ _ ne]
      · simp
      · omega

variable (R) [TracePurity]

theorem inverse_zone (h : i+k=n) :
    IsInverse (p.pairZ h) (sign i • (p.kunM R fx fd).component h (p.delta R)) where
  left x := by rw [p.slice_left fx fd,p.slide_integral_left fx fd]
  right y := by rw [p.slice_right fx fd,p.slide_integral_right fx fd]

theorem inverse_pd (h : i+k=n) :
    IsInverse (dualPair b j d h)
      (sign i • (kun_compact R b fx fd).component h (diagonalClass R b j d)) := by
  rw [← p.zmix_delta R,
    (p.kunM R fx fd).component_naturality (kun_compact R b fx fd)
      (fun _ => p.zOrd.toLinearMap) (fun _ => p.zRel.toLinearMap) p.zmix
      (fun h x y => p.zmix_cross h x y),
    ← map_zsmul]
  refine (p.inverse_zone R fx fd h).map _ _ p.zOrd.surjective p.zRel.surjective ?_
  intro x y
  rw [LinearEquiv.coe_coe,LinearEquiv.coe_coe,dualPair_apply,p.supportCup_zone]
  rfl

end CompactPair

theorem Poincare.assemblyStep [TracePurity] [Purity] [SupportProducts] : Poincare where
  inverse R _ _ _ _ _ _ _ _ _ _ _ p fx fd _ _ h := p.inverse_pd R fx fd h

end OAI.NumberTheory.Transcendence.Betti
