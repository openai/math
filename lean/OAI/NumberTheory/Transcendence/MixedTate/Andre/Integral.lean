module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lattice
public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Integral markings

* Torus parametrization and continuity
* Rigidity in families
* Change of marking and level
* Reachability relation via continuation on connected opens
-/

@[expose] public section
noncomputable section

open Topology Filter Matrix
open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp.Mark

variable {S : Scheme.{0}} {A : AGp S} {s : S.pt ℂ} {n : Type*}

/-- Parametrization by real vectors. -/
def param (m : A.Mark s n) : (n → ℝ) →+ A.pt s :=
  (A.exp s).comp m.real.toLinearMap.toAddMonoidHom

/-- Standard compact torus (as additive group). -/
abbrev Torus (n : Type*) := n → AddCircle (1 : ℝ)

def mkTorus : (n → ℝ) →+ Torus n where
  toFun x i := (x i : AddCircle (1 : ℝ))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem isOpenQuotientMap_mkTorus : IsOpenQuotientMap (mkTorus (n := n)) :=
  IsOpenQuotientMap.piMap (f := fun _ => ((↑) : ℝ → AddCircle (1 : ℝ)))
    (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)

theorem mkTorus_eq_zero {x : n → ℝ} :
    mkTorus x = 0 ↔ ∃ v : n → ℤ, (fun i => (v i : ℝ)) = x := by
  rw [funext_iff]
  change (∀ i, (x i : AddCircle (1 : ℝ)) = 0) ↔ _
  simp only [AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one, Classical.skolem,
    ← funext_iff]

section Param
variable (m : A.Mark s n) (h : m.Integral)
include h

theorem param_eq_zero {x : n → ℝ} : m.param x = 0 ↔ mkTorus x = 0 :=
  mem_lattice.symm.trans ((h x).trans mkTorus_eq_zero.symm)

theorem param_eq_param {x y : n → ℝ} :
    m.param x = m.param y ↔ mkTorus x = mkTorus y := by
  rw [← sub_eq_zero, ← map_sub, param_eq_zero m h, map_sub, sub_eq_zero]

def torusMap : Torus n →+ A.pt s :=
  mkTorus.liftOfSurjective isOpenQuotientMap_mkTorus.surjective
    ⟨m.param, fun _ => (m.param_eq_zero h).mpr⟩

theorem torusMap_mkTorus (x : n → ℝ) :
    m.torusMap h (mkTorus x) = m.param x := by
  simp [torusMap]

end Param

section
variable [ExpTheory] (m : A.Mark s n) (good : A.Good) (h : m.Integral)

theorem continuous_param [_root_.Finite n] : Continuous m.param :=
  (A.continuous_exp s).comp m.real.toLinearMap.continuous_of_finiteDimensional

include good

theorem param_surjective : Function.Surjective m.param :=
  (good.exp_surjective s).comp m.real.surjective

def torus : Torus n ≃+ A.pt s :=
  AddEquiv.ofBijective (m.torusMap h) <| by
    constructor
    · intro x y
      obtain ⟨x,rfl⟩ := isOpenQuotientMap_mkTorus.surjective x
      obtain ⟨y,rfl⟩ := isOpenQuotientMap_mkTorus.surjective y
      rw [torusMap_mkTorus, torusMap_mkTorus]
      exact (m.param_eq_param h).mp
    · intro x
      obtain ⟨w,rfl⟩ := m.param_surjective good x
      exact ⟨_,m.torusMap_mkTorus h w⟩

theorem torus_cast (x : n → ℝ) : m.torus good h (mkTorus x) = m.param x :=
  m.torusMap_mkTorus h x

variable [_root_.Finite n]

theorem continuous_torus : Continuous (m.torus good h) := by
  rw [isOpenQuotientMap_mkTorus.isQuotientMap.continuous_iff]
  simpa only [Function.comp_def, torus_cast] using m.continuous_param

theorem continuous_torus_symm : Continuous (m.torus good h).symm :=
  (Continuous.homeoOfEquivCompactToT2 (f := (m.torus good h).toEquiv)
    (m.continuous_torus good h)).symm.continuous

end

/-- Continuity of a marking over a family, expressed by joint continuity
of its exponential parametrization. -/
def Joint {X : Type*} [TopologicalSpace X] {b : X → S.pt ℂ}
    (m : ∀ x, A.Mark (b x) n) : Prop :=
  Continuous fun z : X × (n → ℝ) => ((m z.1).param z.2).val

namespace Joint

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {b : X → S.pt ℂ} {m : ∀ x, A.Mark (b x) n}
  (h : Joint m)
include h

lemma comp {g : Y → X} (hg : Continuous g) : Joint (fun y => m (g y)) :=
  (show Continuous _ from h).comp ((hg.comp continuous_fst).prodMk continuous_snd)

section

variable [ExpTheory] (good : A.Good) (hi : ∀ x, (m x).Integral)

lemma torus :
    Continuous fun z : X × Torus n => ((m z.1).torus good (hi _) z.2).val := by
  rw [(IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mkTorus).isQuotientMap.continuous_iff]
  change Continuous fun z : X × (n → ℝ) =>
    ((m z.1).torus good (hi _) (mkTorus z.2)).val
  simp only [torus_cast]
  exact h

variable [T2Space (A.alg.X.pt ℂ)]

lemma torus_symm {f : ∀ x, A.pt (b x)} (hf : Continuous (fun x => (f x).val)) :
    Continuous (fun x => ((m x).torus good (hi _)).symm (f x)) := by
  have c : IsClosed {z : X × Torus n | z.2 = ((m z.1).torus good (hi _)).symm (f z.1)} := by
    simp only [AddEquiv.eq_symm_apply, pt.ext_iff]
    exact isClosed_eq (h.torus good hi) (hf.comp continuous_fst)
  rw [continuous_iff_isClosed]
  intro u hu
  convert isClosedMap_fst_of_compactSpace _ (c.inter (hu.preimage continuous_snd)) using 1
  ext x
  simp
  exact (exists_eq_left (p := fun v => v ∈ u)).symm

include good hi
lemma level_const [PreconnectedSpace X] {f : ∀ x, A.pt (b x)}
    (hf : Continuous (fun x => (f x).val))
    {k : ℕ} (pos : 0 < k) (hk : ∀ x, k • f x = 0)
    {v : n → ℝ} {x : X} (eq : (m x).param v = f x) (y : X) :
    (m y).param v = f y := by
  rw [← torus_cast _ good (hi x), ← AddEquiv.eq_symm_apply] at eq
  rw [← torus_cast _ good (hi y), ← AddEquiv.eq_symm_apply, eq]
  let g (x : X) := ((m x).torus good (hi x)).symm (f x)
  have hz (x) : k • g x = 0 := by unfold g; rw [← map_nsmul, hk, map_zero]
  funext j
  have fin : (Set.range fun z => g z j).Finite := by
    refine (AddCircle.finite_torsion (1 : ℝ) pos).subset ?_
    rintro _ ⟨z,rfl⟩
    exact congrFun (hz z) j
  have pre := isPreconnected_range ((continuous_apply j).comp (h.torus_symm good hi hf))
  exact pre.isDiscrete_iff_subsingleton.mp fin.isDiscrete ⟨x,rfl⟩ ⟨y,rfl⟩

end
end Joint

section Rigidity

variable [ExpTheory] (good : A.Good)

private lemma eq_of_close (m m' : A.Mark s n) (h : m.Integral) (h' : m'.Integral)
    (c : ℝ) (hc : ∀ v : Torus n, ∀ i,
      ((m.torus good h).symm (m'.torus good h' v) - v) i ≠ (c : AddCircle (1 : ℝ))) :
    m = m' := by
  apply Mark.ext
  apply LinearEquiv.ext
  intro v
  let d := m.real.symm (m'.real v)
  rw [← LinearEquiv.eq_symm_apply]
  suffices e : d - v = 0 from (sub_eq_zero.mp e).symm
  funext i
  change (d - v) i = 0
  by_contra hn
  let k := c / (d - v) i
  have eq : (m.torus good h).symm (m'.torus good h' (mkTorus (k • v))) =
      mkTorus (k • d) := by
    rw [AddEquiv.symm_apply_eq, torus_cast, torus_cast]
    change A.exp s (m'.real (k • v)) = A.exp s (m.real (k • d))
    rw [map_smul, map_smul m.real, show m.real d = _ from m.real.apply_symm_apply _]
  apply hc (mkTorus (k • v)) i
  rw [eq, ← map_sub, ← smul_sub]
  change ((k * (d - v) i : ℝ) : AddCircle (1 : ℝ)) = _
  rw [show k * (d - v) i = c from div_mul_cancel₀ _ hn]

include good in
theorem Joint.eventually_eq [_root_.Finite n] {X : Type*} [TopologicalSpace X]
    [T2Space (A.alg.X.pt ℂ)]
    {b : X → S.pt ℂ} {m m' : ∀ x, A.Mark (b x) n} (h : Joint m) (h' : Joint m')
    (hi : ∀ x, (m x).Integral) (hi' : ∀ x, (m' x).Integral)
    {x : X} (eq : m x = m' x) :
    ∀ᶠ y in 𝓝 x, m y = m' y := by
  let c := ((1/2 : ℝ) : AddCircle (1 : ℝ))
  have hc : c ≠ 0 :=
    mt (AddCircle.coe_eq_zero_iff_of_mem_Ico (by constructor <;> norm_num)).mp (by norm_num)
  let f (z : X × Torus n) :=
    ((m z.1).torus good (hi _)).symm ((m' z.1).torus good (hi' _) z.2) - z.2
  have cf : Continuous f :=
    ((h.comp continuous_fst).torus_symm good (fun _ => hi _) (h'.torus good hi')).sub
      continuous_snd
  have fx (v) : f (x,v) = 0 := by simp [f, eq]
  have hev : ∀ᶠ y in 𝓝 x, ∀ i v, f (y,v) i ≠ c := by
    refine eventually_all.mpr fun i => ?_
    have cl := isClosedMap_fst_of_compactSpace _ <|
      isClosed_eq ((continuous_apply i).comp cf) (continuous_const (y := c))
    apply (cl.isOpen_compl.eventually_mem ?_).mono <;> simp [fx, Ne.symm hc]
  exact hev.mono fun y hy => eq_of_close good _ _ (hi y) (hi' y) (1/2) fun v i => hy i v

end Rigidity

section Change

variable [Fintype n] [DecidableEq n]
variable (m : A.Mark s n) (M : (Matrix n n ℤ)ˣ)

lemma changeZ_aux {R : Type*} [Ring R] :
    M.val.map (Int.castRingHom R) * M⁻¹.val.map (Int.castRingHom R) = 1 := by
  rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]

def changeZ : A.Mark s n :=
  m.change _ _ (changeZ_aux M) (by simpa only [inv_inv] using changeZ_aux (R := ℚ) M⁻¹)

lemma changeZ_rep :
    (m.changeZ M).Rep m LinearMap.id (M.val.map (Int.castRingHom ℚ)) :=
  change_rep ..

lemma changeZ_real (x) :
    (m.changeZ M).real x = m.real (M.val.map (Int.castRingHom ℝ) *ᵥ x) := by
  rw [changeZ, change_real]
  congr 2

lemma changeZ_param (x) :
    (m.changeZ M).param x = m.param (M.val.map (Int.castRingHom ℝ) *ᵥ x) :=
  congrArg (A.exp s) (changeZ_real ..)

lemma changeZ_inv :
    (m.changeZ M).changeZ M⁻¹ = m := by
  apply Mark.ext
  apply LinearEquiv.ext
  intro x
  rw [changeZ_real, changeZ_real, mulVec_mulVec, changeZ_aux, one_mulVec]

lemma Joint.changeZ {X : Type*} [TopologicalSpace X] {b : X → S.pt ℂ}
    {m : ∀ x, A.Mark (b x) n} (h : Joint m) : Joint fun x => (m x).changeZ M := by
  simp only [Joint, changeZ_param]
  exact (show Continuous _ from h).comp (continuous_fst.prodMk
    (continuous_const.matrix_mulVec continuous_snd))

lemma changeZ_real_int (x : n → ℤ) :
    (m.changeZ M).real (fun i => x i) = m.real (fun i => (M.val *ᵥ x) i) := by
  rw [changeZ_real]
  exact congrArg m.real (funext fun i => ((Int.castRingHom ℝ).map_mulVec _ _ i).symm)

lemma Integral.changeZ {m : A.Mark s n} (h : m.Integral) : (m.changeZ M).Integral := by
  intro v
  constructor
  · intro hv
    rw [changeZ_real] at hv
    obtain ⟨x,hx⟩ := (h _).mp hv
    refine ⟨M⁻¹.val *ᵥ x, (m.changeZ M).real.injective ?_⟩
    rw [changeZ_real_int, mulVec_mulVec, Units.mul_inv, one_mulVec, hx, changeZ_real]
  · rintro ⟨x,rfl⟩
    rw [changeZ_real_int]
    exact h.real_int_mem _

theorem exists_changeZ (m' : A.Mark s n) (h : m.Integral) (h' : m'.Integral) :
    ∃ M, m.changeZ M = m' := by
  let f := (m'.int h').trans (m.int h).symm
  let M : (Matrix n n ℤ)ˣ := {
    val := LinearMap.toMatrix' f.toLinearMap
    inv := LinearMap.toMatrix' f.symm.toLinearMap
    val_inv := by rw [← LinearMap.toMatrix'_comp]; simp
    inv_val := by rw [← LinearMap.toMatrix'_comp]; simp }
  have he (x : n → ℤ) :
      (m.changeZ M).real (fun i => x i) = m'.real (fun i => x i) := by
    rw [changeZ_real_int, ← int_apply _ h, ← int_apply _ h']
    simp [M, LinearMap.toMatrix'_mulVec, f]
  refine ⟨M, Mark.ext (LinearEquiv.ext fun x => ?_)⟩
  rw [real_sum, real_sum m']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← real_single, ← real_single]
  have eq : (fun j => (((Pi.single i 1 : n → ℤ) j : ℤ) : ℝ)) = Pi.single i 1 := by
    ext
    simp [Pi.single_apply]
  rw [← eq, he]

theorem mod_eq_one (h : m.Integral) {k : ℕ} (pos : 0 < k)
    (agree : ∀ i, (m.changeZ M).param ((k : ℝ)⁻¹ • Pi.single i 1) =
      m.param ((k : ℝ)⁻¹ • Pi.single i 1)) :
    M.val.map (Int.castRingHom (ZMod k)) = 1 := by
  have nz : (k : ℝ) ≠ 0 := by positivity
  rw [← Matrix.map_one (n := n) (Int.castRingHom (ZMod k)) (map_zero _) (map_one _)]
  ext i j
  specialize agree j
  rw [changeZ_param, mulVec_smul, ← sub_eq_zero, ← map_sub, ← smul_sub, param_eq_zero m h,
    mkTorus_eq_zero] at agree
  obtain ⟨v,hv⟩ := agree
  have e : (k : ℤ) * v i = M.val i j - (1 : Matrix n n ℤ) i j := by
    have := congrFun hv i
    apply_fun ((↑) : ℤ → ℝ)
    · simpa [Pi.single_apply, Matrix.one_apply, eq_inv_mul_iff_mul_eq₀ nz] using this
    · exact Int.cast_injective
  rw [map_apply, map_apply, ← sub_eq_zero, ← map_sub, ← e, _root_.map_mul]
  simp

end Change

/-! ## Continuation in families -/

variable {X : Type*} [TopologicalSpace X]

structure Patch (A : AGp S) (b : X → S.pt ℂ) (n : Type*) where
  U : Set X
  isOpen : IsOpen U
  mark (x : U) : A.Mark (b x.val) n
  integral (x) : (mark x).Integral
  joint : Joint mark

namespace Patch
variable {b : X → S.pt ℂ} (p q : Patch A b n)

def restr {V : Set X} (h : IsOpen V) (sub : V ⊆ p.U) : Patch A b n where
  U := V
  isOpen := h
  mark x := p.mark (Set.inclusion sub x)
  integral _ := p.integral _
  joint := p.joint.comp (continuous_inclusion sub)

def changeZ [Fintype n] [DecidableEq n] (M : (Matrix n n ℤ)ˣ) : Patch A b n where
  U := p.U
  isOpen := p.isOpen
  mark x := (p.mark x).changeZ M
  integral x := (p.integral x).changeZ M
  joint := p.joint.changeZ M

lemma eventually_eq [ExpTheory] [_root_.Finite n] [T2Space (A.alg.X.pt ℂ)]
    (good : A.Good) {x : p.U} (hx : x.val ∈ q.U) (eq : p.mark x = q.mark ⟨x.val,hx⟩) :
    ∀ᶠ y in 𝓝 x, ∃ h : y.val ∈ q.U, p.mark y = q.mark ⟨y.val,h⟩ := by
  let V : Set p.U := Subtype.val ⁻¹' q.U
  let g (y : V) : q.U := ⟨y.val.val,y.property⟩
  let z : V := ⟨x,hx⟩
  have op : IsOpen V := q.isOpen.preimage continuous_subtype_val
  have cg : Continuous g :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have e : Filter.map Subtype.val (𝓝 z) = 𝓝 x :=
    op.isOpenEmbedding_subtypeVal.map_nhds_eq z
  rw [← e, eventually_map]
  exact (Joint.eventually_eq good (p.joint.comp continuous_subtype_val)
    (q.joint.comp cg) (fun _ => p.integral _) (fun _ => q.integral _) (x := z) eq).mono
      fun y hy => ⟨y.property,hy⟩

end Patch

/-- Two markings are related by continuation (in particular both are integral). -/
inductive Reach (b : X → S.pt ℂ) :
    ∀ {x : X}, A.Mark (b x) n → ∀ {y : X}, A.Mark (b y) n → Prop where
  | refl {x} (m : A.Mark (b x) n) (hi : m.Integral) : Reach b m m
  | patch (p : Patch A b n) (hc : IsPreconnected p.U) (x y : p.U) :
      Reach b (p.mark x) (p.mark y)
  | trans {x y z} {m : A.Mark (b x) n} {m' : A.Mark (b y) n} {m'' : A.Mark (b z) n}
      (h : Reach b m m') (h' : Reach b m' m'') : Reach b m m''

variable {b : X → S.pt ℂ} {x y : X} {m : A.Mark (b x) n} {m' : A.Mark (b y) n}

namespace Reach

lemma symm (h : Reach b m m') : Reach b m' m := by
  induction h with
  | refl _ hi => exact .refl _ hi
  | patch p hc _ _ => exact .patch p hc _ _
  | trans _ _ ih ih' => exact ih'.trans ih

lemma integral (h : Reach b m m') : m'.Integral := by
  induction h with
  | refl _ hi => exact hi
  | patch p => exact p.integral _
  | trans _ _ _ ih => exact ih

lemma propagate (h : Reach b m m') (P : ∀ x, A.Mark (b x) n → Prop)
    (step : ∀ p : Patch A b n, IsPreconnected p.U → ∀ x y : p.U,
      P _ (p.mark x) → P _ (p.mark y)) :
    P x m → P y m' := by
  induction h with
  | refl => exact id
  | patch p hc _ _ => exact step p hc _ _
  | trans _ _ ih ih' => exact ih' ∘ ih

lemma changeZ [Fintype n] [DecidableEq n] (h : Reach b m m') (M : (Matrix n n ℤ)ˣ) :
    Reach b (m.changeZ M) (m'.changeZ M) := by
  induction h with
  | refl _ hi => exact .refl _ (hi.changeZ M)
  | patch p hc x y => exact .patch (p.changeZ M) hc x y
  | trans _ _ ih ih' => exact ih.trans ih'

variable [ExpTheory] [T2Space (A.alg.X.pt ℂ)]

theorem level (good : A.Good) (h : Reach b m m')
    {f : ∀ x, A.pt (b x)} (hf : Continuous (fun x => (f x).val))
    {k : ℕ} (pos : 0 < k) (hk : ∀ x, k • f x = 0) {v : n → ℝ} :
    m.param v = f x → m'.param v = f y := by
  refine h.propagate (fun x m => m.param v = f x) ?_
  intro p hc x y eq
  have := Subtype.preconnectedSpace hc
  exact p.joint.level_const good p.integral (hf.comp continuous_subtype_val) pos
    (fun _ => hk _) eq y

end Reach

section Germ

/-- Property holds identically on some patch through the mark. -/
def Germ (P : ∀ x, A.Mark (b x) n → Prop) (x) (m : A.Mark (b x) n) : Prop :=
  ∃ (p : Patch A b n) (hx : x ∈ p.U), p.mark ⟨x,hx⟩ = m ∧ ∀ y : p.U, P _ (p.mark y)

lemma Germ.holds {P : ∀ x, A.Mark (b x) n → Prop} (h : Germ P x m) : P x m :=
  let ⟨_,hx,e,h⟩ := h
  e ▸ h ⟨x,hx⟩

theorem Reach.germ [ExpTheory] [_root_.Finite n] [T2Space (A.alg.X.pt ℂ)]
    (good : A.Good) (h : Reach b m m') (P : ∀ x, A.Mark (b x) n → Prop)
    (loc : ∀ x (m : A.Mark (b x) n), m.Integral →
      ∃ (p : Patch A b n) (hx : x ∈ p.U), p.mark ⟨x,hx⟩ = m ∧
        ∀ z : p.U, (∀ᶠ y in 𝓝 z, P _ (p.mark y)) → ∀ y : p.U, P _ (p.mark y)) :
    Germ P x m → Germ P y m' := by
  refine h.propagate (Germ P) ?_
  intro q hc x y
  have := Subtype.preconnectedSpace hc
  suffices c : IsLocallyConstant (fun z : q.U => Germ P _ (q.mark z)) from
    (c.apply_eq_of_preconnectedSpace x y).mp
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z
  obtain ⟨p,hz,e,hp⟩ := loc _ _ (q.integral z)
  have iff (w : p.U) : Germ P _ (p.mark w) ↔ ∀ y : p.U, P _ (p.mark y) := by
    refine ⟨?_, fun a => ⟨p,w.property,rfl,a⟩⟩
    rintro ⟨r,hw,ew,hr⟩
    refine hp w ?_
    filter_upwards [p.eventually_eq r good hw ew.symm]
    rintro v ⟨hv,he⟩
    rw [he]
    exact hr ⟨_,hv⟩
  filter_upwards [q.eventually_eq p good hz e.symm]
  rintro v ⟨hv,he⟩
  rw [he, ← e, iff ⟨_,hv⟩, iff ⟨_,hz⟩]

end Germ

section Exists

def Covers (A : AGp S) (b : X → S.pt ℂ) (n : Type*) : Prop :=
  ∀ x : X, ∃ p : Patch A b n, IsPreconnected p.U ∧ x ∈ p.U

variable [Fintype n]

lemma Covers.through (c : Covers A b n) (hi : m.Integral) :
    ∃ (p : Patch A b n) (hx : x ∈ p.U),
      IsPreconnected p.U ∧ p.mark ⟨x,hx⟩ = m := by
  classical
  obtain ⟨p,hc,hx⟩ := c x
  obtain ⟨M,e⟩ := exists_changeZ (p.mark ⟨x,hx⟩) m (p.integral _) hi
  exact ⟨p.changeZ M,hx,hc,e⟩

lemma Patch.reach (p : Patch A b n) (hc : IsPreconnected p.U)
    (hx : x ∈ p.U) (hi : m.Integral) (hy : y ∈ p.U) :
    ∃ m' : A.Mark (b y) n, Reach b m m' := by
  classical
  obtain ⟨M,e⟩ := exists_changeZ (p.mark ⟨x,hx⟩) m (p.integral _) hi
  rw [← e]
  exact ⟨_, (Reach.patch p hc ⟨x,hx⟩ ⟨y,hy⟩).changeZ M⟩

variable [PreconnectedSpace X]

theorem Covers.exists_reach (c : Covers A b n) (hi : m.Integral) (y : X) :
    ∃ m' : A.Mark (b y) n, Reach b m m' := by
  let P y := ∃ m' : A.Mark (b y) n, Reach b m m'
  suffices lc : IsLocallyConstant P from
    (lc.apply_eq_of_preconnectedSpace x y).mp ⟨m, .refl m hi⟩
  rw [IsLocallyConstant.iff_exists_open]
  intro z
  obtain ⟨p,hc,hz⟩ := c z
  have step : ∀ u ∈ p.U, ∀ v ∈ p.U, P u → P v := by
    rintro u hu v hv ⟨m,h⟩
    obtain ⟨m',h'⟩ := p.reach hc hu h.integral hv
    exact ⟨m', h.trans h'⟩
  exact ⟨p.U,p.isOpen,hz, fun _ hw => propext ⟨step _ hw _ hz,step _ hz _ hw⟩⟩

end Exists

lemma finrank_eq_card [Fintype n] (m : A.Mark s n) :
    Module.finrank ℝ (A.Lie s) = Fintype.card n := by
  rw [← m.real.finrank_eq]
  simp

theorem covers_of_local [ExpTheory] [PreconnectedSpace X] (av : A.AbVar)
    (loc : ∀ x (n : Type) [Fintype n], (∃ m : A.Mark (b x) n, m.Integral) →
      ∃ p : Patch A b n, IsPreconnected p.U ∧ x ∈ p.U)
    {n : Type} [Fintype n] (m : A.Mark (b x) n) :
    Covers A b n := by
  let f y := Module.finrank ℝ (A.Lie (b y))
  have lc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_exists_open]
    intro z
    obtain ⟨p,_,hz⟩ := loc z _ (av.exists_mark _)
    exact ⟨p.U,p.isOpen,hz, fun w hw =>
      (p.mark ⟨w,hw⟩).finrank_eq_card.trans (p.mark ⟨z,hz⟩).finrank_eq_card.symm⟩
  intro z
  apply loc
  obtain ⟨m',hi⟩ := av.exists_mark (b z)
  exact ⟨_, av.mark_integral ((m'.basisInt hi).reindex <|
    Fintype.equivOfCardEq (m'.finrank_eq_card.symm.trans <|
      (lc.apply_eq_of_preconnectedSpace z x).trans m.finrank_eq_card))⟩

end OAI.NumberTheory.Transcendence.AGp.Mark
