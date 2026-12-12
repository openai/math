module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.MT
public import OAI.NumberTheory.Transcendence.MixedTate.AV.AV
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Integral
public import OAI.NumberTheory.Transcendence.Geo.Theta.Spec
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XFamily
import OAI.NumberTheory.Transcendence.MixedTate.Andre.Level
import OAI.NumberTheory.Transcendence.Geo.An.Separated

/-!
# Continuation and fixed part

For André transfer it suffices that:

* On cohomology tensors invariant under family monodromy, the action is
  constant (fixed part).
* There is a flat equivariant polarization coming from the family, not
  necessarily the standard one on Siegel space.

Indeed we can continue purity of conjugates (using real analytic variation
of the complex structure), so monodromy must fix the tensor in question
(by level and positivity). Convert to a fixed cohomology tensor by the
flat polarization. By the theta sweep property this compares the action
on that tensor to the action at points in the dense set.

All monodromy here is expressed as reachability of markings; no group is
needed.

At the end, operations on homology (respecting maps and some polarization)
are recast as Siegel actions. Thus given fixed part and flat polarization
in families, transfer holds and these actions land in MT (`OnMarked.mem_mt_sum`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Topology Filter Matrix AlgebraicGeometry
open Exponential Siegel MixedTate.Andre

namespace AGp.Mark

section

variable {S : Scheme.{0}} {A : AGp S} {X : Type*} [TopologicalSpace X]
  {n : Type*} [Fintype n] [DecidableEq n]
  (b : X → S.pt ℂ) {x : X} (m : A.Mark (b x) n)

def Mon (M : (Matrix n n ℤ)ˣ) : Prop := Reach b m (m.changeZ M)

/-- Monodromy invariance of a tensor in cohomology. -/
def Fixed {d : ℕ} (v : (Fin d → n) → ℂ) : Prop :=
  ∀ M, Mon b m M → tp d (M.val.map (Int.castRingHom ℂ))ᵀ *ᵥ v = v

variable {b m} {y : X} {m' : A.Mark (b y) n} {M : (Matrix n n ℤ)ˣ}

lemma Mon.transport (hM : Mon b m M) (h : Reach b m m') : Mon b m' M :=
  (h.symm.trans hM).trans (h.changeZ M)

lemma Fixed.transport {d : ℕ} {v : (Fin d → n) → ℂ}
    (hv : Fixed b m v) (h : Reach b m m') :
    Fixed b m' v := fun M hM => hv M (hM.transport h.symm)

lemma changeZ_comm {s : S.pt ℂ} (m : A.Mark s n) (M : (Matrix n n ℤ)ˣ) :
    cx m.J * M.val.map (Int.castRingHom ℂ) =
      M.val.map (Int.castRingHom ℂ) * cx (m.changeZ M).J := by
  have e : M.val.map (Int.castRingHom ℂ) =
      cx ((M.val.map (Int.castRingHom ℚ)).map Rat.cast) := by
    ext; simp [cx]
  rw [e, ← cx_mul, ← cx_mul, (m.changeZ_rep M).comm]

end

section Family

variable [FamilyTheory] {B : Scheme.{0}} {S : SFT B}
  [Smooth S.π] {b : B.pt ℂ} {A : AGp S.X} (av : A.AbVar)
  {n : Type} [Fintype n]

include av

lemma covers [ExpTheory] [PreconnectedSpace (S.pt b)] {x : S.pt b}
    (m : A.Mark x.val n) :
    Covers A (fun z : S.pt b => z.val) n := by
  refine covers_of_local av ?_ m
  rintro z _ _ ⟨m',hi⟩
  obtain ⟨U,hz,d,_,ho,hc,_,hi'⟩ := FamilyTheory.extend av z m' _ Filter.univ_mem
  exact ⟨⟨U,ho,d.mark,hi' hi,d.continuous⟩, hc.isConnected.2, hz⟩

variable [ExpTheory] [T2Space (A.alg.X.pt ℂ)]
  {x y : S.pt b} {m : A.Mark x.val n} {m' : A.Mark y.val n}

theorem Reach.analytic (h : Reach (fun z : S.pt b => z.val) m m')
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (n → n → ℝ) → E) (hf : ∀ z, AnalyticAt ℝ f z)
    (g : Germ (fun (x : S.pt b) (m : A.Mark x.val n) =>
      f (fun i j => m.J i j) = 0) x m) :
    f (fun i j => m'.J i j) = 0 := by
  refine (h.germ av.toGood _ ?_ g).holds
  intro z mz hi
  obtain ⟨U,hz,d,_,ho,_,eq,hi'⟩ := FamilyTheory.extend av z mz _ Filter.univ_mem
  exact ⟨⟨U,ho,d.mark,hi' hi,d.continuous⟩, hz, eq, d.propagate f hf⟩

theorem Reach.dtp_const [DecidableEq n] (h : Reach (fun z : S.pt b => z.val) m m')
    (d : ℕ) (v w : (Fin d → n) → ℂ)
    (g : Germ (fun (x : S.pt b) (m : A.Mark x.val n) =>
      dtp d (cx m.J) *ᵥ v = w) x m) :
    dtp d (cx m'.J) *ᵥ v = w := by
  let F : (n → n → ℝ) →ₗ[ℝ] ((Fin d → n) → ℂ) := {
    toFun := fun z => dtp d (cx (Matrix.of z)) *ᵥ v
    map_add' := by
      intro z u
      rw [show of (z + u) = of z + of u from rfl, cx_add, map_add, add_mulVec]
    map_smul' := by
      intro a z
      rw [show of (a • z) = a • of z from rfl, cx_smul, LinearMap.map_smul_of_tower, smul_mulVec]
      rfl }
  have hf (z) : AnalyticAt ℝ (fun z => F z - w) z :=
    (F.toContinuousLinearMap.analyticAt z).sub analyticAt_const
  refine sub_eq_zero.mp (h.analytic av _ hf ?_)
  simp only [sub_eq_zero]
  exact g

end Family

end AGp.Mark

namespace Theta.FamilyData

open AGp Mark

variable {g : ℕ} {D : Loc g} {τ₀ : Mat g} (F : FamilyData D τ₀)

abbrev base (s : F.S.pt qc) := s.val
abbrev centerMark := F.mark ⟨qlift F.o,F.mem⟩

lemma centerJ : F.centerMark.J = C τ₀ := (F.eq _).trans (congrArg C F.center)

def patch : Patch F.A F.base (Idx g) :=
  ⟨F.U,F.isOpen,F.mark,F.integral,F.continuous⟩

/-- Any arithmetic fiber with reached marking realizing a given arithmetic period. -/
structure Sample where
  s : F.S.pt qq
  marking : F.A.Mark (F.base (qlift s)) (Idx g)
  reach : Reach F.base F.centerMark marking
  param : Mat g
  siegel : IsSiegel param
  arith : IsArithmetic param
  eq : marking.J = C param

def centerSample (hs : IsSiegel τ₀) (ha : IsArithmetic τ₀) : F.Sample :=
  ⟨F.o,F.centerMark,.refl _ (F.integral _),τ₀,hs,ha,F.centerJ⟩

lemma separated : F.A.alg.X.IsSeparated := by
  have := F.affine
  rw [Scheme.isSeparated_iff, ← CategoryTheory.Limits.terminal.comp_from F.A.alg.π]
  infer_instance

lemma covers [ExpTheory] [FamilyTheory] : Covers F.A F.base (Idx g) := by
  have := F.smooth
  have := F.connected
  exact Mark.covers F.av F.centerMark

theorem exists_sample [FamilyTheory] (P : Mat g → Prop)
    (dense : loc D ⊆ closure {τ ∈ loc D | IsArithmetic τ ∧ P τ}) :
    ∃ sample : F.Sample, P sample.param := by
  have := F.smooth
  obtain ⟨V,hv,_,sub,ho,hc,_⟩ :=
    FamilyTheory.extend F.av (qlift F.o) F.centerMark _ (F.isOpen.mem_nhds F.mem)
  obtain ⟨W,hw,⟨z,hz,zw⟩,surj⟩ := F.sweep V (ho.mem_nhds hv)
  obtain ⟨τ,τw,hτ,ha,hp⟩ := mem_closure_iff.mp (dense hz) W hw zw
  obtain ⟨s,⟨su,sv⟩,rfl⟩ := surj τ ⟨hτ,τw⟩ ha
  have r : Reach F.base F.centerMark (F.mark ⟨_,su⟩) :=
    .patch (F.patch.restr ho sub) hc.isConnected.2 ⟨_,hv⟩ ⟨_,sv⟩
  exact ⟨⟨s,_,r,_,hτ.1,ha,F.eq _⟩, hp⟩

theorem level_mod [ExpTheory] (M) (hm : Mon F.base F.centerMark M) :
    M.val.map (Int.castRingHom (ZMod 3)) = 1 := by
  have := F.separated
  refine mod_eq_one F.centerMark M (F.integral _) (by decide) ?_
  intro i
  have e : F.centerMark.param (((3 : ℕ) : ℝ)⁻¹ • Pi.single i 1) =
      F.level i (qlift F.o) := by
    let z : F.U := ⟨_,F.mem⟩
    change F.A.exp _ ((F.mark z).real _) = F.level i z.val
    rw [F.level_eq, map_smul, real_single]
    norm_num
  exact (Reach.level F.av.toGood hm (F.level_continuous i) (by decide)
    (F.level_three i) e).trans e.symm

lemma dtp_const [ExpTheory] [FamilyTheory] (d : ℕ) (v w : (Fin d → Idx g) → ℂ)
    (eq : ∀ τ ∈ loc D, dtp d (cx (C τ)) *ᵥ v = w)
    {x} {m : F.A.Mark (F.base x) (Idx g)} (h : Reach F.base F.centerMark m) :
    dtp d (cx m.J) *ᵥ v = w := by
  have := F.separated
  have := F.smooth
  refine h.dtp_const F.av d v w ⟨F.patch,F.mem,rfl,?_⟩
  intro y
  change dtp d (cx (F.mark y).J) *ᵥ v = w
  erw [F.eq]
  exact eq _ (F.mem_loc _ y.property)

open scoped ComplexOrder

structure FlatPolar (P : Matrix (Idx g) (Idx g) ℂ) : Prop where
  pos : (P * cx F.centerMark.J).PosDef
  mon (M) (h : Mon F.base F.centerMark M) :
    let N := M.val.map (Int.castRingHom ℂ)
    Nᵀ * P * N = P

section

variable {F} {P : Matrix (Idx g) (Idx g) ℂ}

lemma FlatPolar.unit (hp : F.FlatPolar P) : IsUnit P :=
  isUnit_of_mul_isUnit_left hp.pos.isUnit

theorem FlatPolar.fixed [ExpTheory] [FamilyTheory] {E : Type} [Field E] [NumberField E] {d : ℕ}
    (hp : F.FlatPolar P) (x : (Fin d → Idx g) → E) (σ : E →+* ℂ)
    (pure : ∀ φ : E →+* ℂ, ∃ w : ℂ, ∀ τ ∈ loc D,
      dtp d (cx (C τ)) *ᵥ (φ ∘ x) = w • (φ ∘ x)) :
    Fixed F.base F.centerMark (tp d P *ᵥ (σ ∘ x)) := by
  let Z := {J | ∃ s, ∃ m : F.A.Mark (F.base s) (Idx g),
    Reach F.base F.centerMark m ∧ J = cx m.J}
  have q (φ : E →+* ℂ) : φ ∘ x ∈ quarterSpace d Z := by
    obtain ⟨w,hw⟩ := pure φ
    refine quarter_mem (w := w) ?_ ?_
    · rintro _ ⟨_,m,_,rfl⟩
      rw [← cx_mul, m.J_sq, cx_neg, cx_one]
    · rintro _ ⟨_,m,r,rfl⟩
      exact F.dtp_const d _ _ hw r
  intro M hm
  let N := M.val.map (Int.castRingHom ℂ)
  have pol : Nᵀ * P * N = P := hp.mon M hm
  have fix : tp d N *ᵥ (σ ∘ x) = σ ∘ x := by
    refine fixes_of_quarter (F.level_mod M hm) N rfl ?_ P _ pol ?_ hp.pos x q σ
    · rintro _ ⟨_,m,r,rfl⟩
      exact ⟨_, ⟨_,_,r.trans (hm.transport r),rfl⟩, changeZ_comm m M⟩
    · exact ⟨_,F.centerMark,.refl _ (F.integral _),rfl⟩
  change tp d Nᵀ *ᵥ _ = _
  rw [mulVec_mulVec, ← tp_mul]
  conv_lhs => rw [← fix]
  rw [mulVec_mulVec, ← tp_mul, pol]

end

end Theta.FamilyData

namespace MixedTate.Andre.SiegelAction

open Theta AGp Mark

variable {g : ℕ} {D : Loc g} {τ₀ : Mat g}

/-- Conditions on a single family. -/
structure Stable (f : SiegelAction) (F : FamilyData D τ₀) : Prop where
  polar : ∃ P, F.FlatPolar P ∧ ∀ a : F.Sample,
    (f.M a.param)ᵀ * P * f.M a.param = (f.χ : ℂ) • P
  constant {d : ℕ} (v : (Fin d → Idx g) → ℂ) (hv : Fixed F.base F.centerMark v)
    (a b : F.Sample) :
    tp d ((f.M a.param)ᵀ)⁻¹ *ᵥ v = tp d ((f.M b.param)ᵀ)⁻¹ *ᵥ v

variable {f : SiegelAction} [ExpTheory] [FamilyTheory]

lemma Stable.pure {F : FamilyData D τ₀} (h : Stable f F)
    {E : Type} [Field E] [NumberField E] {d : ℕ}
    (x : (Fin d → Idx g) → E) (σ : E →+* ℂ)
    (pure : ∀ φ : E →+* ℂ, ∃ w : ℂ, ∀ τ ∈ loc D,
      dtp d (cx (C τ)) *ᵥ (φ ∘ x) = w • (φ ∘ x)) (a b : F.Sample) :
    tp d (f.M a.param) *ᵥ (σ ∘ x) = tp d (f.M b.param) *ᵥ (σ ∘ x) := by
  obtain ⟨P,hp,sim⟩ := h.polar
  have e := h.constant _ (hp.fixed x σ pure) a b
  have eq (c : F.Sample) :
      P * f.M c.param = (f.χ : ℂ) • (((f.M c.param)ᵀ)⁻¹ * P) := by
    have := ((Matrix.isUnit_transpose _).mpr (f.unit c.siegel c.arith)).invertible
    rw [← mul_smul_comm, ← sim c, ← mul_assoc, ← mul_assoc, inv_mul_of_invertible, one_mul]
  apply Matrix.mulVec_injective_of_isUnit (tp_isUnit d hp.unit)
  rw [mulVec_mulVec, mulVec_mulVec, ← tp_mul, ← tp_mul, eq, eq, tp_smul, tp_smul,
    smul_mulVec, smul_mulVec, tp_mul, tp_mul, ← mulVec_mulVec, ← mulVec_mulVec, e]

theorem transfer_of_stable [Family]
    (stable : ∀ {g} {D : Loc g} {τ₀}, τ₀ ∈ loc D → IsArithmetic τ₀ →
      ∀ F : FamilyData D τ₀, Stable f F) : Transfer f where
  transfer D x σ a pure dense τ₀ hτ ha := by
    obtain ⟨F⟩ := Family.exists_family D τ₀ hτ ha
    obtain ⟨s,e⟩ := F.exists_sample (fun τ => tp _ (f.M τ) *ᵥ (σ ∘ x) = a • (σ ∘ x)) dense
    exact ((stable hτ ha F).pure x σ pure (F.centerSample hτ.1 ha) s).trans e

end MixedTate.Andre.SiegelAction

/-! ## Operations on marked homology -/

namespace MixedTate.Andre

open CategoryTheory AGp Theta

/-- Natural action on marked AVs, respecting some polarization up to similitude. -/
structure OnMarked where
  χ : ℂˣ
  g {n : Type} [Fintype n] [DecidableEq n]
    {A : AGp (Sp qbar)} (av : A.AbVar) (m : A.Mark qc n) : GL n ℂ
  natural {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {A B : AGp (Sp qbar)} (ha : A.AbVar) (hb : B.AbVar)
    (m : A.Mark qc n) (m' : B.Mark qc k)
    (φ : A ⟶ B) (U : Matrix k n ℚ) (h : m.Rep m' (φ.d qc) U) :
    U.map Rat.cast * (g ha m).val = (g hb m').val * U.map Rat.cast
  similitude {n : Type} [Fintype n] [DecidableEq n]
    {A : AGp (Sp qbar)} (av : A.AbVar) (m : A.Mark qc n) :
    ∃ F : Matrix n n ℚ,
      let P : Matrix n n ℂ := F.map Rat.cast
      let M := (g av m).val
      IsUnit P ∧
      P * cx m.J = -((cx m.J)ᵀ * P) ∧
      Mᵀ * P * M = (χ : ℂ) • P

namespace OnMarked

variable (f : OnMarked) [ExpTheory] [HomTheory]
variable {A B : AGp (Sp qbar)}
variable {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

lemma compatible (ha : A.AbVar) (hb : B.AbVar)
    (m : A.Mark qc n) (m' : B.Mark qc k) :
    CMType.Compatible m.J m'.J (f.g ha m).val (f.g hb m').val := by
  intro U h
  obtain ⟨d,pos,φ,hr⟩ := m.exists_hom_nsmul m' ha hb U h
  have e := f.natural ha hb m m' φ _ hr
  have map : (d • U).map (Rat.cast : ℚ → ℂ) = (d : ℂ) • U.map Rat.cast := by
    ext; simp
  rw [map, Matrix.smul_mul, Matrix.mul_smul] at e
  exact smul_right_injective _ (Nat.cast_ne_zero.mpr pos.ne') e

lemma similitude_all (ha : A.AbVar) (m : A.Mark qc n)
    (H : Matrix n n ℚ)
    (skew : H.map Rat.cast * cx m.J = -((cx m.J)ᵀ * H.map Rat.cast)) :
    (f.g ha m).valᵀ * H.map Rat.cast * (f.g ha m).val =
      (f.χ : ℂ) • H.map Rat.cast := by
  obtain ⟨F,u,sk,sim⟩ := f.similitude ha m
  have hu : IsUnit F.det := by
    have hh := ((isUnit_iff_isUnit_det _).mp u).ne_zero
    rw [isUnit_iff_ne_zero]
    exact fun z => hh (by
      rw [show (F.map (Rat.cast : ℚ → ℂ)).det = _ from ((Rat.castHom ℂ).map_det F).symm,
        z, map_zero])
  let U := F⁻¹ * H
  have eq : F.map (Rat.cast : ℚ → ℂ) * U.map Rat.cast = H.map Rat.cast := by
    have e : F * U = H := F.mul_nonsing_inv_cancel_left H hu
    rw [← e]
    exact (Matrix.map_mul (f := Rat.castHom ℂ)).symm
  have comm := f.compatible ha ha m m U (by
    rw [← CMType.rational_intertwiner, CMType.mem_intertwiners]
    change U.map Rat.cast * cx m.J = cx m.J * U.map Rat.cast
    apply u.mul_right_inj.mp
    rw [← mul_assoc, eq, skew, ← mul_assoc _ _ (U.map _), sk, neg_mul, mul_assoc, eq])
  rw [← eq, ← mul_assoc, mul_assoc _ _ (f.g ha m).val, comm, ← mul_assoc, sim, smul_mul_assoc]

variable {d : ℕ}

/-- Common value when the given period is realized. -/
def value (τ : Mat d) : Matrix (Idx d) (Idx d) ℂ :=
  Classical.epsilon fun M =>
    ∃ (A : AGp (Sp qbar)) (ha : A.AbVar) (m : A.Mark qc (Idx d)),
      m.J = C τ ∧ (f.g ha m).val = M

lemma value_eq (τ : Mat d) (ha : A.AbVar) (m : A.Mark qc (Idx d))
    (e : m.J = C τ) : f.value τ = (f.g ha m).val := by
  let P (M : Matrix (Idx d) (Idx d) ℂ) :=
    ∃ (A : AGp (Sp qbar)) (ha : A.AbVar) (m : A.Mark qc (Idx d)),
      m.J = C τ ∧ (f.g ha m).val = M
  obtain ⟨_,hb,m',e',eq⟩ : P (f.value τ) :=
    Classical.epsilon_spec (show ∃ M, P M from ⟨_, A, ha, m, e, rfl⟩)
  rw [← eq]
  simpa [Matrix.map_one Rat.cast] using
    f.compatible hb ha m' m 1 (by simp [Matrix.map_one Rat.cast,e,e'])

variable [Theta.Algebraize]

def action : SiegelAction where
  χ := f.χ
  M := f.value
  unit h ha := by
    obtain ⟨_,m,av,_,e⟩ := Algebraize.exists_mark h ha
    rw [f.value_eq _ av m e]
    exact (f.g av m).isUnit
  compatible h ha h' ha' := by
    obtain ⟨_,m,av,_,e⟩ := Algebraize.exists_mark h ha
    obtain ⟨_,m',av',_,e'⟩ := Algebraize.exists_mark h' ha'
    rw [f.value_eq _ av m e, f.value_eq _ av' m' e', ← e, ← e']
    exact f.compatible av av' m m'
  polarization {d} {_} h ha := by
    obtain ⟨_,m,av,_,e⟩ := Algebraize.exists_mark h ha
    rw [f.value_eq _ av m e, ← SiegelAction.rat_J]
    apply f.similitude_all
    rw [e]
    exact (SiegelAction.polarizes_J h).skew

lemma action_eq (τ : Mat d) (ha : A.AbVar) (m : A.Mark qc (Idx d))
    (e : m.J = C τ) : f.action.M τ = (f.g ha m).val :=
  f.value_eq τ ha m e

open Groups

variable [CMDensity] [CMArithmetic] [RectFamily] [RealizeType] [Chevalley] [Theta.Descends]
variable {K : IntermediateField ℚ ℂ} {I : Type*}

theorem mem_mt_sum (t : f.action.Transfer)
    (av : A.AbVar) (m : A.Mark qc n)
    (X : RSys K I n) (Y : RSys K I k) (s : HT → I)
    (hw : X.PureWeight s (-1)) (hy : ∀ z : HT, Y.T (s z) = (z.1 * z.2)⁻¹ • 1)
    (hr : ∀ θ, (X.T (s (rotParam θ))).val = rot (cx m.J) θ) :
    glSum (f.g av m, f.χ • 1) ∈ (X.sum Y).mt s := by
  obtain ⟨l,τ,m',hs,ha,e⟩ := Theta.Descends.exists_mark A av
  obtain ⟨U,hu⟩ := m.exists_rep (f := LinearMap.id) m' (fun _ => id)
  obtain ⟨V,hv⟩ := m'.exists_rep (f := LinearMap.id) m (fun _ => id)
  refine t.mem_mt_sum hs ha U (V.map (algebraMap ℚ ℂ)) ?_ X Y s hw hy ?_ _ ?_
  · rw [← Matrix.map_mul, (hv.comp hu).unique_matrix m.rep_id,
      Matrix.map_one _ (map_zero _) (map_one _)]
  · intro θ
    have c := (CMType.rational_intertwiner U).mpr hu.comm
    rw [CMType.mem_intertwiners] at c
    change U.map (algebraMap ℚ ℂ) * cx m.J = cx m'.J * U.map (algebraMap ℚ ℂ) at c
    rw [hr, ← e]
    simp only [rot, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, c]
  · rw [f.action_eq _ av _ e]
    exact f.compatible av av m m' U hu.comm

end OnMarked
end MixedTate.Andre

end OAI.NumberTheory.Transcendence
