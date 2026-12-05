module
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import OAI.Yamabe.Manifolds.Lie.Exponential
public import OAI.Analysis.Hilbert.Hilbertizable

namespace OAI

/-!
Pullback of Lie groups. Lie algebra is pullback of Lie algebras, in exponential
coordinates. No transversality needed; to get smoothness of log for the induced Space,
we use Hilbertizability to complement the pullback Lie subspace.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Yamabe.Gauge
open Yamabe.Manifolds Analysis.Hilbert Set Filter Topology

variable {G H K : Type*}
  [Group G] [TopologicalSpace G] [Space G]
  [Group H] [TopologicalSpace H] [Space H]
  [Group K] [TopologicalSpace K] [Space K]
  (f : G →G H) (g : K →G H)

/-- Fiber product of two smooth group homomorphisms. -/
def LiePullback := {x : G × K // f x.1 = g x.2}

namespace LiePullback

variable {f g}

def mk (a : G) (b : K) (h : f a = g b) : LiePullback f g := ⟨(a, b), h⟩

def fst (x : LiePullback f g) : G := x.1.1

def snd (x : LiePullback f g) : K := x.1.2

def pair (x : LiePullback f g) : G × K := x.1

theorem cond (x : LiePullback f g) : f x.fst = g x.snd := x.2

@[ext]
theorem ext {x y : LiePullback f g} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  Subtype.ext (Prod.ext h₁ h₂)

@[simp] theorem mk_fst (a : G) (b : K) (h : f a = g b) : (mk a b h).fst = a := rfl
@[simp] theorem mk_snd (a : G) (b : K) (h : f a = g b) : (mk a b h).snd = b := rfl

@[simp] theorem mk_eta (x : LiePullback f g) : mk x.fst x.snd x.cond = x := rfl

theorem pair_eq (x : LiePullback f g) : x.pair = (x.fst, x.snd) := rfl
@[simp] theorem pair_fst (x : LiePullback f g) : x.pair.fst = x.fst := rfl
@[simp] theorem pair_snd (x : LiePullback f g) : x.pair.snd = x.snd := rfl

variable (f g)

instance : TopologicalSpace (LiePullback f g) := .induced pair inferInstance

instance : Space (LiePullback f g) := Space.induced pair continuous_induced_dom

instance [Unparameterized G] [Unparameterized K] : Unparameterized (LiePullback f g) :=
    ⟨fun x y => Unparameterized.leaf x.pair y.pair⟩

theorem isEmbedding_pair : IsEmbedding (pair (f := f) (g := g)) :=
  ⟨⟨rfl⟩, Subtype.val_injective⟩

def subgroup : Subgroup (G × K) :=
  (f.toMonoidHom.comp (MonoidHom.fst G K)).eqLocus
    (g.toMonoidHom.comp (MonoidHom.snd G K))

instance : Group (LiePullback f g) :=
  show Group (subgroup f g) from inferInstance

@[simp] theorem fst_one : (1 : LiePullback f g).fst = 1 := rfl
@[simp] theorem snd_one : (1 : LiePullback f g).snd = 1 := rfl
@[simp] theorem pair_one : (1 : LiePullback f g).pair = 1 := rfl

variable {f g}

@[simp] theorem fst_mul (x y : LiePullback f g) : (x * y).fst = x.fst * y.fst := rfl
@[simp] theorem fst_inv (x : LiePullback f g) : (x⁻¹).fst = x.fst⁻¹ := rfl
@[simp] theorem fst_div (x y : LiePullback f g) : (x / y).fst = x.fst / y.fst := rfl
@[simp] theorem snd_mul (x y : LiePullback f g) : (x * y).snd = x.snd * y.snd := rfl
@[simp] theorem snd_inv (x : LiePullback f g) : (x⁻¹).snd = x.snd⁻¹ := rfl
@[simp] theorem snd_div (x y : LiePullback f g) : (x / y).snd = x.snd / y.snd := rfl
@[simp] theorem pair_mul (x y : LiePullback f g) : (x * y).pair = x.pair * y.pair := rfl
@[simp] theorem pair_inv (x : LiePullback f g) : (x⁻¹).pair = x.pair⁻¹ := rfl
@[simp] theorem pair_div (x y : LiePullback f g) : (x / y).pair = x.pair / y.pair := rfl

theorem tendsto_iff {α : Type*} {l : Filter α} {u : α → LiePullback f g} {x : LiePullback f g} :
    Tendsto u l (𝓝 x) ↔
      Tendsto (fun a => (u a).fst) l (𝓝 x.fst) ∧
      Tendsto (fun a => (u a).snd) l (𝓝 x.snd) :=
  (isEmbedding_pair f g).isInducing.tendsto_nhds_iff.trans
    ⟨fun h => ⟨h.fst_nhds, h.snd_nhds⟩, fun h => h.1.prodMk_nhds h.2⟩

theorem smoothWithin_iff {X : Type*} [TopologicalSpace X] [Space X] {u : X → LiePullback f g}
    {s : Set X} {x} {n} :
    SmoothWithin n u s x ↔ SmoothWithin n (fun z => (u z).fst) s x ∧ SmoothWithin n (fun z => (u z).snd) s x := by
  exact (smoothWithin_induced_iff (isEmbedding_pair f g).isInducing).trans
    ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.prodMk h.2⟩

theorem smoothAt_iff {X : Type*} [TopologicalSpace X] [Space X] {u : X → LiePullback f g}
    {x} {n} :
    SmoothAt n u x ↔ SmoothAt n (fun z => (u z).fst) x ∧ SmoothAt n (fun z => (u z).snd) x :=
  smoothWithin_iff

theorem smoothOn_iff {X : Type*} [TopologicalSpace X] [Space X] {u : X → LiePullback f g}
    {s : Set X} {n} :
    SmoothOn n u s ↔ SmoothOn n (fun z => (u z).fst) s ∧ SmoothOn n (fun z => (u z).snd) s := by
  simp only [SmoothOn, smoothWithin_iff, forall_and]

theorem smooth_iff {X : Type*} [TopologicalSpace X] [Space X] {u : X → LiePullback f g} {n} :
    Smooth n u ↔ Smooth n (fun z => (u z).fst) ∧ Smooth n (fun z => (u z).snd) := by
  simp only [Smooth, smoothAt_iff, forall_and]

variable (f g)

theorem smooth_fst {n} : Smooth n (fst : LiePullback f g → G) := by
  exact (smooth_iff.mp (smooth_id (X := LiePullback f g))).1

theorem smooth_snd {n} : Smooth n (snd : LiePullback f g → K) := by
  exact (smooth_iff.mp (smooth_id (X := LiePullback f g))).2

def fstG : LiePullback f g →G G where
  toFun := fst
  map_one' := rfl
  map_mul' _ _ := rfl
  smooth' := smooth_fst f g

def sndG : LiePullback f g →G K where
  toFun := snd
  map_one' := rfl
  map_mul' _ _ := rfl
  smooth' := smooth_snd f g

instance [SmoothGroup G] [SmoothGroup K] : SmoothGroup (LiePullback f g) where
  smooth_mul := smooth_iff.mpr
    ⟨((smooth_fst f g).comp Manifolds.smooth_fst).gmul ((smooth_fst f g).comp Manifolds.smooth_snd),
     ((smooth_snd f g).comp Manifolds.smooth_fst).gmul ((smooth_snd f g).comp Manifolds.smooth_snd)⟩
  smooth_inv := smooth_iff.mpr ⟨(smooth_fst f g).ginv, (smooth_snd f g).ginv⟩

@[simp] theorem fstG_apply (x : LiePullback f g) : fstG f g x = x.fst := rfl

@[simp] theorem sndG_apply (x : LiePullback f g) : sndG f g x = x.snd := rfl

variable {f g}

variable {L : Type*} [Group L] [TopologicalSpace L] [Space L]

def lift (u : L →G G) (v : L →G K) (h : ∀ l, f (u l) = g (v l)) : L →G LiePullback f g where
  toFun l := mk (u l) (v l) (h l)
  map_one' := ext (map_one u) (map_one v)
  map_mul' _ _ := ext (map_mul u ..) (map_mul v ..)
  smooth' := smooth_iff.mpr ⟨u.smooth, v.smooth⟩

@[simp] theorem lift_apply (u : L →G G) (v : L →G K) (h : ∀ l, f (u l) = g (v l)) (l) :
    lift u v h l = mk (u l) (v l) (h l) := rfl

/-! Lie algebra -/

variable (f g)
variable [LieGroup G] [LieGroup K] [LieGroup H]

/-- Pullback Lie algebra. -/
def lieSub : Submodule ℝ (Lie G × Lie K) where
  carrier := {x | f.dLie x.1 = g.dLie x.2}
  add_mem' {x y} hx hy := by
    change f.dLie (x.1 + y.1) = g.dLie (x.2 + y.2)
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)
  zero_mem' := (map_zero _).trans (map_zero _).symm
  smul_mem' c _ hx := (map_smul _ _ _).trans ((congrArg (c • ·) hx).trans (map_smul _ _ _).symm)

theorem mem_lieSub (x : Lie G × Lie K) :
    x ∈ lieSub f g ↔ f.dLie x.1 = g.dLie x.2 := Iff.rfl

theorem isClosed_lieSub : IsClosed (lieSub f g : Set (Lie G × Lie K)) :=
  isClosed_eq (f.dLie.continuous.comp continuous_fst) (g.dLie.continuous.comp continuous_snd)

instance : CompleteSpace (lieSub f g) :=
  (isClosed_lieSub f g).completeSpace_coe

variable [Hilbertizable (Lie G)] [Hilbertizable (Lie K)]

def expAux (x : lieSub f g) : LiePullback f g :=
  mk (Lie.exp G x.1.1) (Lie.exp K x.1.2) (by
    rw [f.map_exp, g.map_exp]
    exact congrArg (Lie.exp H) x.2)

theorem lieSub_complemented : (lieSub f g).ClosedComplemented :=
  Hilbertizable.closedComplemented (lieSub f g) (isClosed_lieSub f g)

def projAux : (Lie G × Lie K) →L[ℝ] lieSub f g :=
  (lieSub_complemented f g).choose

theorem projAux_apply_coe (x : lieSub f g) : projAux f g x = x :=
  (lieSub_complemented f g).choose_spec x

def logAux (x : LiePullback f g) : lieSub f g :=
  projAux f g (Lie.log G x.fst, Lie.log K x.snd)

theorem logAux_expAux : ∀ᶠ x in 𝓝 0, logAux f g (expAux f g x) = x := by
  have h : Tendsto (fun x : lieSub f g => x.1.1) (𝓝 0) (𝓝 0) :=
    continuous_subtype_val.fst.continuousAt
  have k : Tendsto (fun x : lieSub f g => x.1.2) (𝓝 0) (𝓝 0) :=
    continuous_subtype_val.snd.continuousAt
  filter_upwards [h.eventually (Lie.log_exp_ee G), k.eventually (Lie.log_exp_ee K)] with x h k
  change projAux f g (Lie.log G (Lie.exp G x.1.1), Lie.log K (Lie.exp K x.1.2)) = x
  rw [h, k]
  exact projAux_apply_coe f g x

theorem expAux_logAux : ∀ᶠ x in 𝓝 1, expAux f g (logAux f g x) = x := by
  have h : Tendsto (fun x : LiePullback f g => x.fst) (𝓝 1) (𝓝 1) :=
    (isEmbedding_pair f g).continuous.fst.continuousAt
  have k : Tendsto (fun x : LiePullback f g => x.snd) (𝓝 1) (𝓝 1) :=
    (isEmbedding_pair f g).continuous.snd.continuousAt
  have mem : ∀ᶠ x : LiePullback f g in 𝓝 1, (Lie.log G x.fst, Lie.log K x.snd) ∈ lieSub f g := by
    filter_upwards [h.eventually f.map_log_ee, k.eventually g.map_log_ee] with x h k
    change f.dLie (Lie.log G x.fst) = g.dLie (Lie.log K x.snd)
    rw [h, k, x.cond]
  filter_upwards [h.eventually (Lie.exp_log_ee G), k.eventually (Lie.exp_log_ee K), mem]
    with x h k hx
  have heq : logAux f g x = ⟨_, hx⟩ := projAux_apply_coe f g ⟨_, hx⟩
  rw [heq]
  exact ext h k

@[reducible]
instance : LieGroup (LiePullback f g) :=
  LieGroup.of {
      toSmoothGroup := inferInstance
      toUnparameterized := inferInstance
      Lie := lieSub f g
      exp := expAux f g
      log := logAux f g
      smooth_exp := by
        have hs : Smooth ⊤ (lieSub f g).subtypeL :=
          Smooth.of_contDiff (lieSub f g).subtypeL.contDiff
        exact smooth_iff.mpr ⟨(Lie.smooth_exp G).comp hs.fst, (Lie.smooth_exp K).comp hs.snd⟩
      smoothAt_log := by
        have h₁ : SmoothAt ⊤ (fun x : LiePullback f g => Lie.log G x.fst) 1 :=
          (smooth_fst f g 1).lie_log rfl
        have h₂ : SmoothAt ⊤ (fun x : LiePullback f g => Lie.log K x.snd) 1 :=
          (smooth_snd f g 1).lie_log rfl
        exact (SmoothAt.of_contDiff (projAux f g).contDiff).comp (h₁.prodMk h₂)
      log_exp_eventually := logAux_expAux f g
      exp_log_eventually := expAux_logAux f g
      exp_add_smul s t x := ext (Lie.exp_add_smul G s t x.1.1) (Lie.exp_add_smul K s t x.1.2) }

theorem dLie_fstG (x : Lie (LiePullback f g)) :
    (fstG f g).dLie x = x.1.1 := by
  let L : Lie (LiePullback f g) →L[ℝ] Lie G :=
    (ContinuousLinearMap.fst ℝ (Lie G) (Lie K)).comp (lieSub f g).subtypeL
  have he : (fstG f g).dLie = L := by
    apply SmoothGroupHom.dLie_unique
    intro
    rfl
  rw [he]
  rfl

theorem dLie_sndG (x : Lie (LiePullback f g)) :
    (sndG f g).dLie x = x.1.2 := by
  let L : Lie (LiePullback f g) →L[ℝ] Lie K :=
    (ContinuousLinearMap.snd ℝ (Lie G) (Lie K)).comp (lieSub f g).subtypeL
  have he : (sndG f g).dLie = L := by
    apply SmoothGroupHom.dLie_unique
    intro
    rfl
  rw [he]
  rfl

theorem surjective_dLie_sndG (hf : Function.Surjective f.dLie) :
    Function.Surjective (sndG f g).dLie := by
  intro x
  obtain ⟨y, hy⟩ := hf (g.dLie x)
  exact ⟨⟨(y, x), hy⟩, dLie_sndG ..⟩

theorem surjective_dLie_fstG (hg : Function.Surjective g.dLie) :
    Function.Surjective (fstG f g).dLie := by
  intro x
  obtain ⟨y, hy⟩ := hg (f.dLie x)
  exact ⟨⟨(x, y), hy.symm⟩, dLie_fstG ..⟩

theorem dLie_lift [LieGroup L] (u : L →G G) (v : L →G K)
    (h : ∀ l, f (u l) = g (v l)) (x : Lie L) :
    ((lift u v h).dLie x).1 = (u.dLie x, v.dLie x) := by
  apply Prod.ext
  · rw [← dLie_fstG]
    rw [← ContinuousLinearMap.comp_apply, ← SmoothGroupHom.dLie_comp]
    rfl
  · rw [← dLie_sndG]
    rw [← ContinuousLinearMap.comp_apply, ← SmoothGroupHom.dLie_comp]
    rfl

@[simp] theorem fst_exp (x : Lie (LiePullback f g)) :
    (Lie.exp (LiePullback f g) x).fst = Lie.exp G x.1.1 := rfl
@[simp] theorem snd_exp (x : Lie (LiePullback f g)) :
    (Lie.exp (LiePullback f g) x).snd = Lie.exp K x.1.2 := rfl

end LiePullback
end Yamabe.Gauge

end

end

end OAI
