module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare.Problem
public import OAI.NumberTheory.Langlands.SmRep.Fixed

/-!
# Transferring products of matrix coefficients (Paper 6 pu:globalization)

Take smooth representations with suitable matrix coefficients compactly supported
modulo the center. We construct an automorphic form which for each prescribed place
belongs to some family of forms linearly parametrized by that representation.

This elementary lemma still involves no cuspidality or L².
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare

open Set _root_.NumberField

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

/-- A bounded automorphic form of prescribed central character and level. -/
structure Form (T : Finset (FinPlace F)) (χ : HeckeChar F) (φ : G → ℂ) : Prop where
  cont : Continuous φ
  bdd : ∃ C, ∀ x, ‖φ x‖ ≤ C
  rat (a x) : φ (MGL.rat a * x) = φ x
  center (t x) : φ (x * MGL.scalar (Fin n) t) = (χ.onIdele t : ℂ) * φ x
  spherical (v : FinPlace F) : v ∉ T → ∀ k ∈ MGL.maxK n v.Comp, ∀ x,
    φ (x * MGL.single v.toPlace k) = φ x

/-- The form belongs to an equivariant family at a prescribed place. -/
def InFamily (T : Finset (FinPlace F)) (χ : HeckeChar F)
    (v : FinPlace F) (σ : SmRep (MGL n v.Comp)) (φ : G → ℂ) : Prop :=
  ∃ f : σ →ₗ[ℂ] (G → ℂ), (∀ z, Form T χ (f z)) ∧
    (∀ g z x, f (σ.ρ g z) x = f z (x * MGL.single v.toPlace g)) ∧ ∃ z, f z = φ

structure LocalTest (χ : HeckeChar F) (v : FinPlace F) (σ : SmRep (MGL n v.Comp)) where
  central (t : v.Compˣ) (x) :
    σ.ρ (MGL.scalar (Fin n) t) x = (χ.localComponent v.toPlace t : ℂ) • x
  eval : σ →ₗ[ℂ] ℂ
  compact (x) : CompactMod (MGL.scalar (Fin n)) (fun g ↦ eval (σ.ρ g x))
  test : σ
  nz : eval test ≠ 0

variable {T : Finset (FinPlace F)} {χ : HeckeChar F}
  {σ : ∀ v : T, SmRep (MGL n v.val.Comp)}
  (τ : ∀ v : T, LocalTest χ v.val (σ v))

def seeds (τ : ∀ v : T, LocalTest χ v.val (σ v)) (xs : ∀ v, σ v)
    (g : Pool n T) : ℂ :=
  ∏ v, (τ v).eval ((σ v).ρ (g v) (xs v))

lemma seeds_cont (xs : ∀ v, σ v) : Continuous (seeds τ xs) := by
  unfold seeds
  refine continuous_finsetProd _ (fun v _ ↦ ?_)
  exact (((σ v).locallyConstant_ρ (xs v)).comp (τ v).eval).continuous.comp (continuous_apply v)

lemma seeds_compact (xs : ∀ v, σ v) :
    CompactMod (poolProj T ∘ MGL.scalar (Fin n)) (seeds τ xs) := by
  choose s hs ht using fun v ↦ (τ v).compact (xs v)
  refine ⟨_, isCompact_pi_infinite hs, ?_⟩
  intro g hg
  rw [seeds, Finset.prod_ne_zero_iff] at hg
  choose t ht' using fun v ↦ ht v (g v) (hg v (Finset.mem_univ _))
  refine ⟨poolZ t, fun v ↦ ?_⟩
  rw [Pi.mul_apply, Function.comp_apply, poolProj_scalar_apply, eval_poolZ]
  exact ht' v

lemma seeds_center (xs : ∀ v, σ v) (t : Idele F) (g : Pool n T) :
    seeds τ xs (g * poolProj T (MGL.scalar (Fin n) t)) =
      (χ.onIdele (poolCut T t) : ℂ) * seeds τ xs g := by
  rw [seeds, poolCut, poolZ, map_prod, Units.coe_prod, seeds, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [Pi.mul_apply, poolProj_scalar_apply, SmRep.ρ_mul, (τ v).central,
    map_smul, map_smul, smul_eq_mul, HeckeChar.onIdele_single]

lemma seeds_nz : seeds τ (fun v ↦ (τ v).test) 1 ≠ 0 := by
  rw [seeds, Finset.prod_ne_zero_iff]
  intro v _
  rw [Pi.one_apply, SmRep.ρ_one]
  exact (τ v).nz

section Update

variable [DecidableEq T] (xs : ∀ v, σ v) (v : T)

lemma seeds_update (x) (g : Pool n T) :
    seeds τ (Function.update xs v x) g =
      (τ v).eval ((σ v).ρ (g v) x) *
        ∏ w ∈ Finset.univ.erase v, (τ w).eval ((σ w).ρ (g w) (xs w)) := by
  rw [seeds, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), Function.update_self]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun w hw ↦ ?_)
  rw [Function.update_of_ne (Finset.mem_erase.mp hw).1]

lemma seeds_add (x y) :
    seeds τ (Function.update xs v (x + y)) =
      seeds τ (Function.update xs v x) + seeds τ (Function.update xs v y) :=
  funext fun g ↦ by
    rw [Pi.add_apply, seeds_update, seeds_update, seeds_update, map_add, map_add, add_mul]

lemma seeds_smul (c : ℂ) (x) :
    seeds τ (Function.update xs v (c • x)) = c • seeds τ (Function.update xs v x) :=
  funext fun g ↦ by
    rw [Pi.smul_apply, seeds_update, seeds_update, map_smul, map_smul, smul_mul_assoc]

lemma seeds_translate (a) (x) :
    seeds τ (Function.update xs v ((σ v).ρ a x)) =
      fun g ↦ seeds τ (Function.update xs v x) (g * Pi.mulSingle v a) := by
  funext g
  rw [seeds_update, seeds_update, Pi.mul_apply, Pi.mulSingle_eq_same, SmRep.ρ_mul]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun w hw ↦ ?_)
  rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne (Finset.mem_erase.mp hw).1, mul_one]

end Update

variable [NeZero n] (hr : RatFinite F n) (h : Promise T χ) (w : InfinitePlace F)

lemma seeds_good (xs : ∀ v, σ v) : (problem hr h w).Good (seeds τ xs) :=
  ⟨seeds_cont τ xs, seeds_compact τ xs, seeds_center τ xs⟩

section Transfer

variable {hr h w} (A : (problem hr h w).Transfer)

lemma seeds_form (xs : ∀ v, σ v) : Form T χ (A.lift (seeds τ xs)) := by
  have ha := A.auto (seeds_good τ hr h w xs)
  exact ⟨ha.cont, ha.bdd, ha.rat, ha.center, fun _ hv _ hk ↦
    ha.fixed _ (single_mem_sphericalK hv hk)⟩

lemma seeds_inFamily (xs : ∀ v, σ v) (v : T) :
    InFamily T χ v.val (σ v) (A.lift (seeds τ xs)) := by
  classical
  refine ⟨{
    toFun x := A.lift (seeds τ (Function.update xs v x))
    map_add' x y := by
      rw [seeds_add]
      exact A.add (seeds_good τ hr h w _) (seeds_good τ hr h w _)
    map_smul' c x := by
      rw [seeds_smul, A.smul]
      rfl
  }, fun x ↦ seeds_form τ A _, ?_, xs v, ?_⟩
  · intro a z x
    change A.lift (seeds τ (Function.update xs v ((σ v).ρ a z))) x =
      A.lift (seeds τ (Function.update xs v z)) _
    rw [seeds_translate, A.right, ← poolInc_mulSingle v a]
    rfl
  · change A.lift (seeds τ (Function.update xs v (xs v))) = _
    rw [Function.update_eq_self]

end Transfer

include hr h τ in
/-- Transfer of a nonvanishing form lying simultaneously in all prescribed types. -/
theorem exists_form :
    ∃ φ : G → ℂ, φ 1 ≠ 0 ∧ Form T χ φ ∧ ∀ v : T, InFamily T χ v.val (σ v) φ := by
  obtain ⟨v⟩ : Nonempty (InfinitePlace F) := inferInstance
  obtain ⟨A, hA⟩ := problem_transfer hr h v (seeds_good τ hr h v _) (seeds_nz τ)
  exact ⟨_, hA, seeds_form τ A _, seeds_inFamily τ A _⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare
