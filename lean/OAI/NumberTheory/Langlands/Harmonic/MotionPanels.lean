module

public import OAI.NumberTheory.Langlands.Harmonic.Model
public import OAI.NumberTheory.Langlands.HeckeLFunctions.RAct.Capstone

/-!
# Panels on the Künneth representation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open Arena
open scoped InnerProductSpace ComplexConjugate

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)
open FundamentalCurve Context CategoryTheory HeckeLFunctions RAct

variable {Γ : Type} [Group Γ] {n : ℕ}

/-- Orbit condition used for products and duality on quotients. -/
def TightForms := ∀ x : H, Tight (fun z => H.ρ z x)

private def oneAction (p : Γ →* TimeGroup K) : RAct Γ H.unary where
  run g := (H.unaryPull (p g)).L
  start x := by simp
  step g k x := by simp [unaryPull_mul]

variable (p : Γ →* TimeGroup K)

private lemma one_wood (h : H.TightForms) : (H.oneAction p).Wood := by
  intro P pane add
  have step (i) (c : Γ →* ℂˣ)
      (k : ∀ x, Tight (fun g =>
        ((c g : ℂ))⁻¹ • H.unaryPull (p g) (H.unary.gr.proj i x))) :
      P (H.unary.gr.proj i) := by
    refine pane c⁻¹ _ ⟨fun g x => ((H.unaryPull (p g)).proj i x).symm,fun x => ?_⟩
    simp only [twist_run, MonoidHom.inv_apply,Units.val_inv_eq_inv_val]
    exact k x
  have e : ContinuousLinearMap.id ℂ H.unary =
      H.unary.gr.proj 0 + H.unary.gr.proj 1 + H.unary.gr.proj 2 := by
    ext x
    simp [H.q.proj_eq,H.q.decomp]
  let c : Γ →* ℂ := {
    toFun g := (Real.exp ((p g).1.toAdd / 2) : ℂ)
    map_one' := by simp
    map_mul' := by simp [add_div,Real.exp_add] }
  let d : Γ →* ℂ := {
    toFun g := (TimeGroup.scale (p g) : ℂ)
    map_one' := by simp [TimeGroup.scale_one]
    map_mul' := by simp [TimeGroup.scale_mul] }
  rw [e]
  refine add _ _ (add _ _ (step _ 1 ?_) (step _ c.toHomUnits ?_)) (step _ d.toHomUnits ?_)
  · intro x
    simp [H.q.proj_eq]
    exact Tight.const _
  · intro x
    have u (g v) : H.pull (p g) v = (c.toHomUnits g : ℂ) • H.ρ (p g)⁻¹ v := rfl
    have k (g) : c g ≠ 0 := (c.toHomUnits g).ne_zero
    simpa [H.q.proj_eq,u,smul_smul,k] using
      ((h (H.q.mid x)).comp (fun g => (p g)⁻¹)).map H.q.form.continuous
  · intro x
    have u (g v) : H.unaryPull (p g) (H.q.last v) =
        (d.toHomUnits g : ℂ) • H.q.last v := by
      apply H.q.ext <;> simp
      exact Or.inl rfl
    have k (g) : d g ≠ 0 := (d.toHomUnits g).ne_zero
    simp [H.q.proj_eq,u,smul_smul,k]
    exact Tight.const _

variable (K Γ n)

/-- A left action by substitutions. -/
structure Routine where
  sub : Γ → (free (TimeGroup K) n ⟶ free (TimeGroup K) n)
  one : sub 1 = 𝟙 _
  mul (g k) : sub (g*k) = sub k ≫ sub g

variable {K Γ n}

variable (s : Routine K Γ n)

def action : RAct Γ (H.R n) where
  run g := (H.pullR (s.sub g)).L
  start _ := by simp [s.one]
  step _ _ _ := by simp [s.mul,pullR_comp]

namespace Routine
omit [TopologicalSpace K]

/-- Action through the pure changes of pose. -/
def pose (p : Fin n → Γ →* TimeGroup K) : Routine K Γ n where
  sub g := toFree fun i => ⟨i,p i g⟩
  one := by ext <;> simp
  mul _ _ := by ext <;> simp

def permutation : Γ →* Equiv.Perm (Fin n) where
  toFun g :=
    { toFun i := ((s.sub g⁻¹).label i).leg
      invFun i := ((s.sub g).label i).leg
      left_inv i := by
        change (((s.sub g ≫ s.sub g⁻¹).label i)).leg = i
        rw [← s.mul,inv_mul_cancel,s.one]
        rfl
      right_inv i := by
        change (((s.sub g⁻¹ ≫ s.sub g).label i)).leg = i
        rw [← s.mul,mul_inv_cancel,s.one]
        rfl }
  map_one' := by ext; simp [s.one]
  map_mul' g k := by ext; simp [s.mul]

lemma ker_leg (g : s.permutation.ker) (i) : ((s.sub g).label i).leg = i := by
  change (s.permutation g).symm i = i
  rw [show s.permutation g = 1 from g.prop]
  rfl

def part (i : Fin n) : s.permutation.ker →* TimeGroup K where
  toFun g := ((s.sub g).label i).z
  map_one' := by simp [s.one]
  map_mul' g k := by simp [s.mul,s.ker_leg]
end Routine

lemma act_pose (p : Fin n → Γ →* TimeGroup K) (g) :
    H.action (.pose p) g = (powMap (fun i => H.unaryPull (p i g))).L := rfl

private lemma pose_wood (h : H.TightForms) (p : Fin n → Γ →* TimeGroup K) :
    (H.action (.pose p)).Wood := by
  induction n using powRec with
  | zero =>
    have k (g x) : H.action (.pose p) g x = x := by
      change H.pullR ((Routine.pose p).sub g) x = _
      rw [show H.pullR ((Routine.pose p).sub g) = SHom.id _ from
        pow_ext (fun i => Fin.elim0 i)]
      rfl
    intro P pane _
    refine pane 1 _ ⟨fun _ _ => rfl,fun x => ?_⟩
    simp [twist_run,k]
    exact Tight.const _
  | one =>
    have e : H.action (.pose p) = H.oneAction (p 0) := by
      refine RAct.ext fun g x => ?_
      rw [act_pose,powMap_one]; rfl
    rw [e]
    exact H.one_wood _ h
  | succ n ih =>
    refine ((H.one_wood (p 0) h).tensor (ih fun i => p i.succ)).transport
      (H.unary.tensEquiv (H.R (n+1))).toContinuousLinearEquiv ?_
    intro g x
    rw [RAct.tensor_run,act_pose,act_pose]
    induction x with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ hx hy => simp only [map_add,hx,hy]
    | tmul =>
      rw [powMap_succ]
      simp
      rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem action_tame (h : H.TightForms) (a : RAct Γ E) :
    (a.tensor (H.action s)).Tame ∧
    (a.Semisimple → (a.tensor (H.action s)).Spots) := by
  have k : (H.action s).res s.permutation.ker.subtype =
      H.action (.pose s.part) := by
    refine RAct.ext fun g x => ?_
    change H.pullR (s.sub g) x = H.pullR ((Routine.pose s.part).sub g) x
    have : s.sub g = (Routine.pose s.part).sub g := by
      exact Context.hom_ext (fun i => Label.ext (s.ker_leg g i) rfl)
    rw [this]
  exact RAct.ker_tensor _ _ s.permutation (by rw [k]; exact H.pose_wood h _)

end OAI.NumberTheory.Langlands.Harmonic
