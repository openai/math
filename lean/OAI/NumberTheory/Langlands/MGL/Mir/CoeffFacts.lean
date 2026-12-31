module

public import OAI.NumberTheory.Langlands.MGL.Mir.Radical
public import OAI.NumberTheory.Langlands.MGL.WhittakerCoeff
public import OAI.NumberTheory.Langlands.AutDefs
public import OAI.NumberTheory.Langlands.RS.Integral
public import OAI.NumberTheory.Langlands.GlobalCharacter
public import OAI.NumberTheory.Langlands.MGL.Diagram
import OAI.NumberTheory.Langlands.ParabolicTop

/-!
# Whittaker period: continuity and symmetry
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.MGL.Mir
open _root_.MeasureTheory

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)
local notation "N" => unip n (Adele F)
local notation "R" => MonoidHom.range (rat : MGL n F →* G)
local notation "Ψ" => AddCharacter (Adele F)

/-- Inverse Whittaker character (extended outside N). -/
def twist (ψ : Ψ) (u : G) : ℂ := (ψ (simpleSum u) : ℂ)⁻¹

theorem twist_whit (ψ : Ψ) (u : N) : twist ψ u.val = (ψ.whit u)⁻¹ := rfl

@[simp] theorem norm_twist (ψ : Ψ) (u : G) : ‖twist ψ u‖ = 1 := by simp [twist]

@[simp] theorem twist_one (ψ : Ψ) : twist ψ (1 : G) = 1 := by simp [twist]

theorem continuous_twist (ψ : Ψ) : Continuous (twist (n := n) ψ) := by
  unfold twist
  refine Continuous.inv₀ (by fun_prop) ?_
  exact fun _ => Circle.coe_ne_zero _

theorem twist_mul (ψ : Ψ) {u v : G} (hu : u ∈ N) (hv : v ∈ N) :
    twist ψ (u*v) = twist ψ u * twist ψ v := by
  simp [twist, simpleSum_mul hu hv,mul_comm]

theorem twist_test {ψ : Ψ} (hψ : ψ.IsGlobal) : PeriodTest (twist (n := n) ψ) := by
  refine ⟨continuous_twist ψ, ?_⟩
  rintro _ hγ ⟨γ,rfl⟩ u hu
  rw [twist_mul ψ hγ hu,twist]
  have e : simpleSum (rat γ) = algebraMap F (Adele F) (simpleSum γ) :=
    simpleSum_map _ _
  rw [e, hψ.2, Circle.coe_one,inv_one,one_mul]

theorem coeff_def (ψ : Ψ) (f : G → ℂ) (g) :
    whittakerCoeff ψ f g = period (Blocks.ones n) (fun u => f (u * g) * twist ψ u) := rfl

section

variable [HaveUnipotentDHaar F] {f : MGL n (Adele F) → ℂ}

theorem coeff_integrable (ψ : Ψ) (hf : NForm f) (g) :
    Integrable (fun u : N => f (u.val * g) * (ψ.whit u)⁻¹) (unipDHaar n F) :=
  twist_integrable (Blocks.ones n) hf g (continuous_twist ψ) (norm_twist ψ)

theorem coeff_add (ψ : Ψ) {f' : G → ℂ} (hf : NForm f) (hf' : NForm f') :
    whittakerCoeff ψ (f + f') = whittakerCoeff ψ f + whittakerCoeff ψ f' := by
  funext g
  simp only [Pi.add_apply,whittakerCoeff,add_mul]
  exact integral_add (coeff_integrable ψ hf g) (coeff_integrable ψ hf' g)

theorem coeff_cont (ψ : Ψ) (hf : NForm f) :
    Continuous (whittakerCoeff ψ f) :=
  twist_cont (Blocks.ones n) hf (continuous_twist ψ) (norm_twist ψ)

theorem coeff_family (ψ : Ψ)
    {X : Type*} [TopologicalSpace X] {f : X → G → ℂ}
    (hc : Continuous (Function.uncurry f)) (hr : ∀ x γ g, f x (rat γ * g) = f x g) :
    Continuous (Function.uncurry fun x => whittakerCoeff ψ (f x)) :=
  twist_continuous (Blocks.ones n) hc
    (fun x => NForm.full (hc.comp (continuous_const.prodMk continuous_id)) (hr x))
    (continuous_twist ψ) (norm_twist ψ)

theorem coeff_whittaker {ψ : Ψ} (hψ : ψ.IsGlobal) (hf : NForm f) :
    ψ.IsWhittaker (whittakerCoeff ψ f) := by
  intro v g
  rw [coeff_def,coeff_def,mul_comm,
    ← period_right _ ((hf.right g).mul (twist_test hψ)) v.1 v.2]
  apply period_factor
  intro u hu
  rw [twist_mul ψ hu v.2,twist_whit,mul_assoc,mul_assoc,
    mul_assoc,inv_mul_cancel₀ (ψ.whit_ne_zero v),mul_one]

end

/-! ## Diagram symmetry -/

theorem cont_diagram : Continuous (diagram (n := n) («R» := Adele F)) :=
  (continuous_const.mul continuous_contragredient).mul continuous_const

theorem rat_long : rat (long n F) = long n (Adele F) := map_long _

theorem diagram_rat : ∀ x ∈ R, diagram x ∈ R := by
  rintro _ ⟨x,rfl⟩
  refine ⟨diagram x,?_⟩
  have e : rat (contragredient x) = contragredient (rat x) :=
    map_contragredient _ _
  simp [diagram_apply, e, rat_long]

theorem diagram_identity {f : G → ℂ} (hr : ∀ γ g, f (rat γ * g) = f g)
    (u g : G) :
    f (diagram u * (long n (Adele F) * contragredient g)) = f (contragredient (u*g)) := by
  rw [← mul_assoc, ← long_mul_contragredient, mul_assoc,map_mul, ← rat_long, hr]

theorem coeff_tilde [HaveUnipotentDHaar F]
    {ψ : Ψ} (hψ : ψ.IsGlobal) {f : G → ℂ}
    (hc : Continuous f) (hr : ∀ γ g, f (rat γ * g) = f g) :
    whittakerCoeff ψ⁻¹ (fun g => f (contragredient g)) =
      RS.tilde (whittakerCoeff ψ f) := by
  funext g
  rw [RS.tilde,coeff_def,coeff_def]
  symm
  refine (period_change _ (Blocks.ones n)
    (((NForm.full hc hr).right _).mul (twist_test hψ))
    diagram cont_diagram diagram_mem_unip diagram_rat).trans ?_
  apply period_congr
  intro u hu
  rw [diagram_identity hr,twist,twist,simpleSum_diagram hu]
  simp

theorem diagram_bin {a b : ℕ} (h : a+b=n) (h' : b+a=n)
    {T : Type} [CommRing T] {u : MGL n T}
    (hu : u ∈ (Blocks.bin a b h).unipotent T) :
    diagram u ∈ (Blocks.bin b a h').unipotent T := by
  let s := Blocks.bin a b h
  let t := Blocks.bin b a h'
  have idx (i : Fin n) : s.idx i.rev = !(t.idx i) := by
    cases e : t.idx i
    · have hi := (Blocks.idx_bin_eq_false h' i).mp e
      exact (Blocks.idx_bin_eq_true h i.rev).mpr (by simp [Fin.val_rev]; omega)
    · have hi := (Blocks.idx_bin_eq_true h' i).mp e
      exact (Blocks.idx_bin_eq_false h i.rev).mpr (by simp [Fin.val_rev]; omega)
  refine t.mem_unipotent.mpr fun i j hj => ?_
  have hi : s.idx i.rev ≤ s.idx j.rev := by
    rw [idx,idx]
    revert hj
    cases t.idx i <;> cases t.idx j <;> decide
  rw [diagram_entry,s.mem_unipotent.mp ((s.unipotent T).inv_mem hu) hi]
  simp [Matrix.one_apply,eq_comm]

theorem cusp_contra [HaveUnipotentDHaar F] {f : G → ℂ}
    (hc : Continuous f) (hr : ∀ γ g, f (rat γ * g) = f g)
    (hu : IsCuspidal f) : IsCuspidal (fun g => f (contragredient g)) := by
  intro a b h ha hb g
  have h' : b+a=n := by omega
  let g' := long n (Adele F) * contragredient g
  let s := Blocks.bin b a h'
  let t := Blocks.bin a b h
  have hmem (x : G) : diagram x ∈ s.unipotent (Adele F) ↔ x ∈ t.unipotent (Adele F) :=
    ⟨fun hx => by simpa using diagram_bin h' h hx,diagram_bin h h'⟩
  have e := period_change s t ((NForm.full hc hr).right g')
    diagram cont_diagram hmem diagram_rat
  refine Eq.trans ?_ (e.symm.trans (hu b a h' hb ha g'))
  exact period_congr t (f := fun u => f (contragredient (u*g)))
    (fun u _ => (diagram_identity hr u g).symm)

end OAI.NumberTheory.Langlands.MGL.Mir
