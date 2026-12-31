module

public import OAI.NumberTheory.Langlands.Harmonic.Presentation
public import OAI.NumberTheory.Langlands.Arena.Defect
import OAI.NumberTheory.Langlands.Arena.Presentation

/-!
# Equivariant quadratic presentation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open Arena PTensor FundamentalCurve.Context CategoryTheory

variable {K : Type} [Group K] [TopologicalSpace K]
  (H : Harmonic K)
  {n m : ℕ}
  {M N : Cutoff}

namespace Present

structure Frame where
  a : H
  b : H
  normal : H.quat.omega a b = 1
  eigen (z) : ∃ α β : ℂ, H.pull z a = α • a ∧ H.pull z b = β • b

variable {H}

lemma exists_frame (h : H.HasLine) : Nonempty (Frame H) := by
  obtain ⟨v,hv,h⟩ := h
  let a := ((‖v‖ : ℂ)⁻¹) • v
  have ha : ‖a‖ = 1 := by simp [a,norm_smul,hv]
  refine ⟨a,H.quat.J a,by
    simp [QuatStr.omega_apply, inner_self_eq_norm_sq_to_K,ha], fun z => ?_⟩
  obtain ⟨c,hc⟩ := h z⁻¹
  let α := (Real.exp (z.1.toAdd / 2) : ℂ) * c
  have hx : H.pull z a = α • a := by
    rw [pull,smul_apply]
    dsimp only [a,α]
    rw [map_smul,hc]
    simp only [smul_smul]
    congr 1
    ring
  exact ⟨α,starRingEnd ℂ α,hx,by rw [pull_J,hx,map_smulₛₗ]⟩

variable (g : Frame H)

lemma scale {z α β} (ha : H.pull z g.a = α • g.a) (hb : H.pull z g.b = β • g.b) :
    (TimeGroup.scale z : ℂ) = α * β := by
  simpa [ha,hb,g.normal,mul_comm] using (H.omega_pull z g.a g.b).symm

variable (N)

local notation "A" => exterior H N
local notation "δ" => Exterior.form H N
local notation "p" => H.modelOne N
local notation "ω" => H.quat.omega

def e : A := δ g.a * δ g.b

lemma homog_e : (A).gr.Homog 2 (e N g) :=
  (A).homog_mul (Exterior.homog_form _ _ _) (Exterior.homog_form _ _ _)

lemma p_e : p (e N g) = H.ornt := by
  rw [e,map_mul,modelOne_form,modelOne_form,form_mul_form,g.normal,one_smul]

lemma e_zero : e N g * δ g.b = 0 := by
  rw [e,mul_assoc,(A).square_zero (Exterior.homog_form _ _ _),mul_zero]

local notation "m" z:max => Exterior.map (le_refl (N : ℕ)) (H.pull z)

lemma pull_e (z) : (m z) (e N g) = (TimeGroup.scale z : ℂ) • e N g := by
  obtain ⟨α,β,ha,hb⟩ := g.eigen z
  rw [e,map_mul,Exterior.map_form,Exterior.map_form,ha,hb,scale g ha hb,map_smul,map_smul,
    smul_mul_assoc,mul_smul_comm,smul_smul]

def s : H.unary →L[ℂ] A :=
  H.q.aug.smulRight 1 + (δ).comp H.q.mid + H.q.top.smulRight (e N g)

lemma s_apply (x) :
    s N g x = H.q.aug x • (1 : A) + δ (H.q.mid x) + H.q.top x • e N g := rfl

lemma split (x) : p (s N g x) = x := by
  rw [s_apply,map_add,map_add,map_smul,map_one,modelOne_form,map_smul,p_e,smul_ornt]
  exact H.q.decomp x

lemma s_pull (z x) :
    s N g (H.unaryPull z x) = (m z) (s N g x) := by
  simp [s_apply,pull_e,smul_smul,mul_comm,-Complex.coe_smul]

/-- Pairing relation. -/
def chord : H →L[ℂ] H →L[ℂ] (A).gr.piece 2 :=
  (ContinuousLinearMap.compL ℂ _ _ _ ((A).gr.coord 2)).comp
    ((A).mul.bilinearComp δ δ -
      ((ContinuousLinearMap.smulRightL ℂ _ _).flip (e N g)).comp ω)

lemma chord_val (v w) : (chord N g v w).val = δ v * δ w - ω v w • e N g := by
  change (A).gr.proj 2 (δ v * δ w - ω v w • e N g) = _
  have h : (A).gr.Homog 2 (δ v * δ w) :=
    (A).homog_mul (Exterior.homog_form _ _ _) (Exterior.homog_form _ _ _)
  rw [map_sub,h.proj_self,map_smul,(homog_e N g).proj_self]

lemma chord_kernel (v w) : p (chord N g v w).val = 0 := by
  rw [chord_val,map_sub,map_mul,modelOne_form,modelOne_form,form_mul_form,map_smul,p_e,sub_self]

lemma chord_pull (z v w) :
    (m z).grade 2 (chord N g v w) = chord N g (H.pull z v) (H.pull z w) := by
  apply Subtype.ext
  simp [chord_val,pull_e,omega_pull,smul_smul,mul_comm,-Complex.coe_smul]

lemma chord_goal (v) :
    (chord N g v g.a).val * δ g.b = δ v * e N g := by
  rw [chord_val,sub_mul,smul_mul_assoc,e_zero,smul_zero,sub_zero,mul_assoc]; rfl

def D : H →L[ℂ] H.unary →L[ℂ] (A).Q :=
  (ContinuousLinearMap.compL ℂ _ _ _ ((tmul ℂ).flip 1)).comp
    ((chord N g).bilinearComp (.id _ _) H.q.mid) +
  (tmul ℂ).bilinearComp ((chord N g).flip g.a) (H.q.top.smulRight (δ g.b))

lemma D_apply (v x) :
    D N g v x =
      chord N g v (H.q.mid x) ⊗πₜ[ℂ] (1:A) +
      H.q.top x • (chord N g v g.a ⊗πₜ[ℂ] δ g.b) := by
  rw [← map_smul]; rfl

def data : Defect p δ where
  s := s N g
  split := split N g
  unit := by simp [s_apply]
  D := D N g
  test v x := by simp [D_apply,chord_kernel]
  defect v x := by
    rw [D_apply,map_add,map_smul,mu_tmul,mul_one,mu_tmul,chord_goal,chord_val,modelOne_form]
    simp [s_apply,top_mul,H.q.mid_mul,mul_add,H.q.aug_mul]
    abel

lemma data_pull (z) : (data N g).Comm (H.pull z) (m z) (H.unaryPull z) where
  on_f := Exterior.map_form _ _
  on_p x := by
    have : (p).comp (m z) = (H.unaryPull z).comp p :=
      Exterior.ext fun v => by simp [modelOne_form]
    exact DFunLike.congr_fun this x
  on_s := s_pull N g z
  on_D v x := by
    obtain ⟨α,β,ha,hb⟩ := g.eigen z
    change D N g _ _ = (m z).mapQ (D N g _ _)
    simp [D_apply,chord_pull,ha,hb,scale g ha hb,smul_smul,mul_comm,mul_assoc]

end Present

variable {H}

/-- Presentation for all tensor powers. Only an eigenline is needed. -/
theorem HasLine.presented (h : H.HasLine) : H.Presented := by
  obtain ⟨g⟩ := Present.exists_frame h
  intro N n
  obtain ⟨T,hT,hleg,hperm⟩ := (Present.data N g).presentation.exists_pow (n := n)
  refine ⟨T,hT,fun s hs => ?_⟩
  let σ := Equiv.ofBijective _ hs
  let z (i : Fin n) := (s.label i).z
  let f (i : Fin n) := Exterior.map (le_refl (N : ℕ)) (H.pull (z i))
  let r (i : Fin n) := H.unaryPull (z i)
  have hf : H.pullB (le_refl N) s = ((exterior H N).perm σ).comp (powMap f) :=
    pow_ext fun i x => by rw [pullB_leg,SHom.comp_apply,powMap_leg,perm_leg]; rfl
  have hr : H.pullR s = (H.unary.perm σ).comp (powMap r) :=
    pow_ext fun i x => by rw [pullR_leg,SHom.comp_apply,powMap_leg,perm_leg]; rfl
  rw [hf,hr]
  exact (hperm σ).comp (hleg f r fun i => (Present.data_pull N g (z i)).presentation)

end OAI.NumberTheory.Langlands.Harmonic
