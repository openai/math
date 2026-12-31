module

public import OAI.NumberTheory.Langlands.Plaques.PlaqueDefs
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Weights for marked cycles

P4 mark:integral, P5 mark:aggregate. Keep a single ambient sup normed space and
various submodules.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Plaques

open Filter Set Topology MulOpposite

def BFun (D : Type*) : Type _ := ↥(lp (fun _ : D ↦ ℂ) ⊤)

variable {D J : Type*}
instance : NormedAddCommGroup (BFun D) := by unfold BFun; infer_instance
instance : NormedSpace ℂ (BFun D) := by
  exact inferInstanceAs (NormedSpace ℂ ↥(lp (fun _ : D ↦ ℂ) ⊤))
instance : CompleteSpace (BFun D) := by
  exact inferInstanceAs (CompleteSpace ↥(lp (fun _ : D ↦ ℂ) ⊤))
def BFun.eval (f : BFun D) : D → ℂ := f.1
instance : CoeFun (BFun D) (fun _ ↦ D → ℂ) := ⟨BFun.eval⟩

theorem norm_apply_le (f : BFun D) (x : D) : ‖f x‖ ≤ ‖f‖ :=
  lp.norm_apply_le_norm (by simp) f x

@[ext] theorem bfun_ext {f g : BFun D} (h : ∀ x, f x = g x) : f = g :=
  lp.ext (funext h)

lemma norm_le {f : BFun D} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, ‖f x‖ ≤ c) : ‖f‖ ≤ c :=
  lp.norm_le_of_forall_le hc h

def evalCLM (x : D) : BFun D →L[ℂ] ℂ :=
  LinearMap.mkContinuous { toFun := (· x), map_add' := by intros; rfl, map_smul' := by intros; rfl }
    1 (fun f ↦ by rw [one_mul]; exact norm_apply_le f x)

@[simp] lemma evalCLM_apply (x : D) (f : BFun D) : evalCLM x f = f x := rfl

namespace BFun

variable (f g : BFun D) (x : D)

@[simp] lemma zero_apply : (0 : BFun D) x = 0 := rfl
@[simp] lemma add_apply : (f + g) x = f x + g x := rfl
@[simp] lemma neg_apply : (-f) x = -f x := rfl
@[simp] lemma sub_apply : (f - g) x = f x - g x := rfl
@[simp] lemma smul_apply (c : ℂ) : (c • f) x = c • f x := rfl
@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (u : ι → BFun D) :
    (∑ i ∈ s, u i) x = ∑ i ∈ s, u i x := map_sum (evalCLM x) u s

end BFun

def mkFun (f : D → ℂ) (c : ℝ) (h : ∀ x, ‖f x‖ ≤ c) : BFun D :=
  ⟨f, memℓp_infty ⟨c, by rintro _ ⟨x, rfl⟩; exact h x⟩⟩

@[simp] lemma mkFun_apply (f : D → ℂ) (c : ℝ) (h) (x : D) : mkFun f c h x = f x := rfl

/-- Plaque weight one. -/
def ind (s : Set D) : BFun D :=
  mkFun (s.indicator (fun _ ↦ 1)) 1 (by intro; simp [Set.indicator]; split <;> simp)

lemma ind_apply (s : Set D) (x : D) : ind s x = s.indicator (fun _ ↦ 1) x := rfl

def pull {D' : Type*} (e : D' → D) : BFun D →L[ℂ] BFun D' :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkFun (fun x ↦ f (e x)) ‖f‖ (fun _ ↦ norm_apply_le f _)
      map_add' := by intros; exact bfun_ext fun _ ↦ rfl
      map_smul' := by intros; exact bfun_ext fun _ ↦ rfl }
    1 (fun f ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg _) (fun x ↦ norm_apply_le f (e x)))

@[simp] lemma pull_apply {D' : Type*} (e : D' → D) (f : BFun D) (x : D') :
    pull e f x = f (e x) := rfl

lemma pull_ind {D' : Type*} (e : D' → D) (s : Set D) :
    pull e (ind s) = ind (e ⁻¹' s) := by
  apply bfun_ext; intro x
  by_cases h : e x ∈ s <;> simp [ind_apply, indicator, h]

variable [Group J] [MulAction Jᵐᵒᵖ D]

/-- Left translation (pullback by right action). -/
def act (j : J) : BFun D →L[ℂ] BFun D := pull (op j • ·)

@[simp] lemma act_apply (j : J) (f : BFun D) (x : D) : act j f x = f (op j • x) := rfl

lemma act_ind (j : J) (s : Set D) : act j (ind s) = ind ((op j • ·) ⁻¹' s) := pull_ind _ _

lemma act_mul (i j : J) (f : BFun D) : act (i*j) f = act i (act j f) :=
  bfun_ext fun _ ↦ by simp [mul_smul]

@[simp] lemma act_one (f : BFun D) : act (1 : J) f = f :=
  bfun_ext fun _ ↦ by simp

def fixedFun (U : Subgroup J) : Submodule ℂ (BFun D) where
  carrier := {f | ∀ j ∈ U, act j f = f}
  zero_mem' _ _ := map_zero _
  add_mem' hf hg j hj := by rw [map_add, hf j hj, hg j hj]
  smul_mem' c _ hf j hj := by rw [map_smul, hf j hj]

lemma mem_fixedFun (f : BFun D) (U : Subgroup J) :
    f ∈ fixedFun U ↔ ∀ j ∈ U, act j f = f := Iff.rfl

variable [TopologicalSpace J]

variable (J D) in
def smoothFun : Submodule ℂ (BFun D) where
  carrier := {f | ∀ᶠ j : J in 𝓝 1, act j f = f}
  zero_mem' := Eventually.of_forall fun _ ↦ map_zero _
  add_mem' hf hg := (hf.and hg).mono fun _ ⟨hf', hg'⟩ ↦ by rw [map_add, hf', hg']
  smul_mem' c _ hf := hf.mono fun _ hf' ↦ by rw [map_smul, hf']

variable (P : Plaques J D)

def simple : Submodule ℂ (BFun D) := Submodule.span ℂ (ind '' P.small)

/-- All weights are smooth by convention. -/
def weights : Submodule ℂ (BFun D) := P.simple.topologicalClosure ⊓ smoothFun D J

lemma ind_mem_simple {s : Set D} (h : s ∈ P.small) : ind s ∈ P.simple :=
  Submodule.subset_span ⟨_, h, rfl⟩

lemma simple_le (V : Submodule ℂ (BFun D)) (h : ∀ s ∈ P.small, ind s ∈ V) :
    P.simple ≤ V :=
  Submodule.span_le.mpr (by rintro _ ⟨_,hs,rfl⟩; exact h _ hs)

lemma simple_le_weights : P.simple ≤ P.weights := by
  refine le_inf (Submodule.le_topologicalClosure _) (P.simple_le _ fun s hs ↦ ?_)
  exact (P.smooth (P.sub hs)).mono fun _ hj ↦ by rw [act_ind, hj]

lemma act_simple (j : J) {f : BFun D} (h : f ∈ P.simple) : act j f ∈ P.simple := by
  refine P.simple_le (P.simple.comap (act j).toLinearMap) ?_ h
  intro s hs
  change act j (ind s) ∈ P.simple
  rw [act_ind]
  exact P.ind_mem_simple (P.trans_small hs j)

lemma weights_smooth {f : BFun D} (h : f ∈ P.weights) :
    ∀ᶠ j : J in 𝓝 1, act j f = f := h.2

lemma act_weights [IsTopologicalGroup J] (j : J) {f : BFun D} (h : f ∈ P.weights) :
    act j f ∈ P.weights := by
  have cm : MapsTo (act j) (P.simple : Set (BFun D)) ↑P.simple := fun _ ↦ P.act_simple j
  refine ⟨cm.closure (act j).continuous h.1, ?_⟩
  have ct : Tendsto (fun b ↦ j⁻¹ * b * j) (𝓝 1) (𝓝 1) := by
    have : Continuous (fun b ↦ j⁻¹ * b * j) := by fun_prop
    simpa using this.tendsto 1
  refine (ct.eventually (P.weights_smooth h)).mono fun b hb ↦ ?_
  calc act b (act j f) = act j (act (j⁻¹ * b * j) f) := by rw [← act_mul, ← act_mul]; group
       _ = _ := by rw [hb]

end OAI.NumberTheory.Langlands.Plaques
