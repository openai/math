module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.JetTaylor

/-! Taylor functoriality. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open Filter Topology Asymptotics

variable {ι : Type} [Fintype ι] {f g : (ι → ℂ) → ℂ}
variable {r : ℕ}

theorem jet_eq_of_little (hg : AnalyticAt ℂ g 0)
    (h : (fun x => f x - g x) =o[𝓝 0] (fun x => ‖x‖^r)) :
    jet r f = jet r g := by
  obtain ⟨p,e,hp⟩ := jet_poly r hg
  rw [e]
  apply jet_eq_mk
  simpa using h.add hp

theorem jet_congr (r : ℕ) (h : f =ᶠ[𝓝 0] g) :
    jet r f = jet r g := by
  by_cases hf : ∃ p : MvPolynomial ι ℂ,
      (fun x => f x - p.eval x) =o[𝓝 0] (fun x => ‖x‖^r)
  · obtain ⟨p,hp⟩ := hf
    rw [jet_eq_mk p hp]
    exact (jet_eq_mk p (hp.congr' (h.sub .rfl) .rfl)).symm
  · unfold jet
    rw [dite_eq_right hf,dite_eq_right]
    rintro ⟨p,hp⟩
    exact hf ⟨p,hp.congr' (h.symm.sub .rfl) .rfl⟩

theorem jet_eval (r : ℕ) (p : MvPolynomial ι ℂ) :
    jet r (fun x => p.eval x) = Jet.mk r p := by
  apply jet_eq_mk
  simp

@[simp] theorem jet_const (r : ℕ) (c : ℂ) :
    jet r (fun _ : ι → ℂ => c) = algebraMap ℂ (Jet ι r) c := by
  simpa using jet_eval r (MvPolynomial.C (σ := ι) c)

@[simp] theorem jet_X (r : ℕ) (i : ι) :
    jet r (fun x => x i) = Jet.X r i := by
  simpa using jet_eval r (MvPolynomial.X i)

theorem jet_add (r : ℕ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet r (fun x => f x + g x) = jet r f + jet r g := by
  obtain ⟨p,e,h⟩ := jet_poly r hf
  obtain ⟨q,d,k⟩ := jet_poly r hg
  rw [e,d,← map_add]
  apply jet_eq_mk
  simpa only [map_add, add_sub_add_comm] using h.add k

theorem jet_mul (r : ℕ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet r (fun x => f x * g x) = jet r f * jet r g := by
  apply Jet.line_ext
  intro v n hn
  have hi : AnalyticAt ℂ (fun z : ℂ => f (z • v)) 0 := by
    apply AnalyticAt.comp (by simpa) (by fun_prop)
  have hj : AnalyticAt ℂ (fun z : ℂ => g (z • v)) 0 := by
    apply AnalyticAt.comp (by simpa) (by fun_prop)
  rw [Jet.line_mul v hn, line_jet (hf.fun_mul hg) v hn,
    taylorSeries_fun_mul hi hj, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_antidiagonal] at hi
  rw [line_jet hf v (by omega), line_jet hg v (by omega)]

def analyticAlgebra (ι : Type) [Fintype ι] : Subalgebra ℂ ((ι → ℂ) → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  add_mem' := AnalyticAt.add
  mul_mem' := AnalyticAt.mul
  algebraMap_mem' _ := analyticAt_const

def jetHom (r : ℕ) : analyticAlgebra ι →ₐ[ℂ] Jet ι r where
  toFun f := jet r f.val
  map_add' f g := jet_add r f.property g.property
  map_mul' f g := jet_mul r f.property g.property
  commutes' c := jet_const r c
  map_zero' := (jet_const r 0).trans (map_zero _)
  map_one' := (jet_const r 1).trans (map_one _)

theorem jetHom_apply (r : ℕ) (u : analyticAlgebra ι) :
    jetHom r u = jet r u.val := rfl

theorem jet_neg (r : ℕ) (hf : AnalyticAt ℂ f 0) :
    jet r (fun x => -f x) = -jet r f :=
  map_neg (jetHom r) (⟨f,hf⟩ : analyticAlgebra ι)

theorem jet_sub (r : ℕ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet r (fun x => f x - g x) = jet r f - jet r g :=
  map_sub (jetHom r) (⟨f,hf⟩ : analyticAlgebra ι) ⟨g,hg⟩

theorem jet_sum (r : ℕ) {α : Type*} {s : Finset α}
    {u : α → (ι → ℂ) → ℂ} (hu : ∀ a ∈ s, AnalyticAt ℂ (u a) 0) :
    jet r (fun x => ∑ a ∈ s, u a x) = ∑ a ∈ s, jet r (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s hs ih =>
    rw [Finset.forall_mem_insert] at hu
    simp only [Finset.sum_insert hs]
    rw [jet_add _ hu.1, ih hu.2]
    exact Finset.analyticAt_fun_sum s hu.2

theorem jet_trunc {s} (h : s ≤ r) (hf : AnalyticAt ℂ f 0) :
    Jet.trunc h (jet r f) = jet s f := by
  obtain ⟨p,e,hp⟩ := jet_poly r hf
  rw [e,Jet.trunc_mk]
  symm
  apply jet_eq_mk
  rcases h.eq_or_lt with rfl|hl
  · exact hp
  exact hp.trans ((isLittleO_pow_pow hl).comp_tendsto (k := fun x => ‖x‖)
    (by simpa using (tendsto_id (x := 𝓝 (0 : ι → ℂ))).norm))

theorem jet_aeval (r : ℕ) {α : Type} {u : (ι → ℂ) → α → ℂ}
    (hu : ∀ a, AnalyticAt ℂ (fun x => u x a) 0)
    (p : MvPolynomial α ℂ) :
    jet r (fun x => MvPolynomial.aeval (u x) p) =
      MvPolynomial.aeval (fun a => jet r (fun x => u x a)) p := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add p q a b =>
    simp only [map_add]
    rw [jet_add _ (.aeval_mvPolynomial hu p) (.aeval_mvPolynomial hu q), a,b]
  | mul_X p i a =>
    simp only [map_mul, MvPolynomial.aeval_X]
    rw [jet_mul _ (.aeval_mvPolynomial hu p) (hu i), a]

theorem jet_comp_alg {κ : Type} [Fintype κ] {u : (κ → ℂ) → ι → ℂ}
    (hf : AnalyticAt ℂ f 0) (hu : AnalyticAt ℂ u 0) (h0 : u 0 = 0)
    (φ : Jet ι r →ₐ[ℂ] Jet κ r) (hφ : ∀ i, φ (Jet.X r i) = jet r (fun x => u x i)) :
    jet r (fun x => f (u x)) = φ (jet r f) := by
  obtain ⟨p,e,hp⟩ := jet_poly r hf
  have ha (i) : AnalyticAt ℂ (fun x => u x i) 0 :=
    (analyticAt_pi_iff (f := fun i x => u x i)).mp hu i
  have hp' : AnalyticAt ℂ (fun x => MvPolynomial.aeval (u x) p) 0 :=
    .aeval_mvPolynomial ha p
  rw [jet_eq_of_little hp' (f := fun x => f (u x)), e, jet_aeval _ ha]
  · have eq : MvPolynomial.aeval (fun i => jet r (fun x => u x i)) = φ.comp (Jet.mk r) := by
      ext i
      simp [hφ]
    exact DFunLike.congr_fun eq p
  · simp_rw [MvPolynomial.aeval_eq_eval]
    exact little_comp hp hu.differentiableAt h0

theorem jet_rename (r : ℕ) {κ : Type} [Fintype κ] (g : ι → κ)
    (hf : AnalyticAt ℂ f 0) :
    jet r (fun x => f (fun i => x (g i))) = Jet.rename g (jet r f) :=
  jet_comp_alg hf (analyticAt_pi_iff.mpr (fun i =>
    (analyticAt_pi_iff (f := fun j (x : κ → ℂ) => x j)).mp analyticAt_id (g i))) rfl _ (by simp)

end OAI.NumberTheory.Transcendence.MixedTate.Jets
