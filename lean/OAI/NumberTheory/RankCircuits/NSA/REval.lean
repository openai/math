/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.HMeasure
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

open Growth HMeasure

/-!
# Residue integral

Discrete integral of a legal residue-valued family against an
internal finite-support measure of moderate total mass.
-/

variable {I : Obj.{u}} {J : Obj.{v}} {G : Scale}

class Scale.ModMass (G : Scale) (μ : HMeasure I) : Prop where
  bound : G.Mod (mass μ)

theorem Scale.mod_mass (G : Scale) (μ : HMeasure I) [G.ModMass μ] : G.Mod (mass μ) :=
  ModMass.bound

instance (G : Scale) (P : HDist I) : G.ModMass (HDist.measure P) :=
  ⟨by rw [HDist.mass_eq]; trop⟩

instance (G : Scale) (i : I) : G.ModMass (dirac i) :=
  ⟨by rw [mass_dirac]; trop⟩

instance (μ : HMeasure I) (ν : HMeasure J) [G.ModMass μ] [G.ModMass ν] :
    G.ModMass (prod μ ν) :=
  ⟨by rw [mass_prod]; exact (G.mod_mass μ).mul (G.mod_mass ν)⟩

instance (μ : HMeasure I) [G.ModMass μ] (k : I → J) : G.ModMass (HMeasure.map μ k) :=
  ⟨by rw [mass_map]; exact G.mod_mass μ⟩

section

variable (μ : HMeasure I) [SlimSupport μ] {f g : I → ℝˢ}


omit [SlimSupport μ] in
private theorem bounds_aux (f : I ⟶ᵢ ℝˢ) :
    (mass μ = 0 ∧ eval μ f = 0) ∨
    (0 < mass μ ∧ ∃ i ∈ supp μ, ∃ j ∈ supp μ,
      mass μ * f i ≤ eval μ f ∧ eval μ f ≤ mass μ * f j) := by
  standardize
  rcases μ.mass_nonneg.eq_or_lt with e | e
  · left
    refine ⟨e.symm,?_⟩
    have h : μ.supp = ∅ := Finset.not_nonempty_iff_eq_empty.mp (by rw [μ.supp_nonempty_iff,← e]; simp)
    simp [μ.eval_eq,h]
  · right
    have h := μ.supp_nonempty_iff.mpr e
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image _ f h
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image _ f h
    refine ⟨e,i,hi,j,hj,?_,?_⟩
    · rw [← μ.eval_const]
      exact μ.mono_on hmin
    · rw [← μ.eval_const]
      exact μ.mono_on hmax

theorem heval_bounds (hf : Legal f) :
    (mass μ = 0 ∧ heval μ f = 0) ∨
    (0 < mass μ ∧ ∃ i ∈ supp μ, ∃ j ∈ supp μ,
      mass μ * f i ≤ heval μ f ∧ heval μ f ≤ mass μ * f j) := by
  obtain ⟨a,ha⟩ := hf.on_supp μ
  rw [heval_eq_eval _ _ ha]
  rcases bounds_aux μ a with h | ⟨p,i,hi,j,hj,k⟩
  · exact Or.inl h
  · right
    exact ⟨p,i,hi,j,hj,by rwa [← ha i hi, ← ha j hj]⟩

theorem heval_mod [G.ModMass μ] (hf : Legal f) (h : ∀ i ∈ supp μ, G.Mod (f i)) :
    G.Mod (heval μ f) := by
  rcases heval_bounds μ hf with h₀ | ⟨_,i,hi,j,hj,hb⟩
  · trop only [h₀]
  · trop only [G.mod_mass μ,h i hi,h j hj,hb]


theorem heval_ale {s : ℝˢ} (hm : mass μ ≼ₐ[s] 1)
    (hf : Legal f) (hg : Legal g) (h : ∀ i ∈ supp μ, f i ≤ₐ[s] g i) :
    heval μ f ≤ₐ[s] heval μ g := by
  have b := heval_bounds μ (f:=fun i => f i - g i) (by legal)
  rw [heval_sub μ hf hg] at b
  rcases b with h₀ | ⟨p,_,_,j,hj,_,hb⟩
  · trop only [h₀]
  · trop only [p,hb,hm,h j hj]

theorem heval_aeq {s : ℝˢ} (hm : mass μ ≼ₐ[s] 1)
    (hf : Legal f) (hg : Legal g) (h : ∀ i ∈ supp μ, f i =ₐ[s] g i) :
    heval μ f =ₐ[s] heval μ g := by
  trop only [heval_ale μ hm hf hg (fun i hi => by trop only [h i hi]),
             heval_ale μ hm hg hf (fun i hi => by trop only [h i hi])]

end


/--
Residue-valued integral. Meant for legal integrands, or more generally
integrands approximable on the support by an internal family.
-/
def reval (μ : HMeasure I) [G.ModMass μ] (f : I → G.R) : G.R := by
  classical
  exact if h : ∃ g : I → ℝˢ, Legal g ∧ ∀ i ∈ supp μ, g i =ₐ[G.v] (f i).val
    then G.res (heval μ h.choose) else 0

abbrev rexpect (P : HDist I) (f : I → G.R) : G.R :=
  reval (HDist.measure P) f

section

variable (μ : HMeasure I) [SlimSupport μ] [G.ModMass μ]

theorem reval_approx_on {f : I → G.R} {g : I → ℝˢ} (hg : Legal g)
    (h : ∀ i ∈ supp μ, g i =ₐ[G.v] (f i).val) :
    heval μ g =ₐ[G.v] (reval μ f).val := by
  have e := Exists.intro g (And.intro hg h) (p:=fun g : I → ℝˢ =>
    Legal g ∧ ∀ i ∈ supp μ, g i =ₐ[G.v] (f i).val)
  rw [reval, dite_eq_left e]
  have t := heval_aeq μ (G.mod_mass μ) hg e.choose_spec.1
    (fun i hi => by trop only [h i hi,e.choose_spec.2 i hi])
  have b := heval_mod μ (G:=G) hg (fun i hi => by rtrop only [h i hi])
  rtrop only [t,b]


theorem reval_approx {f : I → G.R} {g : I → ℝˢ} (hg : Legal g)
    (h : ∀ i, g i =ₐ[G.v] (f i).val) :
    heval μ g =ₐ[G.v] (reval μ f).val :=
  reval_approx_on μ hg fun i _ => h i

theorem reval_res_on {g : I → ℝˢ} (hg : Legal g) (hm : ∀ i ∈ supp μ, G.Mod (g i)) :
    reval μ (fun i => G.res (g i)) = G.res (heval μ g) :=
  (Scale.res_eq (reval_approx_on μ hg (fun i hi => Scale.res_approx (hm i hi)))).symm

theorem reval_res {g : I → ℝˢ} (hg : Legal g) (hm : ∀ i, G.Mod (g i)) :
    reval μ (fun i => G.res (g i)) = G.res (heval μ g) :=
  reval_res_on μ hg (fun i _ => hm i)

end


@[legal] theorem plot_reval {P : Probe} {K : P → Obj} {μ : ∀ i, HMeasure (K i)}
    [∀ i, SlimSupport (μ i)] {f : ∀ i, K i → G.R} {mass : ∀ i, G.ModMass (μ i)}
    (lK : Plot K) (lμ : Plot μ) (lf : Plot f) :
    Plot (fun i => reval (μ i) (f i)) := by
  have : ∀ i, Testable (SupportObj (μ i)) := fun _ => SlimSupport.test
  obtain ⟨g,hg,h⟩ := Legal.approxRes2 (f := fun i (x : SupportObj (μ i)) => f i (ival x))
    (by legal) (by legal)
  apply plot_iff_legal.mpr (legal_of_approx (fun i => heval (μ i) (pad (μ i) (g i))) (by legal) ?_)
  intro i
  apply reval_approx_on (μ i) (by legal)
  intro x hx
  have e := HFinset.mem_pred.mpr hx
  rw [pad_apply _ _ _ e]
  simpa only [ival_isub] using h i (isub x e)

theorem Legal.approxRes_on (μ : HMeasure I) [SlimSupport μ] {f : I → G.R} (hf : Legal f) :
    ∃ g : I ⟶ᵢ ℝˢ, ∀ x ∈ supp μ, g x =ₐ[G.v] (f x).val := by
  have : Testable (SupportObj μ) := SlimSupport.test
  obtain ⟨g,h⟩ := Legal.approxRes (f := fun x : SupportObj μ => f (ival x)) (by legal)
  refine ⟨pad μ g, fun x hx => ?_⟩
  have e := HFinset.mem_pred.mpr hx
  rw [pad_apply _ _ _ e]
  simpa only [ival_isub] using h (isub x e)

section

variable (μ : HMeasure I) [SlimSupport μ] [G.ModMass μ] {f g : I → G.R}

theorem reval_mono_on (hf : Legal f) (hg : Legal g) (h : ∀ i ∈ supp μ, f i ≤ g i) :
    reval μ f ≤ reval μ g := by
  obtain ⟨a,ha⟩ := hf.approxRes_on μ
  obtain ⟨b,hb⟩ := hg.approxRes_on μ
  have s := reval_approx_on μ (by legal) ha
  have t := reval_approx_on μ (by legal) hb
  have u := heval_ale μ (f:=a) (g:=b) (G.mod_mass μ) (by legal) (by legal)
    (fun i hi => by rtrop only [h i hi,ha i hi,hb i hi])
  rtrop only [s,t,u]


theorem reval_mono (hf : Legal f) (hg : Legal g) (h : ∀ i, f i ≤ g i) :
    reval μ f ≤ reval μ g := reval_mono_on μ hf hg fun i _ => h i

theorem reval_congr (hf : Legal f) (hg : Legal g) (h : ∀ i ∈ supp μ, f i = g i) :
    reval μ f = reval μ g :=
  (reval_mono_on μ hf hg fun i hi => (h i hi).le).antisymm
    (reval_mono_on μ hg hf fun i hi => (h i hi).ge)

theorem reval_const (c : G.R) : reval μ (fun _ => c) = G.res (mass μ) * c := by
  simpa only [Scale.res_val, heval_const, Scale.res_mul (G.mod_mass μ) c.mod] using
    reval_res μ (g:=fun _ => c.val) (by legal) (fun _ => c.mod)

@[simp] theorem reval_zero : reval μ (fun _ => (0:G.R)) = 0 := by rw [reval_const,mul_zero]

@[simp] theorem reval_one : reval μ (fun _ => (1:G.R)) = G.res (mass μ) := by
  rw [reval_const,mul_one]

@[simp] theorem rexpect_const (P : HDist I) [SlimSupport (HDist.measure P)] (c : G.R) :
    rexpect P (fun _ => c) = c := by
  rw [rexpect, reval_const, HDist.mass_eq, Scale.res_one, one_mul]


theorem reval_add (hf : Legal f) (hg : Legal g) :
    reval μ (fun i => f i + g i) = reval μ f + reval μ g := by
  obtain ⟨a,ha⟩ := hf.approxRes_on μ
  obtain ⟨b,hb⟩ := hg.approxRes_on μ
  have t := reval_approx_on μ (f:=fun i => f i + g i) (g:=fun i => a i + b i)
    (by legal) (fun i hi => by rtrop only [ha i hi,hb i hi])
  rw [heval_add μ (by legal) (by legal)] at t
  rtrop only [t,reval_approx_on μ (by legal) ha,reval_approx_on μ (by legal) hb]

theorem reval_sub (hf : Legal f) (hg : Legal g) :
    reval μ (fun i => f i - g i) = reval μ f - reval μ g := by
  rw [eq_sub_iff_add_eq, ← reval_add μ (by legal) hg]
  simp


private theorem mulval {x y : G.R} {a b : ℝˢ}
    (h : a =ₐ[G.v] x.val) (k : b =ₐ[G.v] y.val) :
    a*b =ₐ[G.v] (x*y).val := by
  rw [Scale.R.val_mul]
  exact (h.symm.mul k.symm x.mod y.mod).symm

private theorem sqval {x : G.R} {a : ℝˢ}
    (h : a =ₐ[G.v] x.val) :
    a^2 =ₐ[G.v] (x^2).val := by
  rw [pow_two,pow_two]
  exact mulval h h

theorem reval_mul (c : G.R) (hf : Legal f) :
    reval μ (fun i => c * f i) = c * reval μ f := by
  obtain ⟨a,ha⟩ := hf.approxRes_on μ
  have t := reval_approx_on μ (f:=fun i => c * f i) (g:=fun i => c.val * a i)
    (by legal) (fun i hi => mulval (.refl _) (ha i hi))
  rw [heval_mul μ _ (by legal)] at t
  have a := mulval (x:=c) (.refl _) (reval_approx_on μ (by legal) ha)
  rtrop only [t,a]


theorem reval_nonneg (hf : Legal f) (h : ∀ i, 0 ≤ f i) : 0 ≤ reval μ f := by
  rw [← reval_zero μ]
  exact reval_mono μ (by legal) hf h

theorem reval_cs (hf : Legal f) (hg : Legal g) :
    reval μ (fun i => f i * g i) ^ 2 ≤
      reval μ (fun i => f i ^ 2) * reval μ (fun i => g i ^ 2) := by
  obtain ⟨a,ha⟩ := hf.approxRes_on μ
  obtain ⟨b,hb⟩ := hg.approxRes_on μ
  have ma := reval_approx_on μ (f:=fun i => f i ^ 2) (g:=fun i => a i ^ 2) (by legal)
    (fun i hi => sqval (ha i hi))
  have mb := reval_approx_on μ (f:=fun i => g i ^ 2) (g:=fun i => b i ^ 2) (by legal)
    (fun i hi => sqval (hb i hi))
  have m := reval_approx_on μ (f:=fun i => f i * g i) (g:=fun i => a i * b i) (by legal)
    (fun i hi => mulval (ha i hi) (hb i hi))
  rtrop only [mulval ma mb, sqval m,heval_cs μ (f:=a) (g:=b) (by legal) (by legal)]

end


section

variable [Testable I] [Testable J] (μ : HMeasure I) [G.ModMass μ]

theorem reval_dirac (i : I) {f : I → G.R} (hf : Legal f) :
    reval (dirac i) f = f i := by
  obtain ⟨a,h,rfl⟩ := hf.liftRes
  rw [reval_res _ (by legal) h, heval_dirac _ (by legal)]

theorem reval_map {g : I → J} {f : J → G.R} (hg : Legal g) (hf : Legal f) :
    reval (HMeasure.map μ g) f = reval μ (fun i => f (g i)) := by
  obtain ⟨a,h,rfl⟩ := hf.liftRes
  rw [reval_res _ (by legal) h, heval_map μ hg (by legal),
    reval_res _ (by legal) (fun i => h (g i))]

omit [Testable J] in
theorem modMass_bind {ν : I → HMeasure J} [∀ i, G.ModMass (ν i)] (hν : Legal ν) :
    G.ModMass (bind μ ν) := by
  obtain ⟨ν,rfl⟩ := hν.internal
  constructor
  have e : mass (bind μ ν) = heval μ (fun i => mass (ν i)) := by standardize; rfl
  rw [e]
  exact heval_mod μ (by legal) (fun i _ => G.mod_mass _)



theorem reval_bind {ν : I → HMeasure J} [∀ i, G.ModMass (ν i)]
    [G.ModMass (bind μ ν)] {f : J → G.R} (hν : Legal ν) (hf : Legal f) :
    reval (bind μ ν) f = reval μ (fun i => reval (ν i) f) := by
  obtain ⟨a,ha⟩ := hf.approxRes
  have h := reval_approx (bind μ ν) (by legal) ha
  rw [heval_bind μ hν (by legal)] at h
  rtrop only [h,reval_approx μ (by legal) (fun i => reval_approx (ν i) (by legal) ha)]

omit [Testable I] [Testable J]
variable [SlimSupport μ]

theorem reval_prod (ν : HMeasure J) [G.ModMass ν] [SlimSupport ν]
    {f : (I ×ᵢ J) → G.R} (hf : Legal f) :
    reval (prod μ ν) f = reval μ (fun i => reval ν (fun j => f (ipair i j))) := by
  obtain ⟨a,ha⟩ := hf.approxRes_on (prod μ ν)
  have h := reval_approx_on (prod μ ν) (by legal) ha
  rw [heval_prod μ ν (by legal)] at h
  rtrop only [h,reval_approx_on μ (by legal)
    (fun i hi => reval_approx_on ν (by legal) (fun j hj => ha _ (prod_mem hi hj)))]


theorem reval_comm
    (ν : HMeasure J) [G.ModMass ν] [SlimSupport ν]
    {f : I → J → G.R} (hf : Legal f) :
    reval μ (fun i => reval ν (f i)) = reval ν (fun j => reval μ (fun i => f i j)) := by
  obtain ⟨a,h⟩ := Legal.approxRes_on (prod μ ν) (f:=fun p => f (ifst p) (isnd p)) (by legal)
  have ha i j (hi : i ∈ supp μ) (hj : j ∈ supp ν) :
      a (ipair i j) =ₐ[G.v] (f i j).val :=
    by simpa using h _ (prod_mem hi hj)
  have t := reval_approx_on μ (by legal)
    (fun i hi => reval_approx_on ν (by legal) (fun j hj => ha i j hi hj))
  rw [heval_comm μ ν (by legal)] at t
  rtrop only [t,reval_approx_on ν (by legal)
    (fun j hj => reval_approx_on μ (by legal) (fun i hi => ha i j hi hj))]

end

section
variable [Testable I] [Testable J] (P : HDist I)

theorem rexpect_dirac (i : I) {f : I → G.R} (hf : Legal f) :
    rexpect (HDist.dirac i) f = f i := by
  have e : HDist.measure (HDist.dirac i) = dirac i := by standardize; rfl
  simp only [rexpect, e]
  exact reval_dirac i hf

theorem rexpect_map {g : I → J} {f : J → G.R} (hg : Legal g) (hf : Legal f) :
    rexpect (HDist.map P g) f = rexpect P (fun i => f (g i)) := by
  have e : HDist.measure (HDist.map P g) = HMeasure.map (HDist.measure P) g := by
    standardize; rfl
  simp only [rexpect, e]
  exact reval_map _ hg hf



theorem rexpect_bind {Q : I → HDist J} {f : J → G.R} (hQ : Legal Q) (hf : Legal f) :
    rexpect (HDist.bind P Q) f = rexpect P (fun i => rexpect (Q i) f) := by
  obtain ⟨Q,rfl⟩ := hQ.internal
  have e : HDist.measure (HDist.bind P Q) =
      bind (HDist.measure P) (fun i => HDist.measure (Q i)) := by
    standardize; rfl
  have := modMass_bind (G:=G) (HDist.measure P) (ν:=fun i => HDist.measure (Q i)) (by legal)
  simp only [rexpect, e]
  exact reval_bind _ (ν:=fun i => HDist.measure (Q i)) (by legal) hf

theorem rexpect_prod (Q : HDist J) [Testable (I ×ᵢ J)]
    {f : (I ×ᵢ J) → G.R} (hf : Legal f) :
    rexpect (HDist.prod P Q) f = rexpect P (fun i => rexpect Q (fun j => f (ipair i j))) := by
  have e : HDist.measure (HDist.prod P Q) = prod (HDist.measure P) (HDist.measure Q) := by
    standardize; rfl
  simp only [rexpect, e]
  exact reval_prod _ _ hf

end
end OAI.NumberTheory.RankCircuits.NSA
