module

public import OAI.NumberTheory.Transcendence.Groups.Root.Weight
import OAI.NumberTheory.Transcendence.Groups.Root.Descent

/-!
# Reflection characterization of coroots

Conjugation by the standard word in the root exponentials induces
the reflection on toral Lie algebra. This characterization determines
the coroot uniquely by orthogonality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.Root

attribute [local instance 100] LieRing.ofAssociativeRing

open Matrix Function

variable {n : Type} [Fintype n] [DecidableEq n]
variable {G L T : Subgroup (GL n ℂ)}

open IsNilpotent

private lemma exp_conj_three {A : Type} [Ring A] [Algebra ℚ A]
    {e x : A} (he : IsNilpotent e) (h : ⁅e, ⁅e, ⁅e,x⁆⁆⁆ = 0) :
    exp e * x * exp (-e) =
      x + ⁅e,x⁆ + (2 : ℚ)⁻¹ • ⁅e, ⁅e,x⁆⁆ := by
  let l := Algebra.lmul ℚ A e
  let r := LinearMap.mulRight ℚ (-e)
  have hl : IsNilpotent l := he.map (Algebra.lmul ℚ A)
  have el (y : A) : exp l y = exp e * y := by
    rw [← he.map_exp (Algebra.lmul ℚ A)]; rfl
  have pr (i : ℕ) (y : A) : (r ^ i) y = y * (-e)^i := by
    induction i with
    | zero => simp
    | succ i hi =>
      rw [pow_succ', Module.End.mul_apply, hi, _root_.pow_succ, ← mul_assoc]
      rfl
  obtain ⟨k,hk⟩ := he.neg
  have kr : r^k = 0 := LinearMap.ext fun y => by simp [pr,hk]
  have er (y : A) : exp r y = y * exp (-e) := by
    rw [exp_eq_sum kr, exp_eq_sum hk, Finset.mul_sum]
    simp [LinearMap.sum_apply, pr]
  have hr : IsNilpotent r := ⟨_,kr⟩
  have hc : Commute l r := LinearMap.ext fun _ => (mul_assoc ..).symm
  let d := l + r
  have hd : IsNilpotent d := hc.isNilpotent_add hl hr
  have dx (y : A) : d • y = ⁅e,y⁆ := by
    change e*y + y*(-e) = e*y - y*e
    rw [mul_neg, sub_eq_add_neg]
  have hy : d ^ 3 • x = 0 := by
    rw [pow_succ', sq, mul_smul, mul_smul, dx x, dx, dx, h]
  calc
    _ = exp d • x := by
      change _ = exp (l + r) x
      rw [exp_add_of_commute hc hl hr, Module.End.mul_apply, el, er, mul_assoc]
    _ = _ := by
      rw [exp_smul_eq_sum hy hd]
      change ∀ y, d y = ⁅e,y⁆ at dx
      norm_num [Finset.sum_range_succ, Nat.factorial, sq, mul_smul, dx]

def action (g : GL n ℂ) (x : Matrix n n ℂ) : Matrix n n ℂ :=
  g.val * x * (g⁻¹).val

lemma action_mul (g h : GL n ℂ) (x : Matrix n n ℂ) :
    action (g*h) x = action g (action h x) := by simp [action,mul_assoc]

lemma action_exp {e x : Matrix n n ℂ} (he : IsNilpotent e) (h : ⁅e, ⁅e, ⁅e,x⁆⁆⁆ = 0) :
    action (nilExp e) x = x + ⁅e,x⁆ + (2 : ℂ)⁻¹ • ⁅e, ⁅e,x⁆⁆ := by
  rw [action, ← nilExp_neg, nilExp_val he, nilExp_val he.neg, exp_conj_three he h]
  rw [← IsScalarTower.algebraMap_smul (R := ℚ) (A := ℂ)]
  simp

private lemma action_exp_eigen {e x : Matrix n n ℂ} (he : IsNilpotent e) {a : ℂ}
    (h : ⁅e,x⁆ = a • e) :
    action (nilExp e) x = x + a • e := by
  rw [action_exp he (by rw [h, lie_smul, lie_self, smul_zero, lie_zero]), h,
    lie_smul, lie_self, smul_zero, smul_zero, add_zero]

lemma action_reflect {e f x h : Matrix n n ℂ} (ht : IsSl2Triple h e f)
    (he : IsNilpotent e) (hf : IsNilpotent f) {a : ℂ}
    (hex : ⁅x,e⁆ = a • e) (hfx : ⁅x,f⁆ = (-a) • f) :
    action (nilExp e * (nilExp (-f) * nilExp e)) x = x - a • h := by
  have de : ⁅e,x⁆ = (-a) • e := by rw [← lie_skew,hex,neg_smul]
  have df : ⁅-f,x⁆ = (-a) • f := by rw [neg_lie,lie_skew,hfx]
  let y := x + (-a) • e
  have d : ⁅-f,y⁆ = (-a) • f + (-a) • h := by
    rw [lie_add, df, lie_smul, neg_lie, lie_skew, ht.2]
  have d2 : ⁅-f,⁅-f,y⁆⁆ = (2 : ℂ) • a • f := by
    rw [d,lie_add,lie_smul,lie_smul,neg_lie,lie_self,neg_zero,smul_zero,zero_add,
      neg_lie,lie_skew,ht.4]
    simp [two_smul,smul_add]
  have ef : action (nilExp (-f)) y = y + (-a) • h := by
    rw [action_exp hf.neg (by rw [d2,lie_smul,lie_smul,neg_lie,lie_self]; simp), d2, d,
      inv_smul_smul₀ two_ne_zero, neg_smul]; abel
  have de' : ⁅e,y + (-a) • h⁆ = a • e := by
    rw [lie_add, lie_add, de, lie_smul, lie_self, smul_zero, add_zero, lie_smul,
      ← lie_skew,ht.3]
    simp [two_smul,smul_add]
  rw [action_mul,action_mul,action_exp_eigen he de,ef,action_exp_eigen he de']
  simp only [y,neg_smul]; abel

lemma trace_action (g : GL n ℂ) (x y : Matrix n n ℂ) :
    (action g x * action g y).trace = (x * y).trace := by
  simp only [action,mul_assoc, Units.inv_mul_cancel_left]
  rw [trace_mul_comm, mul_assoc, mul_assoc, Units.inv_mul, mul_one]

variable {χ : T →* ℂˣ} {h : cocharacters T}

def Acts (g : GL n ℂ) (χ : T →* ℂˣ) (h : cocharacters T) : Prop :=
  ∀ x : lieOf T, action g x.val = x.val - diff χ x • h.val

lemma acts_of_incl [LieTheory] (ht : IsTorus T) (g : GL n ℂ)
    (hg : ∀ x : cocharacters T, action g x.val = x.val - diff χ (incl x) • h.val) :
    Acts g χ h := by
  intro x
  induction (show x ∈ _ from (incl_span ht).symm.le Submodule.mem_top) using Submodule.span_induction with
  | mem x hx => obtain ⟨x,rfl⟩ := hx; exact hg x
  | zero => simp [action]
  | add x y _ _ hx hy =>
    simp only [show (x+y).val = x.val+y.val from rfl,map_add,add_smul]
    rw [add_sub_add_comm, ← hx, ← hy]; simp [action, mul_add, add_mul]
  | smul c x _ hx =>
    simp only [show (c • x).val = c • x.val from rfl,map_smul,smul_assoc]
    rw [← smul_sub, ← hx]
    rw [action,action,mul_smul_comm,smul_mul_assoc]

lemma Acts.trace {g : GL n ℂ} (hg : Acts g χ h) (hh : diff χ (incl h) = 2) (x : lieOf T) :
    2 * (h.val*x.val).trace = diff χ x * (h.val*h.val).trace := by
  have hh' : action g h.val = -h.val := by
    have he := hg (incl h)
    rw [hh,two_smul,show (incl h).val = h.val from rfl] at he
    rw [he, sub_add_eq_sub_sub, sub_self, zero_sub]
  have he := trace_action g h.val x.val
  rw [hh', hg x, neg_mul, mul_sub, mul_smul_comm, trace_neg, trace_sub, trace_smul,
    smul_eq_mul, neg_sub] at he
  rw [two_mul]
  exact (sub_eq_iff_eq_add.mp he).symm

namespace Base

variable [TorusTheory] (b : Base L T)
include b

lemma normalizer (g : GL n ℂ) (hg : Acts g χ h) :
    g ∈ Subgroup.normalizer (T : Set _) := by
  have hle : T ≤ T.comap (MulAut.conj g).toMonoidHom := by
    refine torus_le_of_cochars (b.torus.closed.preimage (regular_mulAut_conj g)) b.torus.toIsTorus ?_
    intro ν hν hn
    refine b.torus.closed.lieAPI.cochar_mem ((MulAut.conj g).toMonoidHom.comp ν)
      ((regular_mulAut_conj g).comp hν) ?_
    let x : lieOf T := ⟨_,cocharDeriv_mem ν hν hn⟩
    change cocharDeriv (fun t => g * ν t * g⁻¹) ∈ _
    rw [show cocharDeriv _ = action g x.val from cocharDeriv_conj hν g, hg]
    exact sub_mem x.prop ((lieOf T).smul_mem _ (incl h).prop)
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  have ht := isMaxTorus_conj b.closed b.torus g (fun _ h => b.torus.le (hle h))
  exact (ht.maximal T b.torus.toIsTorus (Subgroup.map_le_iff_le_comap.mpr hle) b.torus.le).symm

lemma reflects (hh : IsCoroot L χ h) : ∃ g ∈ L, Acts g χ h := by
  obtain ⟨e,f,he,hf,ht⟩ := hh.triple
  have hn := b.nilpotent hh.root he
  have hn' := b.nilpotent (b.root_inv hh.root) hf
  have hmem := b.closed.lieAPI.nilExp_mem hn he.mem
  have hmem' := b.closed.lieAPI.nilExp_mem hn'.neg (neg_mem hf.mem)
  refine ⟨_, mul_mem hmem (mul_mem hmem' hmem), fun x =>
    action_reflect ht hn hn' (he.act b.torus.le x) ?_⟩
  rw [hf.act b.torus.le, diff_inv hh.root.regular, LinearMap.neg_apply]

lemma recognition : RootRecognition L T where
  exists_unique := b.exists_unique_coroot
  pairing := diff_pairing
  reflection {χ} hr h := by
    constructor
    · intro hh
      obtain ⟨g,hm,hg⟩ := b.reflects hh
      exact ⟨b.diff_coroot hh, g, hm, b.normalizer g hg, fun x => hg (incl x)⟩
    · rintro ⟨hh,g,-,-,hg⟩
      obtain ⟨k,hk⟩ := b.exists_coroot hr
      have e := b.eq_coroot hk hh ((acts_of_incl b.torus.toIsTorus g hg).trace hh)
      exact e ▸ hk

end Base

end OAI.NumberTheory.Transcendence.Groups.Root
