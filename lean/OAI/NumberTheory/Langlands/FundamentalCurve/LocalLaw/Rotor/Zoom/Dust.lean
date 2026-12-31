module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor.Zoom

/-!
# Infinitesimal rotations: moment calculus

A continuous observable is light if of bounded rescaled energy.
It is tiny if light with zero limiting energy, and dust if light
with squared norm tiny (a fourth-moment bound). For a dust
observable, off its zero set contributes nothing to first order
in the following sense: an error bounded locally near every zero
by arbitrarily small multiples of (the norm of) a fixed light
observable is tiny.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor.Zoom

open Set Filter Topology
open scoped RealInnerProductSpace
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

set_option linter.unusedSectionVars false

variable {Z : Zoom Ω} {f g : Ω → E}

lemma Light.norm (h : Z.Light f) : Z.Light (fun x => ‖f x‖) :=
  h.dom h.cont.norm 1 (fun _ _ _ => by simp)

lemma Light.neg (h : Z.Light f) : Z.Light (fun x => -f x) :=
  h.dom h.cont.neg 1 (fun _ _ _ => by simp)

lemma Light.sub (h : Z.Light f) (g' : Z.Light g) : Z.Light (fun x => f x - g x) :=
  by simpa only [sub_eq_add_neg] using h.add g'.neg

variable (Z)

/-- Negligible in Gram space. -/
structure Tiny (f : Ω → E) : Prop where
  light : Z.Light f
  zero : Z.vec f = 0

/-- Negligible fourth moment. -/
structure Dust (f : Ω → E) : Prop where
  light : Z.Light f
  tiny : Z.Tiny (fun x => ‖f x‖^2)

lemma vec_add (f g : Ω → E) : Z.vec (fun x => f x + g x) = Z.vec f + Z.vec g := map_add ..

lemma vec_sub (f g : Ω → E) : Z.vec (fun x => f x - g x) = Z.vec f - Z.vec g :=
  map_sub Z.vec f g

lemma vec_smul (c : ℝ) (f : Ω → E) : Z.vec (fun x => c • f x) = c • Z.vec f :=
  map_smul Z.vec c f

lemma vec_mul (c : ℝ) (f : Ω → ℝ) : Z.vec (fun x => c * f x) = c • Z.vec f :=
  Z.vec_smul c f

lemma tiny_zero : Z.Tiny (0 : Ω → E) := ⟨Z.light_zero,map_zero _⟩

variable {Z}

lemma Tiny.add (h : Z.Tiny f) (k : Z.Tiny g) : Z.Tiny (fun x => f x + g x) :=
  ⟨h.light.add k.light, by rw [vec_add,h.zero,k.zero,zero_add]⟩

lemma Tiny.eq (h : Z.Tiny (fun x => f x - g x)) : Z.vec f = Z.vec g := by
  rw [← sub_eq_zero,← vec_sub]; exact h.zero

lemma Tiny.dom (h : Z.Tiny f) {g : Ω → F} (cg : Continuous g) (c : ℝ)
    (le : ∀ n, ∀ x ∈ (Z.m n).support, ‖g x‖ ≤ c * ‖f x‖) : Z.Tiny g := by
  have l := h.light.dom cg c le
  have a := norm_vec_le l h.light (abs_nonneg c) (fun n x hx =>
    (le n x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)))
  rw [h.zero,norm_zero,mul_zero,norm_le_zero_iff] at a
  exact ⟨l,a⟩

lemma vec_eq (cf : Continuous f) (cg : Continuous g)
    (e : ∀ n, ∀ x ∈ (Z.m n).support, f x = g x) : Z.vec f = Z.vec g :=
  Tiny.eq ((Z.tiny_zero (E := ℝ)).dom (cf.sub cg) 0 (fun n x hx => by simp [e n x hx]))

lemma Dust.dom (h : Z.Dust f) {g : Ω → F} (cg : Continuous g) (c : ℝ)
    (le : ∀ n, ∀ x ∈ (Z.m n).support, ‖g x‖ ≤ c * ‖f x‖) : Z.Dust g := by
  refine ⟨h.light.dom cg c le, h.tiny.dom (cg.norm.pow 2) (c^2) ?_⟩
  intro n x hx
  change |‖g x‖^2| ≤ c^2 * |‖f x‖^2|
  rw [abs_of_nonneg (sq_nonneg ‖g x‖),abs_of_nonneg (sq_nonneg ‖f x‖),← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (le n x hx) _

lemma Dust.map (h : Z.Dust f) (T : E →L[ℝ] F) : Z.Dust (fun x => T (f x)) :=
  h.dom (T.continuous.comp h.light.cont) ‖T‖ (fun _ _ _ => T.le_opNorm _)

lemma Dust.norm (h : Z.Dust f) : Z.Dust (fun x => ‖f x‖) :=
  h.dom h.light.cont.norm 1 (fun _ _ _ => by simp)

lemma Dust.add (h : Z.Dust f) (k : Z.Dust g) : Z.Dust (fun x => f x + g x) := by
  have l := h.light.add k.light
  refine ⟨l, (h.tiny.add k.tiny).dom (l.cont.norm.pow 2) 2 ?_⟩
  intro _ x _
  change ‖‖f x + g x‖^2‖ ≤ 2 * |‖f x‖^2+‖g x‖^2|
  rw [Real.norm_of_nonneg (sq_nonneg _),abs_of_nonneg (by positivity)]
  linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f x) (g x)) 2,
    sq_nonneg (‖f x‖-‖g x‖)]

lemma dust_zero : Z.Dust (fun _ => (0 : E)) := by
  refine ⟨Z.light_zero,?_⟩
  simpa using! (Z.tiny_zero (E := ℝ))

lemma dust_sum {ι : Type} (t : Finset ι) {f : ι → Ω → E} (h : ∀ i ∈ t, Z.Dust (f i)) :
    Z.Dust (fun x => ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact dust_zero
  | insert i _ ne ih =>
    simp only [Finset.sum_insert ne]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Local comparison to zero near zeros of `r` leads to a global
bound by a multiple of `r`. -/
lemma patch {r q : Ω → ℝ} (cr : Continuous r) (cq : Continuous q)
    (hr : ∀ x, 0 ≤ r x) (loc : ∀ x, r x = 0 → ∀ᶠ y in 𝓝 x, q y ≤ 0) :
    ∃ c, ∀ x, q x ≤ c * r x := by
  let A := interior {x | q x ≤ 0}
  have ne x (hx : x ∈ Aᶜ) : r x ≠ 0 :=
    fun e => hx (mem_interior_iff_mem_nhds.mpr (loc x e))
  obtain ⟨b,h⟩ := isOpen_interior.isClosed_compl.isCompact.bddAbove_image
    (cq.continuousOn.div cr.continuousOn ne)
  refine ⟨|b|, fun x => ?_⟩
  by_cases e : x ∈ A
  · exact (show q x ≤ 0 from (interior_subset (s := {x | q x ≤ 0})) e).trans (mul_nonneg (abs_nonneg _) (hr x))
  · exact (div_le_iff₀ ((hr x).lt_of_ne' (ne x e))).mp
      ((show q x / r x ≤ b from h ⟨x,e,rfl⟩).trans (le_abs_self _))

lemma patch_norm {g : Ω → F} (cf : Continuous f) (cg : Continuous g) (a : ℝ)
    (loc : ∀ x, f x = 0 → ∀ᶠ y in 𝓝 x, ‖g y‖ ≤ a * ‖f y‖) :
    ∃ c, ∀ x, ‖g x‖ ≤ c * ‖f x‖ := by
  obtain ⟨b,h⟩ := patch cf.norm (cg.norm.sub (continuous_const.mul cf.norm)) (fun _ => norm_nonneg _)
    (fun x hx => (loc x (norm_eq_zero.mp hx)).mono (fun _ e => sub_nonpos.mpr e))
  exact ⟨b+a,fun x => by rw [add_mul]; exact sub_le_iff_le_add.mp (h x)⟩

lemma Light.loc (hf : Z.Light f) {g : Ω → F} (cg : Continuous g) (a : ℝ)
    (loc : ∀ x, f x = 0 → ∀ᶠ y in 𝓝 x, ‖g y‖ ≤ a * ‖f y‖) : Z.Light g :=
  let ⟨_,h⟩ := patch_norm hf.cont cg a loc
  hf.dom cg _ (fun _ x _ => h x)

lemma Dust.loc (hf : Z.Dust f) {g : Ω → F} (cg : Continuous g) (a : ℝ)
    (loc : ∀ x, f x = 0 → ∀ᶠ y in 𝓝 x, ‖g y‖ ≤ a * ‖f y‖) : Z.Dust g :=
  let ⟨_,h⟩ := patch_norm hf.light.cont cg a loc
  hf.dom cg _ (fun _ x _ => h x)

lemma Dust.drop (hf : Z.Dust f) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p : Ω → V} (lp : Z.Light p) {g : Ω → F} (cg : Continuous g)
    (loc : ∀ ε : ℝ, 0 < ε → ∀ x, f x = 0 → ∀ᶠ y in 𝓝 x, ‖g y‖ ≤ ε * ‖p y‖) :
    Z.Tiny g := by
  let b := ‖Z.vec (fun y => ‖p y‖)‖
  have h ε (he : 0 < ε) : Z.Light g ∧ ‖Z.vec g‖ ≤ ε * b := by
    obtain ⟨c,e⟩ := patch (hf.light.cont.norm.pow 2)
      (cg.norm.sub (continuous_const.mul lp.cont.norm)) (fun _ => sq_nonneg _)
      (fun x hx => (loc ε he x (by simpa using hx)).mono (fun _ h => sub_nonpos.mpr h))
    let q x := c * ‖f x‖^2 + ε * ‖p x‖
    have l : Z.Light q := (hf.tiny.light.smul c).add (lp.norm.smul ε)
    have le x : ‖g x‖ ≤ 1 * ‖q x‖ := by
      rw [one_mul]
      exact (sub_le_iff_le_add.mp (e x)).trans (le_abs_self _)
    have k := l.dom cg 1 (fun _ x _ => le x)
    refine ⟨k,(norm_vec_le k l zero_le_one (fun _ x _ => le x)).trans ?_⟩
    unfold q b
    rw [vec_add,vec_mul,vec_mul,hf.tiny.zero,smul_zero,zero_add,norm_smul,Real.norm_of_nonneg he.le,
      one_mul]
  have le : ‖Z.vec g‖ ≤ 0 * b :=
    ge_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
        (by exact tendsto_id)).mul_const b)
      (eventually_mem_nhdsWithin.mono (fun ε he => (h ε he).2))
  exact ⟨(h 1 zero_lt_one).1,norm_le_zero_iff.mp (by simpa using le)⟩

lemma vec_sum {ι : Type} (t : Finset ι) (f : ι → Ω → E) :
    Z.vec (fun x => ∑ i ∈ t, f i x) = ∑ i ∈ t, Z.vec (f i) := by
  rw [← map_sum]
  exact congrArg Z.vec (funext (fun x => (Finset.sum_apply ..).symm))

variable (Z) in
/-- Tensoring Gram scalars with fixed vectors. -/
def tens (u : E) : Z.Gram ℝ →L[ℝ] Z.Gram E :=
  Z.map (ContinuousLinearMap.toSpanSingleton ℝ u)

lemma Light.mulVec {f : Ω → ℝ} (hf : Z.Light f) (u : E) : Z.Light (fun x => f x • u) :=
  hf.map (ContinuousLinearMap.toSpanSingleton ℝ u)

lemma tens_vec (u : E) {f : Ω → ℝ} (hf : Z.Light f) :
    Z.tens u (Z.vec f) = Z.vec (fun x => f x • u) := map_vec _ hf

lemma inner_tens (u v : E) (x y : Z.Gram ℝ) :
    ⟪Z.tens u x,Z.tens v y⟫ = ⟪x,y⟫ * ⟪u,v⟫ := by
  refine induction_gram (p := fun x => ⟪Z.tens u x,Z.tens v y⟫ = ⟪x,y⟫ * ⟪u,v⟫)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun f hf => ?_) x
  refine induction_gram (p := fun y =>
    ⟪Z.tens u (Z.vec f),Z.tens v y⟫ = ⟪Z.vec f,y⟫ * ⟪u,v⟫)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun g hg => ?_) y
  rw [tens_vec _ hf,tens_vec _ hg]
  refine tendsto_nhds_unique (tendsto_inner (hf.mulVec u) (hg.mulVec v))
    (((tendsto_inner hf hg).mul_const _).congr (fun n => ?_))
  rw [mul_comm,← smul_eq_mul,← map_smul]
  refine congrArg (Z.mass n) (funext fun x => ?_)
  rw [Pi.smul_apply, smul_eq_mul,real_inner_smul_left,real_inner_smul_right]
  rw [Real.inner_apply]; ring

lemma map_tens (T : E →L[ℝ] F) (u : E) (x : Z.Gram ℝ) :
    Z.map T (Z.tens u x) = Z.tens (T u) x := by
  refine induction_gram (p := fun x => Z.map T (Z.tens u x) = Z.tens (T u) x)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun f h => ?_) x
  rw [tens_vec _ h, map_vec _ (h.mulVec _), tens_vec _ h]
  simp only [map_smul]

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor.Zoom
