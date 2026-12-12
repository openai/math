module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.Evaluation
public import OAI.NumberTheory.Transcendence.Schanuel.Places.HeightBound
import OAI.NumberTheory.Transcendence.Schanuel.Places.Valuations
import OAI.NumberTheory.Transcendence.Schanuel.Places.Extension
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Means with prescribed mass

Average over a finite family of automorphisms fixing the base. Field norms and the
nonarchimedean integrality test reduce feasibility to integer polynomial tests.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places

def archLift : (Arch → ℝ) →ₗ[ℝ] Place → ℝ where
  toFun f
    | .arch σ => f σ
    | .fin _ => 0
  map_add' f g := by funext v; cases v <;> simp
  map_smul' r f := by funext v; cases v <;> simp

def finLift : (FinitePlace → ℝ) →ₗ[ℝ] Place → ℝ where
  toFun f
    | .arch _ => 0
    | .fin v => f v
  map_add' f g := by funext v; cases v <;> simp
  map_smul' r f := by funext v; cases v <;> simp

lemma lightLift {f} (h : ArchLogBounded f) : Light (archLift f) :=
  (light_iff _).mpr ⟨h,LogBoundedOn.zero⟩

lemma meanLift (μ : Law) (f) : μ.mean (archLift f) = μ.arch f := by
  change μ.arch f + μ.fin (fun _ => 0) = _
  rw [mean_zero, add_zero]

lemma requestLaw (ok : (Place → ℝ) → Prop)
    (positive : ∀ {f}, (∀ i, 0 ≤ f i) → ok f)
    (add : ∀ {f g}, ok f → ok g → ok (fun i => f i + g i))
    (log : ∀ x : ℂ, ok (fun i => i.log x))
    (bound : ∀ x : ℂ, ∃ c, ok (fun i => c * i.a - |i.log x|))
    (consistent : ¬ ok (fun i => -i.a)) :
    ∃ μ : Law, ∀ {f}, Light f → ok f → 0 ≤ μ.mean f := by
  obtain ⟨M,hM,hp⟩ := extension id ok positive add bound consistent
  let A := M.comp archLift
  let F := M.comp finLift
  have e (f : Place → ℝ) :
      A (fun σ => f (.arch σ)) + F (fun v => f (.fin v)) = M f := by
    rw [show A _ + F _ = _ from (map_add M _ _).symm]
    congr 1
    funext v
    cases v with
    | arch σ => exact add_zero _
    | fin v => exact zero_add _
  refine ⟨⟨A,F, ?_, ?_, ?_, ?_⟩, fun {_} hf h => (hp hf h).trans_eq (e _).symm⟩
  · exact fun {_} hf h => hp (lightLift hf) (positive (fun
      | .arch σ => h σ
      | .fin _ => le_rfl))
  · exact fun {f} hf h => hp ((light_iff (finLift f)).mpr ⟨.zero,hf⟩) (positive (fun
      | .arch _ => le_rfl
      | .fin v => h v))
  · simpa [mean_zero] using (e Place.a).trans hM
  · intro x
    refine (e (fun i => i.log x)).trans (le_antisymm ?_ (hp (.log x) (log x)))
    simpa [mean_neg] using hp (.log x⁻¹) (log x⁻¹)

namespace Place

def twist (g : Arch) : Place → Place
  | .arch σ => .arch (σ * g)
  | .fin v => .fin {
    abv := v.abv.comp (f := g.toAlgHom.toRingHom) g.injective
    nonarch := fun x y => by
      change v.abv (g (x+y)) ≤ _
      rw [map_add]
      exact v.nonarch ..
    nontriv := by
      obtain ⟨z,hz⟩ := v.nontriv
      obtain ⟨x,rfl⟩ := g.surjective z
      exact ⟨x,hz⟩ }

@[simp] lemma twist_abv (v : Place) (g : Arch) (x : ℂ) :
    (v.twist g).abv x = v.abv (g x) := by cases v <;> rfl

@[simp] lemma twist_log (v : Place) (g : Arch) (x : ℂ) :
    (v.twist g).log x = v.log (g x) := by simp [log]

@[simp] lemma twist_a (v : Place) (g : Arch) :
    (v.twist g).a = v.a := by cases v <;> rfl

lemma log_prod (v : Place) {D : Type} [Fintype D] {f : D → ℂ} (hf : ∀ i, f i ≠ 0) :
    v.log (∏ i, f i) = ∑ i, v.log (f i) := by
  simp only [log, map_prod]
  exact Real.log_prod (fun i _ => (v.abv.pos (hf i)).ne')

end Place

namespace Window

open IntermediateField

variable {ι : Type} {a : ι → ℂ} {B : Set (ι → ℂ)} {C p : ℝ}
  (W : Window a B C p)

def Allows (v : Place) (r : ℝ) : Prop :=
  Box W.b C v ∧ (r = 0 ∨ ∃ σ, r = 1 ∧ v = .arch σ ∧ (σ ∘ a) ∈ B)

lemma twist {v r} (h : W.Allows v r) (g : Arch) (hg : ∀ i, g (W.b i) = W.b i) :
    W.Allows (v.twist g) r := by
  refine ⟨fun i => by simpa [hg] using h.1 i, ?_⟩
  rcases h.2 with h|⟨σ,rfl,rfl,hσ⟩
  · exact Or.inl h
  refine Or.inr ⟨σ * g,rfl,rfl, ?_⟩
  have e : (σ * g) ∘ a = σ ∘ a := by
    funext i
    obtain ⟨j,hj⟩ := W.sub (Set.mem_range_self i)
    simp only [Function.comp_apply, AlgEquiv.mul_apply, ← hj, hg]
  rwa [e]

-- Taking a norm to descend an obstruction
lemma conjugates (x : ℂ) :
    ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (g : D → Arch),
      (∀ d i, g d (W.b i) = W.b i) ∧
      (∏ d, g d x) ∈ adjoin ℚ (Set.range W.b) := by
  let K := adjoin ℚ (Set.range W.b)
  have : Algebra.IsAlgebraic K ℂ := W.tb.isAlgebraic_field
  let L := K⟮x⟯
  have : FiniteDimensional K L := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  let D := L →ₐ[K] ℂ
  choose g hg using fun d : D => Fields.exists_extend_adjoin (Set.finite_singleton x) d
  refine ⟨D, inferInstance, ⟨L.val⟩, fun d => (g d).restrictScalars ℚ, fun d i => ?_, ?_⟩
  · exact (g d).commutes ⟨_, subset_adjoin ℚ _ (Set.mem_range_self i)⟩
  · let y : L := ⟨x, mem_adjoin_simple_self K x⟩
    have en : (Algebra.norm K y : ℂ) = ∏ d, g d x :=
      (Algebra.norm_eq_prod_embeddings K ℂ y).trans
        (Finset.prod_congr rfl (fun d _ => (hg d y).symm))
    exact en ▸ (Algebra.norm K y).property

lemma consistent {x : ℂ} (hx : x ≠ 0) {t c : ℝ}
    (h : ∀ v r, W.Allows v r → v.log x + t * (r - p * v.a) ≤ c * v.a) :
    0 ≤ c := by
  obtain ⟨D,_,_,g,hg,mem⟩ := W.conjugates x
  let z := ∏ d, g d x
  have gn (d) : g d x ≠ 0 := (map_ne_zero _).mpr hx
  have nz : z ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun d _ => gn d)
  let N : ℝ := Fintype.card D
  have pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have bound v r (hw : W.Allows v r) :
      v.log z ≤ N * (c * v.a - t * (r - p * v.a)) := by
    rw [v.log_prod gn]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun d _ => ?_)).trans_eq
      (by rw [nsmul_eq_mul, Finset.card_univ])
    exact le_sub_iff_add_le.mpr (by simpa using h _ _ (W.twist hw _ (hg d)))
  have test (v : FinitePlace) (hv : ∀ i, v.abv (W.b i) ≤ 1) : v.abv z ≤ 1 := by
    have hw : W.Allows (.fin v) 0 := ⟨fun i => by simpa using hv i, Or.inl rfl⟩
    simpa using ((Place.fin v).abv_le_exp_iff nz _).mpr (bound _ _ hw)
  obtain ⟨P,hP⟩ := is_poly W.tb.1 mem test
  have pne : P ≠ 0 := by rintro rfl; exact nz (hP.symm.trans (map_zero _))
  obtain ⟨σ,τ,hσ,hτ,near,high⟩ := W.test P pne
  rw [hP] at high
  have hs : W.Allows (.arch σ) 1 :=
    ⟨fun i => by simpa using hσ i, Or.inr ⟨σ,rfl,rfl,near⟩⟩
  have ht : W.Allows (.arch τ) 0 :=
    ⟨fun i => by simpa using hτ i, Or.inl rfl⟩
  refine nonneg_of_mul_nonneg_right ?_ pos
  refine (high.trans (add_le_add
    (mul_le_mul_of_nonneg_left (bound _ _ hs) W.frac.1)
    (mul_le_mul_of_nonneg_left (bound _ _ ht) (sub_nonneg.mpr W.frac.2)))).trans_eq ?_
  simp only [Place.a_arch]
  ring

include W in
public theorem spread {J : Type} [Fintype J] [Nonempty J] (g : J → Arch)
    (hg : ∀ j i, g j (a i) = a i) :
    ∃ μ : Law, Supports μ a C ∧
      ∀ T : Set Arch, (∀ σ : Arch, (σ ∘ a) ∈ B → ∃ j, σ * g j ∈ T) →
        p / Fintype.card J ≤ μ.mass T := by
  let N : ℝ := Fintype.card J
  have pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos

  let ok (f : Place → ℝ) :=
    ∃ x : ℂ, x ≠ 0 ∧ ∃ t, ∀ v r, W.Allows v r →
      v.log x + t * (r - p * v.a) ≤ ∑ j, f (v.twist (g j))
  have nonneg {f} (h : ∀ v, Box a C v → 0 ≤ f v) : ok f := by
    refine ⟨1,one_ne_zero,0, fun v r hw => ?_⟩
    rw [Place.log_one, zero_mul, zero_add]
    refine Finset.sum_nonneg fun j _ => h _ (fun i => ?_)
    rw [Place.twist_a, Place.twist_abv, hg]
    obtain ⟨k,hk⟩ := W.sub (Set.mem_range_self i)
    rw [← hk]
    exact hw.1 k
  have add {f f'} : ok f → ok f' → ok (fun v => f v + f' v) := by
    rintro ⟨x,hx,t,h⟩ ⟨y,hy,u,h'⟩
    refine ⟨x*y,mul_ne_zero hx hy,t+u,fun v r hw => ?_⟩
    rw [Place.log_mul _ hx hy, add_mul, add_add_add_comm, Finset.sum_add_distrib]
    exact add_le_add (h _ _ hw) (h' _ _ hw)
  have log (x : ℂ) : ok (fun v => v.log x) := by
    by_cases hx : x = 0
    · exact nonneg (f := fun v => v.log x) (fun _ _ => by simp [hx])
    have n (j) : g j x ≠ 0 := (map_ne_zero _).mpr hx
    refine ⟨∏ j, g j x, Finset.prod_ne_zero_iff.mpr (fun j _ => n j), 0, fun v _ _ => ?_⟩
    simp [v.log_prod n]
  have bound (x : ℂ) : ∃ c, ok (fun v => c * v.a - |v.log x|) := by
    choose c y n h using fun j => Box.order_unit W.tb W.cost (g j x)
    obtain ⟨d,hd⟩ := (Set.finite_range c).bddAbove
    refine ⟨d,∏ j, y j, Finset.prod_ne_zero_iff.mpr (fun j _ => n j), 0, fun v r hw => ?_⟩
    rw [zero_mul,add_zero,v.log_prod n]
    refine Finset.sum_le_sum fun j _ => (h j v hw.1).trans ?_
    simp only [Place.twist_a, Place.twist_log]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right
      (hd (Set.mem_range_self j)) v.a_nonneg) _
  have con : ¬ ok (fun v => -v.a) := by
    rintro ⟨x,hx,t,h⟩
    refine (neg_neg_of_pos pos).not_ge (W.consistent hx (t := t) ?_)
    intro v r hw
    simpa [N] using h v r hw
  obtain ⟨μ,hμ⟩ := requestLaw ok (fun h => nonneg (fun v _ => h v)) add log bound con
  refine ⟨μ, fun hf h => hμ hf (nonneg h), fun T hT => ?_⟩

  let f := archLift (T.indicator (fun _ => 1))
  have hf : Light f := lightLift ((ArchLogBounded.const _).indicator T)
  have fn (v) : 0 ≤ f v := by
    cases v with
    | arch σ =>
      change 0 ≤ T.indicator (fun _ => 1) σ
      by_cases e : σ ∈ T <;> simp [e]
    | fin => exact le_rfl
  suffices ok (fun v => f v - p/N * v.a) by
    simpa [mean_sub, mean_const_mul, f, meanLift, Law.mass, N] using
      hμ (hf.sub (.const_mul _ .a)) this
  refine ⟨1,one_ne_zero,1,fun v r hw => ?_⟩
  rw [Place.log_one, zero_add, one_mul, Finset.sum_sub_distrib]
  simp only [Place.twist_a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_div_cancel₀ _ pos.ne', sub_le_sub_iff_right]
  rcases hw.2 with rfl|⟨σ,rfl,rfl,h⟩
  · exact Finset.sum_nonneg (fun _ _ => fn _)
  obtain ⟨j,hj⟩ := hT σ h
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => fn _) (Finset.mem_univ j))
  exact (T.indicator_of_mem hj (fun _ => (1:ℝ))).ge

end Window
end OAI.NumberTheory.Transcendence.Schanuel.Places
