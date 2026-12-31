module

public import OAI.NumberTheory.Langlands.Tensor.Mask

/-!
# Copy construction: weights

Work with rows
- z (tag on old sites), pre-existing spectator
- g (fresh letter at new site)
- u i (fresh letter at each old site).

Enforce g=z and additionally that post-copy we have an independent
diagonal remaining on the old sites (all the u's equal).
Writing m for the number of old sites, u₀ for the letter at the
base site:

1. Impose g-z + sum u - m u₀ = 0 (linear-scale mask).
2. Then g²-z² + 2z(sum u - m u₀) = (g-z)²; zero forces g=z.
3. Then sum u² - m u₀² = sum (u-u₀)²; zero finishes.

These weights are integers, sums of site-local terms.

Argument as in SP proof of lemma “An additive functional with two
permutation marks”; no restriction on field since we have the
integral mask bound.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Copy

variable {X α β : Type} {s : Finset X}

/-- Row set in copy construction. -/
abbrev Row (s : Finset X) (α β : Type) := (β × α) × β × (s → β)

def fmt (β : Type) (A : Format X α) (hs : s.Nonempty) (y : X) :
    Format X (Row s α β) :=
  ((Format.diag s hs).prod A).prod
    ((Format.single y).prod (Format.legs Subtype.val))

variable (base : s)

def Good (r : Row s α β) : Prop :=
  r.2.1 = r.1.1 ∧ ∀ i, r.2.2 i = r.2.2 base

abbrev Idx (s : Finset X) := Option (Option (↥s))

variable (e : β → ℤ)

def terms (g : ℤ → ℤ) (b u : ℤ → ℤ → ℤ) : Idx s → Row s α β → ℤ
  | none, r => g (e r.2.1)
  | some none, r => b (e r.1.1) (e (r.2.2 base))
  | some (some i), r => u (e r.1.1) (e (r.2.2 i))

theorem readable [DecidableEq X] (A : Format X α) (hs : s.Nonempty) (y : X)
    (g : ℤ → ℤ) (b u : ℤ → ℤ → ℤ) :
    ∀ j, ∃ x ∈ insert y s, ∀ r t, (fmt β A hs y).eqAt x r t →
      terms base e g b u j r = terms base e g b u j t := by
  have old (i : s) (r t) (h : (fmt β A hs y).eqAt i r t) :
      r.1.1 = t.1.1 ∧ r.2.2 i = t.2.2 i :=
    ⟨h.1.1 i.property, (Format.legs_eqAt ..).mp h.2.2 i rfl⟩
  rintro (_ | (_ | i))
  · refine ⟨y,Finset.mem_insert_self ..,fun r t h => ?_⟩
    rw [terms, terms, (Format.single_eqAt ..).mp h.2.1 rfl]
  · refine ⟨base,Finset.mem_insert_of_mem base.property,fun r t h => ?_⟩
    obtain ⟨h₁,h₂⟩ := old base r t h
    rw [terms, terms,h₁,h₂]
  · refine ⟨i,Finset.mem_insert_of_mem i.property,fun r t h => ?_⟩
    obtain ⟨h₁,h₂⟩ := old i r t h
    rw [terms, terms,h₁,h₂]

def w : Idx s → Row s α β → ℤ :=
  terms base e (fun g => g) (fun z u => -z - s.card * u) (fun _ u => u)

def v : Idx s → Row s α β → ℤ :=
  terms base e (fun g => g^2) (fun z u => -(z^2) - 2*z*(s.card * u))
    (fun z u => 2*z*u)

def d : Idx s → Row s α β → ℤ :=
  terms base e (fun _ => 0) (fun _ u => -(s.card * u^2)) (fun _ u => u^2)

theorem w_bound (q : ℕ) (h : ∀ j, |e j| ≤ q) (i) (r : Row s α β) :
    |w base e i r| ≤ ↑((s.card+1)*q) := by
  push_cast
  have qle : (q : ℤ) ≤ (s.card + 1) * (q : ℤ) := le_mul_of_one_le_left
    (by positivity) (by omega)
  rcases i with _ | (_ | i)
  · exact (h _).trans qle
  · rw [w,terms]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg (Int.natCast_nonneg _), add_mul, one_mul, add_comm _ (q:ℤ)]
    exact add_le_add (h _) (mul_le_mul_of_nonneg_left (h _) (by positivity))
  · exact (h _).trans qle

variable (r : Row s α β)

theorem v_id (hw : ∑ i, w base e i r = 0) :
    ∑ i, v base e i r = (e r.2.1 - e r.1.1)^2 := by
  simp only [w,Fintype.sum_option,terms] at hw
  simp only [v,Fintype.sum_option,terms,← Finset.mul_sum]
  linear_combination 2 * e r.1.1 * hw

theorem g_eq (hw : ∑ i, w base e i r = 0) (hv : ∑ i, v base e i r = 0) :
    e r.2.1 = e r.1.1 := by
  rwa [v_id base e _ hw, sq_eq_zero_iff, sub_eq_zero] at hv

theorem d_id (hw : ∑ i, w base e i r = 0) (hv : ∑ i, v base e i r = 0) :
    ∑ i, d base e i r = ∑ j, (e (r.2.2 j) - e (r.2.2 base))^2 := by
  have he := g_eq base e r hw hv
  simp only [w,Fintype.sum_option,terms,he] at hw
  simp only [d,Fintype.sum_option,terms, sub_sq, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  linear_combination 2 * e (r.2.2 base) * hw

theorem good_iff (he : Function.Injective e) :
    Good base r ↔
      (∑ i, w base e i r = 0) ∧ (∑ i, v base e i r = 0) ∧ (∑ i, d base e i r = 0) := by
  constructor
  · rintro ⟨g,u⟩
    have hw : ∑ i, w base e i r = 0 := by
      simp only [w,Fintype.sum_option,terms,g]
      have : ∑ j, e (r.2.2 j) = s.card * e (r.2.2 base) := by
        trans ∑ _j : s, e (r.2.2 base)
        · exact Finset.sum_congr rfl fun j _ => congrArg _ (u j)
        simp
      rw [this]
      ring
    have hv : ∑ i, v base e i r = 0 := by
      rw [v_id base e _ hw,g]
      simp
    refine ⟨hw,hv,?_⟩
    rw [d_id base e _ hw hv]
    apply Finset.sum_eq_zero
    intro j _
    rw [u j]
    simp
  · rintro ⟨hw,hv,hd⟩
    refine ⟨he (g_eq base e _ hw hv), fun j => he ?_⟩
    rw [d_id base e _ hw hv,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hd
    simpa [sub_eq_zero] using hd j (Finset.mem_univ j)

end OAI.NumberTheory.Langlands.Tensor.Copy
end

public section

/-! # One-point copy estimate with additive error -/

namespace OAI.NumberTheory.Langlands.Tensor.Copy

variable {X K α β : Type} {s : Finset X} [DecidableEq X]
variable [Field K] {τ : Tariff K} {p : Price X K}

def overhead (s : Finset X) : ℕ :=
  (s.card + 1) * (2 * Fintype.card (Idx s)) + 1

variable [Finite α] [Finite β]

open Classical in
private theorem bound_good (hp : p.WeakLaw τ) (hna : τ.side = 0)
    [Nonempty β]
    (A : Format X α) (hs : s.Nonempty) (base : s) (y : X)
    (t : Row s α β → K) :
    p.eval (fmt β A hs y) (fun r => if Good base r then t r else 0) ≤
      p.eval (fmt β A hs y) t + ↑(p.width τ (insert y s) *
        Real.log ((overhead s : ℝ) * Nat.card β)) := by
  let q := Nat.card β
  have hq : 1 ≤ q := Nat.card_pos
  let f : β ≃ Fin q := Finite.equivFin β
  let e (z) : ℤ := (f z).val
  have he : Function.Injective e :=
    fun _ _ g => f.injective (Fin.ext (Int.ofNat_inj.mp g))
  have bd (z) : |e z| ≤ q := by
    unfold e
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact Int.ofNat_le.mpr (f z).isLt.le
  let B := fmt β A hs y
  have ht : (insert y s).Nonempty := Finset.insert_nonempty ..
  let t₁ (r) := if ∑ i, w base e i r = 0 then t r else 0
  let t₂ (r) := if ∑ i, v base e i r = 0 then t₁ r else 0
  let t₃ (r) := if ∑ i, d base e i r = 0 then t₂ r else 0
  have eq (r) : (if Good base r then t r else 0) = t₃ r := by
    simp only [good_iff base e r he,t₃,t₂,t₁, ← ite_and]
    apply if_congr
    · exact ⟨fun ⟨a,b,c⟩ => ⟨c,b,a⟩,fun ⟨a,b,c⟩ => ⟨c,b,a⟩⟩
    · rfl
    · rfl
  simp_rw [eq]
  calc
    p.eval B t₃ ≤ p.eval B t₂ := by
      apply hp.face_int hna t₂ ht (d base e) (readable base e A hs y _ _ _)
      intro r hr
      simp [-Fintype.sum_option, t₂,t₁] at hr
      rw [d_id base e r hr.2.1 hr.1]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    _ ≤ p.eval B t₁ := by
      apply hp.face_int hna t₁ ht (v base e) (readable base e A hs y _ _ _)
      intro r hr
      simp [-Fintype.sum_option, t₁] at hr
      rw [v_id base e r hr.1]
      exact sq_nonneg _
    _ ≤ _ := by
      refine (hp.mask_int hna t ht (w base e) (readable base e A hs y _ _ _)
        _ (w_bound base e q bd)).trans ?_
      apply add_le_add_right
      apply WithBot.coe_le_coe.mpr
      apply mul_le_mul_of_nonneg_left _ ((hp.law_of_nonarch hna).width_nonneg _)
      apply Real.log_le_log (by positivity)
      unfold overhead
      change _ ≤ _ * (q : ℝ)
      push_cast
      have : 1 ≤ (q : ℝ) := by exact_mod_cast hq
      linarith

omit [DecidableEq X] in
private theorem start (hp : p.WeakLaw τ) (hna : τ.side = 0)
    (A : Format X α) (hs : s.Nonempty) (y : X)
    (t : β × α → K) :
    p.eval (fmt β A hs y) (fun r => t r.1) ≤
      p.eval ((Format.diag s hs).prod A) t := by
  let U : Format X β := .single y
  let V : Format X (s → β) := .legs Subtype.val
  have hU : p.eval U (fun _ => 1) ≤ 0 := by
    unfold U
    rw [hp.single, τ.vec_le_nonarch hna]
    simp
  have hV : p.eval V (fun _ => 1) ≤ 0 := by
    simpa [hna] using hp.full_one_le (A := V) (Format.isFull_legs _)
  have hUV : p.eval (U.prod V) (fun _ => 1) ≤ 0 := by
    simpa only [← hp.prod,one_mul] using add_nonpos hU hV
  have k := add_le_add_right hUV (p.eval ((Format.diag s hs).prod A) t)
  simp only [← hp.prod,mul_one,add_zero] at k
  exact k

open Classical in
private theorem finish (hp : p.WeakLaw τ)
    (A : Format X α) (hs : s.Nonempty) (base : s) (y : X)
    (t : β × α → K) :
    p.eval (fmt β A hs y) (fun r => if Good base r then t r.1 else 0) =
      p.eval ((Format.diag (insert y s) (Finset.insert_nonempty ..)).prod A) t +
      p.eval (.diag s hs) (fun _ : β => 1) := by
  rw [← hp.prod]
  symm
  let j : (β × α) × β → Row s α β := fun i => (i.1,i.1.1,fun _ => i.2)
  apply p.eval_pad j
  · intro x a b
    simp only [j,fmt,Format.prod_eqAt,Format.diag_eqAt,Format.single_eqAt,
      Format.legs_eqAt,Finset.mem_insert]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
      exact ⟨⟨fun h => h.elim h₃ h₁,h₂⟩,fun h => h₄ ⟨x,h⟩ rfl⟩
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      exact ⟨⟨fun h => h₁ (.inr h),h₂⟩,fun h => h₁ (.inl h),
        fun i e => h₃ (e ▸ i.property)⟩
  · simp [Good,j]
  · rintro ⟨⟨z,a⟩,g,u⟩ h
    apply ite_eq_right
    rintro ⟨he,hc⟩
    exact h ⟨((z,a),u base), Prod.ext rfl (Prod.ext he.symm
      (funext fun i => (hc i).symm))⟩

theorem copy_step (hp : p.WeakLaw τ) (hna : τ.side = 0) [Nonempty β]
    (A : Format X α) (hs : s.Nonempty) (y : X)
    (t : β × α → K) :
    p.eval ((Format.diag (insert y s) (Finset.insert_nonempty ..)).prod A) t ≤
      p.eval ((Format.diag s hs).prod A) t
        + ↑((p.width τ (insert y s) - p.width τ s) * Real.log (Nat.card β))
        + ↑(p.width τ (insert y s) * Real.log (overhead s)) := by
  have : Nonempty (↥s) := hs.to_subtype
  obtain ⟨base⟩ := this
  have h := (bound_good hp hna A hs base y (fun r => t r.1)).trans
    (add_le_add_left (start hp hna A hs y t) _)
  have h₁ : 0 < (Nat.card β : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have h₂ : 0 < (overhead s : ℝ) := by unfold overhead; positivity
  rw [finish hp A hs base y t, hp.diag_one, hna, add_zero,
    Real.log_mul h₂.ne' h₁.ne'] at h
  apply (WithBot.add_le_add_iff_right
    (WithBot.coe_ne_bot (a := p.width τ s * Real.log (Nat.card β)))).mp
  refine h.trans_eq ?_
  simp only [add_assoc, ← WithBot.coe_add]
  congr 2
  ring

end OAI.NumberTheory.Langlands.Tensor.Copy
