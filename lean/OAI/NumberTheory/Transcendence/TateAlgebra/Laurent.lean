module

public import OAI.NumberTheory.Transcendence.TateAlgebra.Division

/-!
# A Laurent split

Algebraic gluing lemma for a Laurent cover. Concretely, consider
series in one more variable on each side (`Y`, `Z`) and in two
more on the overlap (`Y`, `Z`). Suppose series F, G agree modulo
the relations
* a given ideal in W,
* YZ = 1,
* Y = f (another given series in W).

Then there is H in W restricting to F, G respectively, modulo
the given ideal and Y = f respectively fZ = 1.

Proof: project to nonnegative and negative Laurent degrees in Y.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TateAlgebra

open Filter Topology

variable {ι : Type*}
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

section Clip

variable {κ : Type*}

structure Clip (ι κ : Type*) where
  cut : (ι →₀ ℕ) → Option (κ →₀ ℕ)
  bound : ∀ d e, cut d = some e → Finsupp.degree e ≤ Finsupp.degree d

variable (c : Clip ι κ)

namespace T

variable {r : Radius} (hr : 1 ≤ r)

omit [CompleteSpace K] in
lemma clip_bound (hr : 1 ≤ r) (d : ι →₀ ℕ) :
    ‖((c.cut d).elim 0 (mon X) : T κ K r)‖ ≤ (r : ℝ) ^ Finsupp.degree d * 1 := by
  rw [mul_one]
  cases h : c.cut d with
  | none => simpa using (pow_pos r.property (Finsupp.degree d)).le
  | some e => simpa using pow_le_pow_right₀ hr (c.bound d e h)

def clip : T ι K r →L[K] T κ K r := lift (clip_bound c hr)

lemma clip_mon (d) :
    clip c hr (mon X d : T ι K r) = (c.cut d).elim 0 (mon X) :=
  lift_mon ..

lemma clip_res (f : T ι K r) :
    clip c le_rfl (res hr f) = res hr (clip c hr f) := by
  induction f using induction with
  | closed =>
    exact isClosed_eq (Continuous.comp (clip ..).continuous (continuous_res hr))
      ((continuous_res hr).comp (clip ..).continuous)
  | add _ _ h h' => rw [map_add, map_add, map_add, map_add, h, h']
  | monomial a d =>
    simp only [map_smul, map_mon, res_X, clip_mon]
    cases c.cut d <;> simp [map_mon]

end T

namespace W

lemma clip_mem (f : W ι K) :
    T.clip c le_rfl (incl f) ∈ wash κ K := by
  obtain ⟨r,hr,g,rfl⟩ := (eventually_lift f).exists
  rw [incl_toW, T.clip_res, ← incl_toW hr]
  exact (toW hr _).property

lemma ex_clip :
    ∃ ψ : W ι K →L[K] W κ K, ∀ f, incl (ψ f) = T.clip c le_rfl (incl f) := by
  refine ⟨{ toFun := fun f => ⟨_, clip_mem c f⟩
            map_add' := ?_
            map_smul' := ?_
            cont := ((T.clip ..).continuous.comp continuous_incl).subtype_mk _ }, fun _ => rfl⟩
  all_goals intros; apply Subtype.ext; simp

def clip : W ι K →L[K] W κ K := (ex_clip c).choose

lemma clip_mon (d : ι →₀ ℕ) :
    clip c (mon X d : W ι K) = (c.cut d).elim 0 (mon X) := by
  apply incl_injective
  rw [clip, (ex_clip c).choose_spec, map_mon]
  simp only [incl_X, T.clip_mon]
  cases c.cut d <;> simp [map_mon]

end W

end Clip

namespace Laurent

open W

variable [Finite ι]

-- Base plus Y,Z. Indexing Option (Option ι), none=Y, some none=Z.

def y : W (Option (Option ι)) K := X none

def z : W (Option (Option ι)) K := X (some none)

def base : W ι K →ₐ[K] W (Option (Option ι)) K :=
  rename (fun i => some (some i))

def plus : W (Option ι) K →ₐ[K] W (Option (Option ι)) K :=
  rename (fun i => i.map some)

def minus : W (Option ι) K →ₐ[K] W (Option (Option ι)) K :=
  rename some

def ct : W (Option ι) K →ₐ[K] W ι K :=
  bind (x := fun i => i.elim 0 X) (by rintro (_|i) <;> simp)

@[fun_prop]
lemma continuous_base : Continuous (base (ι := ι) (K := K)) := continuous_rename _

@[fun_prop]
lemma continuous_plus : Continuous (plus (ι := ι) (K := K)) := continuous_rename _

@[fun_prop]
lemma continuous_minus : Continuous (minus (ι := ι) (K := K)) := continuous_rename _

@[fun_prop]
lemma continuous_ct : Continuous (ct (ι := ι) (K := K)) := continuous_bind _

attribute [local fun_prop] W.continuous_rename

lemma rename_rename {κ τ : Type*} [Finite κ] (e : ι → κ) (d : κ → τ)
    (f : W ι K) :
    rename d (rename e f) = rename (fun i => d (e i)) f := by
  rewrite [← AlgHom.comp_apply]
  apply map_unique
  · exact cont_comp (continuous_rename (K := K) d) (continuous_rename (K := K) e)
  · exact continuous_rename _
  · simp

lemma plus_rename (f : W ι K) : plus (rename some f) = base f :=
  rename_rename some (fun i => i.map some) f

lemma minus_rename (f : W ι K) : minus (rename some f) = base f :=
  rename_rename some some f

lemma ct_rename (f : W ι K) : ct (rename some f) = f :=
  left_inverse (continuous_rename some) continuous_ct (by simp [ct]) f

lemma plus_X : plus (X none : W (Option ι) K) = y := by simp [plus, y]

lemma minus_X : minus (X none : W (Option ι) K) = z := by simp [minus, z]

lemma ct_X : ct (X none : W (Option ι) K) = 0 := by simp [ct]

def block (i j : ℕ) (f : W ι K) : W (Option (Option ι)) K :=
  y ^ i * (z ^ j * base f)

lemma mon2 (e : Option (Option ι) →₀ ℕ) :
    (mon X e : W (Option (Option ι)) K) = block (e none) (e (some none)) (mon X e.some.some) := by
  rw [mon_option, mon_option]
  simp [block, y, z, base, map_mon]

lemma mon1 (e : Option ι →₀ ℕ) :
    (mon X e : W (Option ι) K) = X none ^ e none * rename some (mon X e.some) := by
  rw [mon_option, map_mon]
  simp

@[elab_as_elim]
lemma ind2 {p : W (Option (Option ι)) K → Prop} (closed : IsClosed {f | p f})
    (basic : ∀ i j f, p (block i j f))
    (add : ∀ f g, p f → p g → p (f + g))
    (f : W (Option (Option ι)) K) : p f :=
  W.induction (p := p) closed (by
    intro a e
    rw [mon2, block, ← mul_smul_comm, ← mul_smul_comm, ← map_smul]
    exact basic ..) add f

@[elab_as_elim]
lemma ind1 {p : W (Option ι) K → Prop} (closed : IsClosed {f | p f})
    (basic : ∀ (i : ℕ) f, p (X none ^ i * rename some f))
    (add : ∀ f g, p f → p g → p (f + g))
    (f : W (Option ι) K) : p f :=
  W.induction (p := p) closed (by
    intro a e
    rw [mon1, ← mul_smul_comm, ← map_smul]
    exact basic ..) add f

structure Part where
  degree : ℕ → ℕ → Option ℕ
  bound : ∀ i j k, degree i j = some k → k ≤ i + j

variable (p : Part)

def selector : Clip (Option (Option ι)) (Option ι) where
  cut e := (p.degree (e none) (e (some none))).map (fun k => e.some.some.optionElim k)
  bound e _ h := by
    obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [degree_option, degree_option e, degree_option e.some]
    simpa [← add_assoc] using p.bound _ _ _ hk

def proj : W (Option (Option ι)) K →L[K] W (Option ι) K := clip (selector p)

def factor (i j : ℕ) : W (Option ι) K :=
  (p.degree i j).elim 0 (fun k => X none ^ k)

lemma proj_block_mon (i j : ℕ) (e : ι →₀ ℕ) :
    proj p (block i j (mon X e : W ι K)) = factor p i j * rename some (mon X e) := by
  have eq : mon X ((e.optionElim j).optionElim i) = block i j (mon X e : W ι K) := by
    rw [mon2]
    simp
  rw [← eq, proj, clip_mon, factor]
  simp [selector]
  cases p.degree i j <;> simp
  rw [mon1]
  simp

lemma proj_block (i j : ℕ) (f : W ι K) :
    proj p (block i j f) = factor p i j * rename some f := by
  induction f using W.induction with
  | closed => unfold block; exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ h h' =>
    rw [map_add, mul_add, ← h, ← h']
    simp only [block, map_add, mul_add]
  | monomial a e =>
    rw [block, map_smul, map_smul, mul_smul_comm, mul_smul_comm, mul_smul_comm, map_smul,
      ← block, proj_block_mon]

lemma proj_base_mul (f : W ι K) (g : W (Option (Option ι)) K) :
    proj p (base f * g) = rename some f * proj p g := by
  induction g using ind2 with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ h h' => rw [mul_add, map_add, map_add, h, h', mul_add]
  | basic i j g =>
    have e : base f * block i j g = block i j (f * g) := by
      rw [block, block, mul_left_comm, mul_left_comm (base f), map_mul]
    rw [e, proj_block, proj_block, map_mul, mul_left_comm]

lemma y_mul_block (i j : ℕ) (f : W ι K) :
    y * block i j f = block (i+1) j f := by rw [block, block, pow_succ', mul_assoc]

lemma z_mul_block (i j : ℕ) (f : W ι K) :
    z * block i j f = block i (j+1) f := by
  rw [block, block, pow_succ', mul_left_comm, mul_assoc]

lemma proj_yz_mul (h : ∀ i j, p.degree (i+1) (j+1) = p.degree i j)
    (g : W (Option (Option ι)) K) :
    proj p ((y*z - 1)*g) = 0 := by
  induction g using ind2 with
  | closed => exact isClosed_eq (by fun_prop) continuous_const
  | add _ _ h h' => rw [mul_add, map_add, h, h', add_zero]
  | basic =>
    rw [sub_mul, one_mul, mul_assoc, z_mul_block, y_mul_block, map_sub, proj_block, proj_block,
      factor, factor, h, sub_self]

/-- Overlap relations apart from Y=f. -/
def overlap (I : Ideal (W ι K)) : Ideal (W (Option (Option ι)) K) :=
  I.map base ⊔ Ideal.span {y*z - 1}

private lemma map_ind {A B : Type*} [CommRing A] [CommRing B]
    {F : Type*} [FunLike F A B]
    {I : Ideal A} {f : F} (P : B → Prop) {g : B} (hg : g ∈ I.map f)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (mem : ∀ a ∈ I, ∀ b, P (f a * b)) : P g := by
  suffices ∀ t, P (g*t) from (mul_one g) ▸ this 1
  unfold Ideal.map Ideal.span at hg
  induction hg using Submodule.span_induction with
  | mem g hg => obtain ⟨a,ha,rfl⟩ := hg; exact mem a ha
  | zero => simpa
  | add _ _ _ _ ih ih' => intro t; rw [add_mul]; exact add _ _ (ih _) (ih' _)
  | smul a x _ ih => intro t; rw [smul_eq_mul, mul_comm a x, mul_assoc]; exact ih _

lemma proj_mem (h : ∀ i j, p.degree (i+1) (j+1) = p.degree i j)
    {I : Ideal (W ι K)} {g} (hg : g ∈ overlap I) :
    proj p g ∈ I.map (rename some) := by
  obtain ⟨g,hg',u,hu,rfl⟩ := Submodule.mem_sup.mp hg
  obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hu
  rw [map_add, proj_yz_mul p h, add_zero]
  refine map_ind (fun g => proj p g ∈ I.map (rename some)) hg' ?_ ?_ ?_
  · rw [map_zero]; exact zero_mem _
  · intro a b ha hb; rw [map_add]; exact add_mem ha hb
  · intro a ha b
    rw [proj_base_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)

def pos : Part where
  degree i j := if j ≤ i then some (i - j) else none
  bound i j k := by split_ifs <;> simp; omega

def neg : Part where
  degree i j := if i < j then some (j - (i+1)) else none
  bound i j k := by split_ifs <;> simp; omega

lemma shift_pos (i j : ℕ) : pos.degree (i+1) (j+1) = pos.degree i j := by simp [pos]

lemma shift_neg (i j : ℕ) : neg.degree (i+1) (j+1) = neg.degree i j := by simp [neg]

lemma plus_block (i : ℕ) (f : W ι K) :
    plus (X none ^ i * rename some f) = block i 0 f := by
  rw [map_mul, map_pow, plus_X, plus_rename, block, pow_zero, one_mul]

lemma minus_block (i : ℕ) (f : W ι K) :
    minus (X none ^ i * rename some f) = block 0 i f := by
  rw [map_mul, map_pow, minus_X, minus_rename, block, pow_zero, one_mul]

lemma pos_plus (g : W (Option ι) K) : proj pos (plus g) = g := by
  induction g using ind1 with
  | closed => exact isClosed_eq (by fun_prop) continuous_id
  | add _ _ h h' => rw [map_add, map_add, h, h']
  | basic =>
    rw [plus_block, proj_block]
    simp [factor, pos]

lemma neg_plus (g : W (Option ι) K) : proj neg (plus g) = 0 := by
  induction g using ind1 with
  | closed => exact isClosed_eq (by fun_prop) continuous_const
  | add _ _ h h' => rw [map_add, map_add, h, h', add_zero]
  | basic =>
    rw [plus_block, proj_block]
    simp [factor, neg]

def const : W (Option ι) K →ₐ[K] W (Option ι) K :=
  (rename some).comp ct

@[fun_prop]
lemma continuous_const' : Continuous (const (ι := ι) (K := K)) :=
  cont_comp (continuous_rename _) continuous_ct

lemma const_X : const (X none : W (Option ι) K) = 0 := by
  rw [const, AlgHom.comp_apply, ct_X, map_zero]

lemma const_rename (f : W ι K) : const (rename some f) = rename some f := by
  rw [const, AlgHom.comp_apply, ct_rename]

lemma pos_minus (g : W (Option ι) K) : proj pos (minus g) = const g := by
  induction g using ind1 with
  | closed => exact isClosed_eq (by fun_prop) continuous_const'
  | add _ _ h h' => rw [map_add, map_add, h, h', map_add]
  | basic i =>
    rw [minus_block, proj_block, map_mul, map_pow, const_X, const_rename]
    cases i <;> simp [factor, pos]

lemma neg_minus (g : W (Option ι) K) : X none * proj neg (minus g) = g - const g := by
  induction g using ind1 with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ h h' => rw [map_add, map_add, mul_add, h, h', map_add, add_sub_add_comm]
  | basic i =>
    rw [minus_block, proj_block, map_mul, map_pow, const_X, const_rename]
    cases i <;> simp [factor, neg, pow_succ', mul_assoc]

lemma factor_step_pos (i j : ℕ) :
    factor (ι := ι) (K := K) pos (i+1) j =
      X none * factor pos i j + const (factor neg i j) := by
  rcases lt_trichotomy j (i+1) with h|rfl|h
  · have h' : j ≤ i := by omega
    simp [factor, pos, neg, h.le, h', h'.not_gt, show i+1-j = i-j+1 by omega, pow_succ']
  · simp [factor, pos, neg]
  · have h' : i < j := by omega
    simp [factor, pos, neg, h.not_ge, h', h'.not_ge, const_X, zero_pow (by omega : j-(i+1) ≠ 0)]

lemma factor_step_neg (i j : ℕ) :
    X none * factor (ι := ι) (K := K) neg (i+1) j =
      factor neg i j - const (factor neg i j) := by
  rcases lt_trichotomy j (i+1) with h|rfl|h
  · have h' : j ≤ i := by omega
    simp [factor, neg, h.not_gt, h'.not_gt]
  · simp [factor, neg]
  · have h' : i < j := by omega
    simp [factor, neg, h, h', const_X, show j-(i+1) = j-(i+1+1)+1 by omega, pow_succ']

lemma pos_y (g : W (Option (Option ι)) K) :
    proj pos (y * g) = X none * proj pos g + const (proj neg g) := by
  induction g using ind2 with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ h h' =>
    rw [mul_add, map_add, h, h', map_add, map_add, map_add, mul_add, add_add_add_comm]
  | basic =>
    rw [y_mul_block, proj_block, proj_block, proj_block, factor_step_pos, map_mul,
      const_rename, add_mul, mul_assoc]

lemma neg_y (g : W (Option (Option ι)) K) :
    X none * proj neg (y * g) = proj neg g - const (proj neg g) := by
  induction g using ind2 with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ h h' =>
    rw [mul_add, map_add, mul_add, h, h', map_add, map_add, add_sub_add_comm]
  | basic =>
    rw [y_mul_block, proj_block, proj_block, ← mul_assoc, factor_step_neg, map_mul,
      const_rename, sub_mul]

variable (I : Ideal (W ι K)) (f : W ι K)

def plusIdeal : Ideal (W (Option ι) K) :=
  I.map (rename some) ⊔ Ideal.span {X none - rename some f}

def minusIdeal : Ideal (W (Option ι) K) :=
  I.map (rename some) ⊔ Ideal.span {rename some f * X none - 1}

def bothIdeal : Ideal (W (Option (Option ι)) K) :=
  overlap I ⊔ Ideal.span {y - base f}

variable {I f}

private lemma pos_finish {A : Type*} [CommRing A] {J : Ideal A} {F c d x t B : A}
    (h : F - c - (x*B + d - t*B) ∈ J) :
    F - (c+d) ∈ J ⊔ Ideal.span {x-t} := by
  exact Submodule.mem_sup.mpr ⟨_,h,(x-t)*B,Ideal.mem_span_singleton.mpr ⟨_,rfl⟩,by ring⟩

private lemma neg_finish {A : Type*} [CommRing A] {J : Ideal A} {G c d x t B : A}
    (h : 0 - (G - c) - ((B - d) - x*(t*B)) ∈ J) :
    G - (c+d) ∈ J ⊔ Ideal.span {t*x-1} := by
  exact Submodule.mem_sup.mpr ⟨_, neg_mem h,(t*x-1)*B,Ideal.mem_span_singleton.mpr ⟨_,rfl⟩,by ring⟩

lemma pos_glue {F G : W (Option ι) K} {B}
    (h : plus F - minus G - (y - base f)*B ∈ overlap I) :
    F - (const G + const (proj neg B)) ∈ plusIdeal I f := by
  have hp := proj_mem pos shift_pos h
  rw [sub_mul, map_sub, map_sub, map_sub, pos_plus, pos_minus, pos_y, proj_base_mul] at hp
  exact pos_finish hp

lemma neg_glue {F G : W (Option ι) K} {B}
    (h : plus F - minus G - (y - base f)*B ∈ overlap I) :
    G - (const G + const (proj neg B)) ∈ minusIdeal I f := by
  have hp := Ideal.mul_mem_left _ (X none) (proj_mem neg shift_neg h)
  rw [sub_mul, map_sub, map_sub, map_sub, neg_plus, proj_base_mul, mul_sub, mul_sub, mul_sub,
    mul_zero, neg_minus, neg_y] at hp
  exact neg_finish hp

/-- Gluing F and G under Laurent split at f. -/
lemma glue {F G : W (Option ι) K} (h : plus F - minus G ∈ bothIdeal I f) :
    ∃ H : W ι K, F - rename some H ∈ plusIdeal I f ∧ G - rename some H ∈ minusIdeal I f := by
  obtain ⟨E,hE,g,hg,e⟩ := Submodule.mem_sup.mp h
  obtain ⟨B,rfl⟩ := Ideal.mem_span_singleton.mp hg
  have hm : plus F - minus G - (y - base f)*B ∈ overlap I := by
    rw [← e, add_sub_cancel_right]; exact hE
  refine ⟨ct G + ct (proj neg B), ?_⟩
  rw [map_add]
  exact ⟨pos_glue hm, neg_glue hm⟩

lemma plus_le_iff (J : Ideal (W (Option ι) K)) :
    plusIdeal I f ≤ J ↔ I ≤ J.comap (rename some) ∧ X none - rename some f ∈ J := by
  rw [plusIdeal, sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem]

lemma minus_le_iff (J : Ideal (W (Option ι) K)) :
    minusIdeal I f ≤ J ↔ I ≤ J.comap (rename some) ∧ rename some f * X none - 1 ∈ J := by
  rw [minusIdeal, sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem]

lemma both_le_iff (J : Ideal (W (Option (Option ι)) K)) :
    bothIdeal I f ≤ J ↔
      (I ≤ J.comap base ∧ y*z - 1 ∈ J) ∧ y - base f ∈ J := by
  rw [bothIdeal, overlap, sup_le_iff, sup_le_iff, Ideal.map_le_iff_le_comap,
    Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem]

lemma both_iterated_le :
    plusIdeal (minusIdeal I f) (rename some f) ≤ bothIdeal I f := by
  obtain ⟨⟨h,h1⟩,h2⟩ := (both_le_iff (bothIdeal I f)).mp le_rfl
  rw [plus_le_iff, minus_le_iff]
  refine ⟨⟨fun a ha => ?_, ?_⟩, ?_⟩
  · change minus (rename some a) ∈ bothIdeal I f
    rw [minus_rename]
    exact h ha
  · change minus (rename some f * X none - 1) ∈ bothIdeal I f
    rw [map_sub, map_mul, minus_rename, minus_X, map_one]
    have e := sub_mem h1 (Ideal.mul_mem_right z _ h2)
    rwa [sub_mul, sub_sub_sub_cancel_left] at e
  · change y - minus (rename some f) ∈ bothIdeal I f
    rwa [minus_rename]

end Laurent

end OAI.NumberTheory.Transcendence.TateAlgebra
