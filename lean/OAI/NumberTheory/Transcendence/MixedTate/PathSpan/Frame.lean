module

public import OAI.NumberTheory.Transcendence.Curves.Paths.TWordsBasis
public import OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Matrix

/-!
# Observations acting on the truncated word algebra

We specialize a Tate frame to a truncated word space and prove naturality
and the derivation rule for observations when compatibility of rational
structures is known. With rational subspaces indexed by endpoints, compatible
products and inertia at tangents (`Net`), we deduce formulas for how observations
act on some words ending in many repetitions of a single letter.

Specifically, with a distinguished symbol z (later the puncture 0), a normal word
consists of other letters followed by a trail of z's. Its state is the reversal
of that first part; depth is the length of the state. For the action of a single
observation between two normal words with nonempty trails and total lengths
differing by the degree of the observation, we prove (`Net.D_normal`) that the
coefficient only depends on the two states, not the trail lengths (`Net.edge`).
Nonzero edges can only go from state u to state v with u a sublist of v. In the
critical case where depth increases by exactly one, again using inertia, we get
an explicit `cross` formula up to a same-head error only in degree one.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.PathSpan

open Curves Curves.Series

structure WFrame (α : Type) (N : ℕ) [Finite α] [DecidableEq α] where
  mat : TMatrix (Word α N)
  deg (i) : mat.deg i = i.val.length

attribute [simp] WFrame.deg

variable {α : Type} {N : ℕ}

lemma text_ext {x y : TWords ℂ α N} (h : ∀ i : Word α N, x i = y i) : x = y :=
  Series.ext fun l hl => h ⟨l,hl⟩

variable [Finite α] [DecidableEq α]

namespace WFrame

variable (p : WFrame α N)

def col (j : Word α N) : TWords ℂ α N :=
  .ofFn fun i => p.mat.P i j

lemma col_apply (i j : Word α N) : p.col j i = p.mat.P i j := by simp [col]

def rational : Submodule ℚ (TWords ℂ α N) := Submodule.span ℚ (Set.range p.col)

lemma col_mem (j) : p.col j ∈ p.rational := Submodule.subset_span (Set.mem_range_self _)

lemma coordinates {κ : Type} (M : Matrix (Word α N) κ ℂ)
    (h : ∀ j, Series.ofFn (fun i => M i j) ∈ p.rational) :
    ∃ B : Matrix (Word α N) κ ℂ, M = p.mat.P.val * B ∧ ∀ i j, ∃ r : ℚ, B i j = r := by
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun ℚ).mp (h j)
  refine ⟨.of fun i j => c j i, ?_, fun i j => ⟨c j i,rfl⟩⟩
  ext i j
  have he := congrArg (fun t : TWords ℂ α N => t i) (hc j).symm
  rw [Matrix.mul_apply]
  simpa only [ofFn_apply, Series.sum_apply, Series.smul_apply, col_apply, Rat.smul_def,
    Matrix.of_apply, mul_comm] using he

lemma col_sum (j : Word α N) :
    ∑ i : Word α N, p.mat.P i j • W i = p.col j := by
  simpa only [col_apply] using sum_W (p.col j)

def D (o : Op) : TWords ℂ α N →ₗ[ℂ] TWords ℂ α N where
  toFun u := .ofFn fun i => ∑ j : Word α N, o.mat p.mat i j * u j
  map_add' u v := text_ext fun i => by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := text_ext fun i => by simp [Finset.mul_sum, mul_left_comm]

lemma D_apply (o : Op) (u) (i : Word α N) :
    p.D o u i = ∑ j : Word α N, o.mat p.mat i j * u j := ofFn_apply ..

lemma D_W (o : Op) (i j : Word α N) : p.D o (W j) i = o.mat p.mat i j := by
  simp [D_apply, ← BWord.ext_iff]

lemma D_W_sum (o : Op) (j : Word α N) :
    p.D o (W j) = ∑ i, o.mat p.mat i j • W i := by
  simpa only [D_W] using (sum_W (p.D o (W j))).symm

lemma D_W_length {o : Op} {l r : List α} (h : p.D o (W r) l ≠ 0) :
    l.length = r.length + o.wt := by
  have hl : l.length ≤ N := by
    by_contra! hh
    exact h (apply_of_length_gt _ hh)
  have hr : r.length ≤ N := by
    by_contra! hh
    exact h (by rw [W_of_length_gt hh, map_zero, Series.zero_apply])
  change p.D o (W (⟨r,hr⟩ : Word α N)) (⟨l,hl⟩ : Word α N) ≠ 0 at h
  rw [D_W] at h
  by_contra! hh
  apply h
  apply o.mat_homog
  simp
  omega

lemma D_one_length {o : Op} {l : List α} (h : p.D o 1 l ≠ 0) : l.length = o.wt := by
  rw [← W_nil] at h
  simpa using p.D_W_length h

/-- Naturality, specifying images of basis elements. -/
lemma D_natural {κ : Type} [Fintype κ] [DecidableEq κ]
    (o : Op) (q : TMatrix κ) (f : κ → TWords ℂ α N)
    (deg : ∀ j l, f j l ≠ 0 → q.deg j = l.length)
    (rat : ∀ j l, ∃ r : ℚ, f j l = r)
    (col : ∀ j, (∑ k, q.P k j • f k) ∈ p.rational)
    (j : κ) :
    p.D o (f j) = ∑ k, o.mat q k j • f k := by
  let F : Matrix (Word α N) κ ℂ := .of fun i j => f j i
  have hp (j) : Series.ofFn (fun i => (F * q.P.val) i j) ∈ p.rational := by
    convert col j using 1
    exact text_ext fun i => by simp [Matrix.mul_apply, F, mul_comm]
  obtain ⟨B, hB, ratB⟩ := p.coordinates _ hp
  have hs : ShiftHomog p.mat.deg q.deg 0 F := by
    intro i j hij
    by_contra hc
    exact hij (by rw [deg j i hc, p.deg, sub_self])
  have eq := o.natural q p.mat F B hs hB (fun i j => rat j i) ratB
  exact text_ext fun i => by
    simpa [D_apply, Matrix.mul_apply, F, mul_comm] using congr($eq.symm i j)

/-- Forget/reweight: a word-coordinate formula passing to the log. -/
lemma D_one_map {β : Type} [Finite β] [DecidableEq β]
    (o : Op) (q : WFrame β N) (ι : α → β) (c : ℕ → ℚ) (hc : c 0 = 1)
    (push : ∀ y ∈ q.rational, ∃ x ∈ p.rational,
      ∀ l, x l = c l.length * y (l.map ι)) (l : List α) :
    p.D o 1 l = c l.length * q.D o 1 (l.map ι) := by
  let lift : TWords ℂ β N →ₗ[ℂ] TWords ℂ α N := {
    toFun y := .of fun t => c t.length * y (t.map ι)
    map_add' x y := text_ext fun i => by simp [mul_add]
    map_smul' z y := text_ext fun i => by simp [mul_left_comm] }
  have app (y : TWords ℂ β N) (t) : lift y t = c t.length * y (t.map ι) := by
    rcases le_or_gt t.length N with ht|ht
    · simp [lift,ht]
    rw [apply_of_length_gt _ ht, apply_of_length_gt y (by simpa), mul_zero]
  have lone : lift 1 = 1 := text_ext fun i => by by_cases hi : i.val = [] <;> simp [app, hi, hc]
  rw [← app]
  suffices ∀ j : Word β N, p.D o (lift (W j)) = lift (q.D o (W j)) by
    have he : p.D o 1 = lift (q.D o 1) := by
      simpa [lone] using this ⟨[], by simp⟩
    rw [he]
  intro j
  rw [q.D_W_sum, map_sum]
  simp_rw [map_smul]
  apply p.D_natural o q.mat (fun j => lift (W j))
  · intro v t h
    by_cases he : v.val = t.map ι
    · simp [he]
    · exact (h (by simp [app, he])).elim
  · intro v t
    simp only [app, W_apply]
    split
    · exact ⟨_, mul_one _⟩
    · exact ⟨0, by simp⟩
  · intro i
    obtain ⟨x,hx,e⟩ := push (q.col i) (q.col_mem i)
    have h : x = lift (q.col i) := text_ext fun j => by rw [app, e]
    rw [← q.col_sum, map_sum] at h
    simp_rw [map_smul] at h
    rwa [← h]

lemma D_inertia (o : Op) (a : α) (h : tatePeriod • X a ∈ p.rational) :
    p.D o (X a) = 0 := by
  let q : TMatrix Unit := .ofMatrix (fun _ => 1) (.of fun _ _ => tatePeriod)
    (by rintro ⟨⟩ ⟨⟩ _; simp)
  have hz (i j) : o.mat q i j = 0 := o.mat_homog q (by
    change 1 - (1:ℤ) ≠ _
    have := o.wt_pos
    omega)
  rw [p.D_natural o q (fun _ => X a) _ _ _ ()]
  · simp [hz]
  · intro i l e
    have : [a] = l := by by_contra hn; simp [hn] at e
    subst l
    rfl
  · intro i l
    simp only [X_apply]
    split
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  · intro i
    simpa [q]

lemma D_concat (q r : WFrame α N) (o : Op)
    (mul : ∀ x ∈ q.rational, ∀ y ∈ r.rational, x * y ∈ p.rational)
    (s t : List α) :
    p.D o (W (s ++ t)) = q.D o (W s) * W t + W s * r.D o (W t) := by
  rcases le_or_gt s.length N with hs|hs
  case inr => simp [← W_mul_W, W_of_length_gt hs]
  rcases le_or_gt t.length N with ht|ht
  case inr => simp [← W_mul_W, W_of_length_gt ht]
  suffices ∀ i j : Word α N,
      p.D o (W (i.val ++ j.val)) = q.D o (W i) * W j + W i * r.D o (W j) from
    this ⟨s,hs⟩ ⟨t,ht⟩
  intro i j
  rw [p.D_natural o (q.mat.tens r.mat) (fun u => W (u.1.val ++ u.2.val)) _ _ _ (i,j)]
  · rw [Fintype.sum_prod_type, q.D_W_sum, r.D_W_sum, Finset.sum_mul, Finset.mul_sum]
    simp [Op.tens_mat_apply, add_smul, Finset.sum_add_distrib]
  · intro u l e
    have hl : u.1.val ++ u.2.val = l := by by_contra hn; simp [hn] at e
    simp [← hl]
  · intro u l
    simp only [W_apply]
    split
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  · rintro ⟨a,b⟩
    have h := mul (q.col a) (q.col_mem a) (r.col b) (r.col_mem b)
    rw [← q.col_sum, ← r.col_sum, Finset.sum_mul] at h
    simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, W_mul_W] at h
    rw [Fintype.sum_prod_type, TMatrix.tens_val]
    exact h

lemma D_low_one (φ : ℂ →ₗ[ℚ] ℂ) (hφ : φ tatePeriod = 0)
    (v : TWords ℂ α N) (hv : v ∈ p.rational) (h : v [] = 1) (a : α) :
    p.D (.low φ hφ) 1 [a] = φ (v [a]) := by
  rcases lt_or_ge N 1 with hn|hn
  · rw [apply_of_length_gt _ hn, apply_of_length_gt _ hn, map_zero]
  let u : Word α N := ⟨[], by simp⟩
  let w : Word α N := ⟨[a], hn⟩
  have du : p.mat.deg u = 0 := by simp [u]
  have dw : p.mat.deg w = 1 := by simp [w]
  rw [← W_nil]
  change p.D _ (W u) w = φ (v w)
  rw [D_W, Op.mat_of_shift _ _ (by rw [du,dw]; rfl)]
  change φ (tatePeriod * p.mat.unip w u) = _
  rw [p.mat.unip_apply, dw, zpow_one, mul_div_cancel₀ _ tatePeriod_ne_zero]
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hv
  change (∑ i, c i • p.col i) u = 1 at h
  simp only [Series.sum_apply, Series.smul_apply, col_apply] at h ⊢
  have tr (i) : p.mat.P u i = if u = i then 1 else 0 := by
    rw [p.mat.triangular u i (by rw [du, p.deg]; simp), du, zpow_zero]
  have hc : c u = 1 := by
    simp [tr] at h
    exact_mod_cast h
  rw [map_sum, Finset.sum_eq_single u]
  · rw [hc, one_smul]
  · intro b _ hb
    have hne : b.val ≠ [] := fun he => hb (BWord.ext he)
    have hk : p.mat.deg w ≤ p.mat.deg b := by
      rw [dw, p.deg]
      exact_mod_cast List.length_pos_iff.mpr hne
    rw [p.mat.triangular w b hk, dw, zpow_one, map_smul]
    split <;> simp [hφ]
  · simp

end WFrame

section Coefficients
omit [Finite α]

omit [DecidableEq α] in
lemma mul_coeff_ne {s t : TWords ℂ α N} {l : List α} (h : (s*t) l ≠ 0) :
    ∃ a b : List α, s a ≠ 0 ∧ t b ≠ 0 ∧ a ++ b = l := by
  have hl : (Bound.fin N).Allows l.length := by
    by_contra hh
    exact h (apply_long _ hh)
  rw [Series.mul_apply _ _ hl] at h
  obtain ⟨⟨a,b⟩, hab, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨a,b,left_ne_zero_of_mul h,right_ne_zero_of_mul h,mem_splits.mp hab⟩

lemma W_coeff_ne {l a : List α} (h : (W a : TWords ℂ α N) l ≠ 0) : a = l := by
  by_contra hn
  exact h (by simp [hn])

lemma mul_W_coeff (s : TWords ℂ α N) {a b : List α} (h : (a ++ b).length ≤ N) :
    (s * W b : TWords ℂ α N) (a ++ b) = s a := by
  have h' : (Bound.fin N).Allows (a ++ b).length := h
  rw [Series.mul_apply _ _ h', Finset.sum_eq_single (a,b)]
  · have hb : b.length ≤ N := by simp at h; omega
    simp [hb]
  · rintro ⟨x,y⟩ hxy hn
    have e : x ++ y = a ++ b := mem_splits.mp hxy
    have ne : b ≠ y := by rintro rfl; exact hn (by simpa using e)
    simp [ne]
  · simp

lemma W_mul_coeff (s : TWords ℂ α N) {a b : List α} (h : (a ++ b).length ≤ N) :
    (W a * s : TWords ℂ α N) (a ++ b) = s b := by
  have h' : (Bound.fin N).Allows (a ++ b).length := h
  rw [Series.mul_apply _ _ h', Finset.sum_eq_single (a,b)]
  · have ha : a.length ≤ N := by simp at h; omega
    simp [ha]
  · rintro ⟨x,y⟩ hxy hn
    have e : x ++ y = a ++ b := mem_splits.mp hxy
    have ne : a ≠ x := by rintro rfl; exact hn (by simpa using e)
    simp [ne]
  · simp

lemma W_mul_ne {s : TWords ℂ α N} {a l : List α} (h : (W a * s : TWords ℂ α N) l ≠ 0) :
    ∃ b, s b ≠ 0 ∧ a ++ b = l := by
  obtain ⟨a', b, ha, hb, he⟩ := mul_coeff_ne h
  exact ⟨b,hb, by rwa [W_coeff_ne ha]⟩

lemma mul_W_ne {s : TWords ℂ α N} {a l : List α} (h : (s * W a : TWords ℂ α N) l ≠ 0) :
    ∃ b, s b ≠ 0 ∧ b ++ a = l := by
  obtain ⟨b, a', hb, ha, he⟩ := mul_coeff_ne h
  exact ⟨b,hb, by rwa [W_coeff_ne ha]⟩

end Coefficients

/-- Use pairs for endpoints; direction irrelevant at ordinary points. -/
abbrev Port := ℂ × ℂˣ
def port (x : ℂ) : Port := (x,1)

/-- Single level and single puncture set, with composition and tangent inertia. -/
structure Net (p : α ↪ ℂ) (N : ℕ) where
  frame : Port → Port → WFrame α N
  mul : ∀ x y z, ∀ a ∈ (frame x y).rational, ∀ b ∈ (frame y z).rational,
    a * b ∈ (frame x z).rational
  inertia : ∀ (x : Port) a, x.1 = p a → tatePeriod • X a ∈ (frame x x).rational

namespace Net

variable {p : α ↪ ℂ} (n : Net p N) (o : Op)

abbrev D (x y : Port) := (n.frame x y).D o

lemma concat (x y z) (s t : List α) :
    n.D o x z (W (s ++ t)) = n.D o x y (W s) * W t + W s * n.D o y z (W t) :=
  WFrame.D_concat _ _ _ _ (n.mul x y z) s t

lemma cocycle (x y z) :
    n.D o x z 1 = n.D o x y 1 + n.D o y z 1 := by
  simpa using n.concat o x y z [] []

lemma d_self (x) : n.D o x x 1 = 0 := by
  exact add_left_cancel ((n.cocycle o x x x).symm.trans (add_zero _).symm)

lemma d_inertia (x : Port) (a) (h : x.1 = p a) : n.D o x x (W [a]) = 0 :=
  WFrame.D_inertia _ _ _ (n.inertia x a h)

lemma inertia_comm (x y : Port) (a) (hx : x.1 = p a) (hy : y.1 = p a) :
    W [a] * n.D o x y 1 = n.D o x y 1 * W [a] := by
  have e := (n.concat o x x y [a] []).symm.trans (n.concat o x y y [] [a])
  rwa [n.d_inertia o _ _ hx, n.d_inertia o _ _ hy, zero_mul, mul_zero, zero_add, add_zero,
    W_nil] at e

lemma tangent_coeff (z x y : Port) (a) (hx : x.1 = p a) (hy : y.1 = p a)
    (b) (h : a ≠ b) (l : List α) (hl : (b :: l).length + 1 ≤ N) :
    n.D o z x 1 (b :: l) = n.D o z y 1 (b :: l) := by
  have t : n.D o x y 1 (b :: l) = 0 := by
    rw [← mul_W_coeff _ (b := [a]) (by simpa), ← n.inertia_comm o x y a hx hy]
    by_contra hn
    obtain ⟨v,-,e⟩ := W_mul_ne hn
    simp [h] at e
  rw [n.cocycle o z x y, Series.add_apply, t, add_zero]

lemma cons_rule (x y : Port) (a) (l : List α) :
    n.D o x y (W (a :: l)) =
      n.D o x (port (p a)) 1 * W (a :: l) +
        W [a] * n.D o (port (p a)) y (W l) := by
  refine (n.concat o x (port (p a)) y [] ([a] ++ l)).trans ?_
  rw [n.concat o _ (port (p a)) y [a] l, n.d_inertia o _ _ rfl, zero_mul, zero_add, W_nil,
    one_mul]
  rfl

lemma sublist (x y : Port) (s t : List α) (h : n.D o x y (W s) t ≠ 0) :
    s.Sublist t := by
  induction s generalizing x t with
  | nil => simp
  | cons a l ih =>
    rw [n.cons_rule, Series.add_apply] at h
    rcases not_and_or.mp (mt (fun p => (congrArg₂ (· + ·) p.1 p.2).trans (add_zero 0)) h) with h|h
    · obtain ⟨b,-,rfl⟩ := mul_W_ne h
      exact List.sublist_append_right ..
    · obtain ⟨b,hb,rfl⟩ := W_mul_ne h
      exact .cons_cons a (ih _ _ hb)

lemma replicate_self (x : Port) (a) (hx : x.1 = p a) (k : ℕ) :
    n.D o x x (W (List.replicate k a)) = 0 := by
  induction k with
  | zero => simpa using n.d_self o x
  | succ k ih =>
    rw [List.replicate_succ]
    refine (n.concat o x x x [a] _).trans ?_
    rw [n.d_inertia o _ _ hx, ih, zero_mul, mul_zero, add_zero]

end Net

omit [Finite α] [DecidableEq α] in
def headPort (p : α ↪ ℂ) (x : Port) : List α → Port
  | [] => x
  | b :: _ => port (p b)

namespace Net

variable {p : α ↪ ℂ} (n : Net p N) (o : Op)

lemma snoc_rule (x y : Port) (a) (l : List α) :
    n.D o x y (W (l ++ [a])) =
      n.D o x (port (p a)) (W l) * W [a] +
        W (l ++ [a]) * n.D o (port (p a)) y 1 := by
  have e := n.concat o x (port (p a)) y (l ++ [a]) []
  rwa [List.append_nil, n.concat o x (port (p a)) (port (p a)) l [a],
    n.d_inertia o _ _ rfl, mul_zero, add_zero, W_nil, mul_one] at e

lemma hit (x y : Port) {u v r : List α} (he : u.length = v.length)
    (hle : (v.reverse ++ r).length ≤ N) (c) (hc : r.getLast? = some c)
    (hne : u.head? ≠ some c) :
    n.D o x y (W u.reverse) (v.reverse ++ r) =
      if u = v then n.D o (headPort p x u) y 1 r else 0 := by
  cases u with
  | nil =>
    have : v = [] := by simpa using he.symm
    simp [this, headPort]
  | cons b t =>
    rw [List.reverse_cons, n.snoc_rule, Series.add_apply]
    have e : (n.D o x (port (p b)) (W t.reverse) * W [b] : TWords ℂ α N)
        (v.reverse ++ r) = 0 := by
      by_contra hn
      obtain ⟨a,-,eq⟩ := mul_W_ne hn
      have : b = c := by
        simpa [List.getLast?_append, hc] using congrArg List.getLast? eq
      exact hne (by simp [this])
    rw [e, zero_add, ← List.reverse_cons]
    split
    · subst v
      exact W_mul_coeff _ hle
    · rename_i ne
      by_contra hn
      obtain ⟨a,-,eq⟩ := W_mul_ne hn
      exact ne (List.reverse_injective (List.append_inj_left eq (by simpa)))

end Net

/-- Normal word with a trail of the distinguished symbol z. The state v
contains no z, and is stored reversed. -/
def normal {β : Type} (z : β) (v : List β) (k : ℕ) := v.reverse ++ List.replicate k z

section Normal
omit [Finite α]

omit [DecidableEq α] in
@[simp] lemma normal_length (z : α) (v) (k) :
    (normal z v k).length = v.length + k := by simp [normal]

variable {z : α} {u v : List α}

lemma normal_count (hu : z ∉ u) (k) : (normal z u k).count z = k := by
  simp [normal, List.count_eq_zero.mpr hu]

lemma normal_state_eq (hu : z ∉ u) (hv : z ∉ v)
    {i j : ℕ} (hi : i > 0) (hj : j > 0)
    {a : List α} (e : normal z u i ++ a = normal z v j) :
    u = v := by
  have aux {w : List α} (h : z ∉ w) (k : ℕ) (hk : k > 0) (r : List α) :
      (normal z w k ++ r).takeWhile (· != z) = w.reverse := by
    cases k with
    | zero => omega
    | succ k =>
      rw [normal, List.append_assoc, List.takeWhile_append_of_pos]
      · simp [List.replicate_succ]
      · intro b hb
        have : b ≠ z := by rintro rfl; exact h (by simpa using hb)
        simp [this]
  apply List.reverse_injective
  rw [← aux hu i hi a, e, ← aux hv j hj [], List.append_nil]

omit [DecidableEq α] in
lemma between_normal (hv : z ∉ v) {j} {l : List α} (h : z ∈ l)
    (hl : l.Sublist (normal z v j)) :
    ∃ w, w.Sublist v ∧ ∃ i > 0, l = normal z w i := by
  obtain ⟨a,b,rfl,ha,hb⟩ := List.sublist_append_iff.mp hl
  obtain ⟨i,-,rfl⟩ := List.sublist_replicate_iff.mp hb
  refine ⟨a.reverse, by simpa using ha.reverse, i, ?_, by simp [normal]⟩
  by_contra! hn
  have hz : z ∈ a := by simpa [Nat.eq_zero_of_le_zero hn] using h
  exact hv (by simpa using ha.subset hz)

omit [DecidableEq α] in
lemma head_ne (hu : z ∉ u) : u.head? ≠ some z := by
  rintro h
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp h
  exact hu List.mem_cons_self

end Normal

namespace Net

variable {p : α ↪ ℂ} (n : Net p N) (o : Op)

/-- Edge coefficient in the reduced depth graph (reversed states). -/
def edge (x y : Port) (z : α) (v u : List α) : ℂ :=
  if v = u then n.D o (headPort p x u) y 1 (List.replicate o.wt z)
  else n.D o x (port (p z)) (W u.reverse)
    (normal z v (u.length + o.wt - v.length))

@[simp] lemma edge_diag (x y z u) :
    n.edge o x y z u u =
      n.D o (headPort p x u) y 1 (List.replicate o.wt z) := ite_eq_left rfl

variable (x y : Port) {z : α}

lemma edge_length {v u} (h : n.edge o x y z v u ≠ 0) : v.length ≤ u.length + o.wt := by
  rw [edge] at h
  split at h
  · subst v; omega
  · have eq := WFrame.D_W_length _ h
    simp only [normal_length, List.length_reverse] at eq
    omega

lemma edge_sublist {v u} (hu : z ∉ u) (h : n.edge o x y z v u ≠ 0) : u.Sublist v := by
  rw [edge] at h
  split at h
  · subst v; simp
  · have h1 := n.sublist o _ _ _ _ h
    rw [normal] at h1
    have h2 : u.reverse.Sublist v.reverse := h1.of_sublist_append_left (by
      intro a ha ha'
      have e := (List.mem_replicate.mp ha').2
      exact hu (by simpa [e] using ha))
    simpa using h2.reverse

/-- Per-edge coefficient from the normal column/row computation. -/
lemma D_normal {v u} (hu : z ∉ u) (hv : z ∉ v)
    {i j : ℕ} (hi : i > 0) (hj : j > 0)
    (hlen : v.length + j = u.length + i + o.wt) (hle : v.length + j ≤ N) :
    n.D o x y (W (normal z u i)) (normal z v j) = n.edge o x y z v u := by
  rcases lt_or_ge j i with hlt | hge
  · have he : n.edge o x y z v u = 0 := by
      by_contra hh
      have := n.edge_length _ _ _ hh
      omega
    rw [he]
    by_contra hh
    have := (n.sublist _ _ _ _ _ hh).count_le z
    rw [normal_count hu, normal_count hv] at this
    omega
  let t := port (p z)
  have decomp :
      n.D o x y (W (normal z u i)) =
        n.D o x t (W u.reverse) * W (List.replicate i z) +
        W (normal z u i) * n.D o t y 1 := by
    have e := n.concat o x t y (normal z u i) []
    rwa [List.append_nil, W_nil, mul_one, normal,
      n.concat o x t t, n.replicate_self o t z rfl, mul_zero, add_zero] at e
  rw [decomp, Series.add_apply]
  have split : normal z v j = normal z v (j-i) ++ List.replicate i z := by
    rw [normal, normal, List.append_assoc, ← List.replicate_add, Nat.sub_add_cancel hge]
  rw [split, mul_W_coeff _ (by rw [← split]; simpa), ← split]
  by_cases he : v = u
  · subst v
    have ji : j-i = o.wt := by omega
    have split' : normal z u j = normal z u i ++ List.replicate o.wt z := by
      rw [normal, normal, List.append_assoc, ← List.replicate_add,
        show i + o.wt = j by omega]
    rw [split', W_mul_coeff _ (by rw [← split']; simpa), edge_diag, ji, normal]
    rw [n.hit o x t rfl (by simp; omega) z (by simp [List.getLast?_replicate, o.wt_pos.ne']) (head_ne hu), ite_eq_left rfl]
    rw [n.cocycle o (headPort p x u) t y, Series.add_apply]
  · have hz : (W (normal z u i) * n.D o t y 1 : TWords ℂ α N) (normal z v j) = 0 := by
      by_contra hh
      obtain ⟨b,-,e⟩ := W_mul_ne hh
      exact he (normal_state_eq hu hv hi hj e).symm
    rw [hz, add_zero, edge, ite_eq_right he, show u.length + o.wt - v.length = j-i by omega]

def cross (z b : α) (v : List α) : ℂ :=
  n.D o (headPort p x v) (port (p z)) 1 (b :: List.replicate (o.wt - 1) z)

lemma edge_succ (b : α) {v u} (he : u.length = v.length) (hu : z ∉ u)
    (hs : o.wt = 1 → u.head? ≠ some b) (hle : v.length + o.wt ≤ N) :
    n.edge o x y z (b :: v) u = if u = v then n.cross o x z b v else 0 := by
  have pos := o.wt_pos
  rw [edge, ite_eq_right (show b :: v ≠ u by rintro rfl; simp at he),
      List.length_cons, show u.length + o.wt - (v.length + 1) = o.wt - 1 by omega, normal,
      List.reverse_cons, List.append_assoc]
  have ex : ∃ c,
      (b :: List.replicate (o.wt - 1) z).getLast? = some c ∧ u.head? ≠ some c := by
    by_cases h : o.wt = 1
    · exact ⟨b, by simp [h], hs h⟩
    · refine ⟨z, ?_, head_ne hu⟩
      rw [← List.singleton_append, List.getLast?_append,
        List.getLast?_replicate, ite_eq_right (by omega)]
      rfl
  obtain ⟨c,hc,hne⟩ := ex
  rw [List.singleton_append, n.hit o x _ he (by simp; omega) _ hc hne]
  split
  · subst u; rfl
  · rfl

end Net

end OAI.NumberTheory.Transcendence.MixedTate.PathSpan
