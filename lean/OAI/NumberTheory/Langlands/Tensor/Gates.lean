module

public import OAI.NumberTheory.Langlands.Tensor.Modular
public import OAI.NumberTheory.Langlands.Tensor.Rect

/-!
# Local gates

A convenient way to write restriction witnesses on formats of our choice,
using local gate arrays. We also use the same type of witnesses when output
format is sparse (then only the designated coordinates are calculated, so
a witness doesn't necessarily give a restriction).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X α β γ K L : Type}

def Format.encode (A : Format X α) : α → ∀ x, A.Key x := A.code id

theorem Format.encodes_encode [Finite X] (A : Format X α) :
    A.Encodes (.legs id) A.encode := A.encodes_code

theorem Format.IsFull.code_onto [Nonempty X] {A : Format X α} (h : A.IsFull) :
    Function.Surjective (A.encode) := by
  intro i
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨a, _⟩ := A.surjective_key x (i x)
  have : Nonempty α := ⟨a⟩
  exact h.surjective_code id Function.injective_id i

namespace Gates

variable {A : Format X α} {B : Format X β} {C : Format X γ}

@[ext]
theorem ext {g h : Gates A B K} (he : ∀ x b a, g x b a = h x b a) : g = h := by
  cases g; cases h
  congr
  exact funext fun x => funext fun b => funext fun a => he x b a

/-- Apply a function locally to all entries. -/
def transform (g : Gates A B K) (f : X → K → L) : Gates A B L where
  val x b a := f x (g x b a)
  respects _ _ _ _ _ h k := congrArg _ (g.respects h k)

@[simp]
theorem transform_val (g : Gates A B K) (f : X → K → L) (x b a) :
    g.transform f x b a = f x (g x b a) := rfl

def matrix (g : Gates A B K) (x : X) : Matrix (B.Key x) (A.Key x) K :=
  Matrix.of fun j i =>
    g x ((B.surjective_key x j).choose) ((A.surjective_key x i).choose)

theorem matrix_key (g : Gates A B K) (x b a) :
    g.matrix x (B.key x b) (A.key x a) = g x b a :=
  g.respects
    ((B.key_eq ..).mp (B.surjective_key x _).choose_spec)
    ((A.key_eq ..).mp (A.surjective_key x _).choose_spec)

def ofMatrix (M : ∀ x, Matrix (B.Key x) (A.Key x) K) : Gates A B K where
  val x b a := M x (B.key x b) (A.key x a)
  respects _ _ _ _ _ h k := by rw [(B.key_eq ..).mpr h, (A.key_eq ..).mpr k]

@[simp]
theorem ofMatrix_matrix (g : Gates A B K) : ofMatrix g.matrix = g :=
  ext g.matrix_key

theorem ofMatrix_val (M : ∀ x, Matrix (B.Key x) (A.Key x) K) (x b a) :
    ofMatrix M x b a = M x (B.key x b) (A.key x a) := rfl

section Matrix
variable [Field K] [Finite X] [Finite α]

theorem apply_ofMatrix (M : ∀ x, Matrix (B.Key x) (A.Key x) K) (t : α → K) (b : β) :
    (ofMatrix M).apply t b = legMap M (pad (A.encode) t) (B.encode b) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite (∀ x, A.Key x)
  have hi := A.encodes_encode.injective
  rw [apply, legMap, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine Fintype.sum_of_injective _ hi _ _ (fun i h => ?_) (fun a => ?_)
  · rw [pad_zero _ h, mul_zero]
  · rw [pad_apply hi]; rfl

theorem apply_eq (g : Gates A B K) (t : α → K) (b : β) :
    g.apply t b = legMap g.matrix (pad (A.encode) t) (B.encode b) := by
  rw [← apply_ofMatrix, ofMatrix_matrix]

theorem pad_apply_eq [Nonempty X] (g : Gates A B K) (hB : B.IsFull) (t : α → K) :
    pad (B.encode) (g.apply t) = legMap g.matrix (pad (A.encode) t) := by
  funext i
  obtain ⟨b, rfl⟩ := hB.code_onto i
  rw [pad_apply B.encodes_encode.injective, apply_eq]

variable [Finite β]

theorem restricts [Nonempty X] (g : Gates A B K) (hB : B.IsFull) (t : α → K) :
    Test.Restricts .trivial (Test.mk A t) (Test.mk B (g.apply t)) := by
  rw [A.encodes_encode.mk t, B.encodes_encode.mk (g.apply t), pad_apply_eq g hB,
    Test.restricts_legs_iff]
  exact ⟨_, fun _ => Tariff.op_trivial_le _, rfl⟩

theorem _root_.OAI.NumberTheory.Langlands.Tensor.Test.Restricts.gates {t : α → K} {u : β → K}
    (h : Test.Restricts .trivial (Test.mk A t) (Test.mk B u)) :
    ∃ g : Gates A B K, g.apply t = u := by
  rw [A.encodes_encode.mk t, B.encodes_encode.mk u, Test.restricts_legs_iff] at h
  obtain ⟨M, _, he⟩ := h
  refine ⟨ofMatrix M, ?_⟩
  funext b
  rw [apply_ofMatrix, he, pad_apply B.encodes_encode.injective]

theorem apply_comp [Nonempty X] [∀ x, Fintype (B.Key x)]
    (g : Gates B C K) (h : Gates A B K) (hB : B.IsFull) (t : α → K) :
    (ofMatrix fun x => g.matrix x * h.matrix x).apply t = g.apply (h.apply t) := by
  funext c
  rw [apply_ofMatrix, legMap_mul, apply_eq g, pad_apply_eq h hB]

end Matrix

variable [Field K]

section Linear
variable [Finite α]

def lin (g : Gates A B K) : (α → K) →ₗ[K] (β → K) where
  toFun := g.apply
  map_add' t u := by
    funext b
    let := Fintype.ofFinite α
    simp [apply, finsum_eq_sum_of_fintype, mul_add, Finset.sum_add_distrib]
  map_smul' c t := by
    funext b
    let := Fintype.ofFinite α
    simp [apply, finsum_eq_sum_of_fintype, Finset.mul_sum, mul_left_comm]

theorem apply_smul (g : Gates A B K) (c : K) (t : α → K) :
    g.apply (c • t) = c • g.apply t := g.lin.map_smul _ _

theorem apply_sub (g : Gates A B K) (t u : α → K) :
    g.apply (t-u) = g.apply t - g.apply u := map_sub g.lin t u

theorem apply_sum {ι : Type} [Fintype ι] (g : Gates A B K) (t : ι → α → K) :
    g.apply (∑ i, t i) = ∑ i, g.apply (t i) :=
  map_sum g.lin t _

end Linear

/-- Scaling at each site. -/
def times (g : Gates A B K) (c : X → K) : Gates A B K :=
  g.transform fun x z => c x * z

theorem times_val (g : Gates A B K) (c : X → K) (x b a) :
    g.times c x b a = c x * g x b a := rfl

theorem times_apply [Finite X] [Finite α] (g : Gates A B K) (c : X → K)
    (t : α → K) :
    (g.times c).apply t = (∏ᶠ x, c x) • g.apply t := by
  funext b
  let := Fintype.ofFinite α
  let := Fintype.ofFinite X
  simp [apply, coeff, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype,
    Finset.prod_mul_distrib, times_val, mul_assoc, Finset.mul_sum]

open Classical in
/-- Scale at one arbitrary site. -/
def scale [Nonempty X] (g : Gates A B K) (c : K) : Gates A B K :=
  g.times (fun x => if x = Classical.ofNonempty then c else 1)

theorem scale_apply [Finite X] [Nonempty X] [Finite α] (g : Gates A B K) (c : K)
    (t : α → K) :
    (g.scale c).apply t = c • g.apply t := by
  let := Fintype.ofFinite X
  rw [scale, times_apply, finprod_eq_prod_of_fintype]
  classical
  simp

def mix {ι : Type} (h : ι → Gates A B K) (d : X → ι) : Gates A B K where
  val x := h (d x) x
  respects _ _ _ _ _ p q := (h _).respects p q

omit [Field K] in
theorem mix_val {ι : Type} (h : ι → Gates A B K) (d : X → ι) (x b a) :
    mix h d x b a = h (d x) x b a := rfl

/-- Expand into digits at each site and distribute. -/
theorem expand [Fintype X] [DecidableEq X] [Finite α] {ι : Type} [Fintype ι]
    (g : Gates A B K) (h : ι → Gates A B K) (w : ι → K)
    (step : ∀ x b a, g x b a = ∑ i, w i * h i x b a)
    (t : α → K) :
    g.apply t = ∑ d, (∏ x, w (d x)) • (mix h d).apply t := by
  let := Fintype.ofFinite α
  funext b
  simp only [apply, coeff, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, step, Fintype.prod_sum,
    Finset.prod_mul_distrib, mix_val, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

variable {δ : Type} {D : Format X δ}

def prod (g : Gates A B K) (h : Gates C D K) :
    Gates (A.prod C) (B.prod D) K where
  val x b a := g x b.1 a.1 * h x b.2 a.2
  respects _ _ _ _ _ p q := by rw [g.respects p.1 q.1, h.respects p.2 q.2]

theorem prod_val (g : Gates A B K) (h : Gates C D K) (x b a) :
    g.prod h x b a = g x b.1 a.1 * h x b.2 a.2 := rfl

theorem prod_apply [Finite X] [Finite α] [Finite γ] (g : Gates A B K) (h : Gates C D K)
    (t : α → K) (u : γ → K) :
    (g.prod h).apply (outer t u) = outer (g.apply t) (h.apply u) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite α
  let := Fintype.ofFinite γ
  funext b
  simp only [apply, coeff, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype,
    Fintype.sum_prod_type, prod_val, Finset.prod_mul_distrib, outer]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_mul_mul_comm ..

def power (g : Gates A B K) (n : ℕ) :
    Gates (A.pow n) (B.pow n) K where
  val x b a := ∏ i, g x (b i) (a i)
  respects _ _ _ _ _ p q :=
    Finset.prod_congr rfl fun _ _ => g.respects (p _) (q _)

theorem power_val (g : Gates A B K) (n : ℕ) (x b a) :
    g.power n x b a = ∏ i, g x (b i) (a i) := rfl

theorem power_apply [Finite X] [Finite α] (g : Gates A B K) (n : ℕ) (t : α → K) :
    (g.power n).apply (tpow t n) = tpow (g.apply t) n := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite α
  funext b
  simp only [apply, coeff, finsum_eq_sum_of_fintype, tpow, tpi, finprod_eq_prod_of_fintype,
    Fintype.prod_sum, Finset.prod_mul_distrib, power_val]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.prod_comm]

end Gates
end OAI.NumberTheory.Langlands.Tensor
