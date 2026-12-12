module

public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic
public import Mathlib.RingTheory.Derivation.Lie

/-!
# The logarithmic connection on moments

The space `jet d y z i` spans the covariant derivatives of the evaluation column
`evalVec z` through order `i`. The horizontal section corresponds to the moments of `log
y`. This is the dual formulation of jets on the sheet group in the Schanuel manuscript.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound

open PolyAction

variable {ι K : Type*} {d : ℕ}

/-- Lower the index in coordinate i, if possible. -/
def lower (m : Mon ι d) (i : ι) : Mon ι d :=
  ⟨m.val - Finsupp.single i 1, (Finsupp.degree_mono tsub_le_self).trans m.le⟩

lemma lower_val (m : Mon ι d) (i : ι) : (lower m i).val = m.val - Finsupp.single i 1 := rfl

section Lift
variable [CommRing K] [Fintype ι]

/-- Lie algebra action of infinitesimal translation. -/
def raise (a : ι → K) (v : Mon ι d → K) (m : Mon ι d) : K :=
  ∑ i, a i * (m.val i * v (lower m i))

def raiseL : (ι → K) →ₗ[K] (Mon ι d → K) →ₗ[K] (Mon ι d → K) where
  toFun a := {
    toFun := raise a
    map_add' := by intros; ext; simp [raise, mul_add, Finset.sum_add_distrib]
    map_smul' := by intros; ext; simp [raise, Finset.mul_sum, mul_left_comm] }
  map_add' := by intros; ext; simp [raise, add_mul, Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [raise, Finset.mul_sum, mul_assoc]

theorem raiseL_apply (a : ι → K) (v : Mon ι d → K) (m : Mon ι d) :
    raiseL a v m = ∑ i, a i * (m.val i * v (lower m i)) := rfl

theorem raiseL_comm (a b : ι → K) (v : Mon ι d → K) :
    raiseL a (raiseL b v) = raiseL b (raiseL a v) := by
  ext m
  simp only [raiseL_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases he : i = j
  · subst i; ac_rfl
  rw [show lower (lower m j) i = lower (lower m i) j from Mon.ext tsub_right_comm]
  simp [lower_val, Finsupp.single_eq_of_ne he, Finsupp.single_eq_of_ne (Ne.symm he)]
  ring

theorem deriv_raiseL {R : Type*} [CommRing R] [Algebra R K] (D : Derivation R K K)
    (a : ι → K) (v : Mon ι d → K) :
    D ∘ raiseL a v = raiseL (D ∘ a) v + raiseL a (D ∘ v) := by
  ext m
  simp [raiseL_apply, Derivation.leibniz, Derivation.map_natCast,
    Finset.sum_add_distrib, mul_comm, add_comm]

end Lift

variable [Field K] [Algebra ℚ K]

/-- Logarithmic derivatives. -/
def dlog (y : ι → K) : Derivation ℚ K K →ₗ[K] (ι → K) where
  toFun D i := D (y i) / y i
  map_add' _ _ := by ext; simp [add_div]
  map_smul' _ _ := by ext; simp [mul_div_assoc]

lemma dlog_comm {D E : Derivation ℚ K K} (h : Function.Commute D E) (y : ι → K) :
    D ∘ dlog y E = E ∘ dlog y D := by
  ext
  simp [dlog, Derivation.leibniz_div, h _, mul_comm]

variable [Fintype ι]

/-- Logarithmic connection on moments. -/
def nabla (D : Derivation ℚ K K) (y : ι → K) (v : Mon ι d → K) : Mon ι d → K :=
  D ∘ v - raiseL (dlog y D) v

variable (D : Derivation ℚ K K) (y : ι → K)

lemma nabla_apply (v : Mon ι d → K) (m : Mon ι d) :
    nabla D y v m = D (v m) - ∑ i, D (y i) / y i * (m.val i * v (lower m i)) := rfl

lemma nabla_add (v w : Mon ι d → K) : nabla D y (v + w) = nabla D y v + nabla D y w := by
  ext; simp [nabla]; abel

lemma nabla_smul (c : K) (v : Mon ι d → K) :
    nabla D y (c • v) = D c • v + c • nabla D y v := by
  ext; simp [nabla, Derivation.leibniz]; ring

def nablaL (v : Mon ι d → K) : Derivation ℚ K K →ₗ[K] (Mon ι d → K) where
  toFun δ := nabla δ y v
  map_add' _ _ := by ext; simp [nabla]; abel
  map_smul' _ _ := by ext; simp [nabla, mul_sub]

def move : Module.End ℚ (Mon ι d → K) where
  toFun := nabla D y
  map_add' := nabla_add D y
  map_smul' q v := by
    rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul K q v, nabla_smul,
      Derivation.map_algebraMap, zero_smul, zero_add, IsScalarTower.algebraMap_smul]

variable {D}

lemma nabla_comm {E : Derivation ℚ K K} (h : Function.Commute D E) :
    Commute (move (d := d) D y) (move E y) := by
  apply LinearMap.ext
  intro v
  change nabla D y (nabla E y v) = nabla E y (nabla D y v)
  have sub (δ : Derivation ℚ K K) (a b : Mon ι d → K) : δ ∘ (a - b) = δ ∘ a - δ ∘ b :=
    funext fun i => map_sub δ (a i) _
  have h₁ : D ∘ (E ∘ v) = E ∘ (D ∘ v) := funext fun _ => h _
  simp only [nabla, map_sub, sub, deriv_raiseL]
  rw [h₁, dlog_comm h, raiseL_comm (dlog y D)]
  abel

/-- Span the order-`i` jet of the evaluation column. -/
def jet (d : ℕ) (y z : ι → K) : ℕ → Submodule K (Mon ι d → K)
  | 0 => Submodule.span K {evalVec d z}
  | n + 1 => jet d y z n ⊔ Submodule.span K
      (⋃ δ, nabla δ y '' (jet d y z n : Set _))

variable {y} {z : ι → K} {n : ℕ}

lemma jet_mono : Monotone (jet d y z) := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [jet.eq_2]
  exact le_sup_left

lemma evalVec_mem_jet : evalVec d z ∈ jet d y z n := by
  apply jet_mono (Nat.zero_le n)
  rw [jet]
  exact Submodule.subset_span rfl

lemma nabla_mem_jet {v} (hv : v ∈ jet d y z n) : nabla D y v ∈ jet d y z (n+1) := by
  rw [jet]
  exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_iUnion.mpr ⟨D, v, hv, rfl⟩))

lemma jet_le (S : ℕ → Submodule K (Mon ι d → K)) (mono : Monotone S)
    (h₀ : evalVec d z ∈ S 0) (step : ∀ i δ v, v ∈ S i → nabla δ y v ∈ S (i+1)) :
    jet d y z n ≤ S n := by
  induction n with
  | zero => simpa [jet] using h₀
  | succ i ih =>
    rw [jet]
    refine sup_le (ih.trans (mono (Nat.le_succ _))) (Submodule.span_le.mpr ?_)
    rintro _ hv
    obtain ⟨δ, v, hs, rfl⟩ := Set.mem_iUnion.mp hv
    exact step i δ v (ih hs)

lemma nabla_zero : nabla D y (0 : Mon ι d → K) = 0 := map_zero (move D y)

lemma nabla_mem_of_mem_span {s : Set (Mon ι d → K)} {L : Submodule K (Mon ι d → K)}
    (h₀ : Submodule.span K s ≤ L) (h : ∀ a ∈ s, nabla D y a ∈ L)
    {v} (hv : v ∈ Submodule.span K s) : nabla D y v ∈ L := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [nabla_zero]; exact zero_mem _
  | add _ _ _ _ a b => rw [nabla_add]; exact add_mem a b
  | smul _ _ hx a => rw [nabla_smul]; exact add_mem (L.smul_mem _ (h₀ hx)) (L.smul_mem _ a)

/-! ### Dimension bound by ordered derivatives -/

variable {I : Type*}

open scoped IsMulCommutative in
private lemma existsOp {M : Type*} [Monoid M] (f : I → M)
    (h : ∀ i j, Commute (f i) (f j)) :
    ∃ g : (I →₀ ℕ) → M, g 0 = 1 ∧ ∀ i a, g (Finsupp.single i 1 + a) = f i * g a := by
  let := Submonoid.isMulCommutative_closure M (s := Set.range f)
    (by rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _; exact h i j)
  let F (i : I) : Submonoid.closure (Set.range f) :=
    ⟨f i, Submonoid.subset_closure (Set.mem_range_self _)⟩
  refine ⟨fun a => (a.prod fun i n => F i ^ n).val, by simp, fun i a => ?_⟩
  dsimp only
  rw [Finsupp.prod_add_index', Finsupp.prod_single_index] <;> simp [F, pow_add]

lemma jet_cover (f : I → Derivation ℚ K K) (comm : ∀ i j, Function.Commute (f i) (f j))
    (span : Submodule.span K (Set.range f) = ⊤) :
    ∃ b : Mon I n → Mon ι d → K, jet d y z n ≤ Submodule.span K (Set.range b) := by
  obtain ⟨g, g0, hg⟩ := existsOp (fun i => move (d := d) (f i) y)
    (fun i j => nabla_comm y (comm i j))
  let b {n} (a : Mon I n) := g a.val (evalVec d z)
  let S (n) := Submodule.span K (Set.range (@b n))
  have mono : Monotone S := by
    intro m n le
    refine Submodule.span_mono ?_
    rintro _ ⟨a,rfl⟩
    exact ⟨⟨a.val,a.le.trans le⟩,rfl⟩
  refine ⟨b, jet_le S mono (Submodule.subset_span ⟨0, by simp [b, g0]⟩) ?_⟩
  intro m δ v hv
  apply nabla_mem_of_mem_span (mono (Nat.le_succ m)) _ hv
  rintro _ ⟨a,rfl⟩
  suffices Submodule.span K (Set.range f) ≤ (S (m+1)).comap (nablaL y (b a)) from
    this (x := δ) (span.symm ▸ trivial)
  rw [Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  refine Submodule.subset_span ⟨⟨Finsupp.single i 1 + a.val, ?_⟩, ?_⟩
  · simpa [Nat.add_comm] using Nat.succ_le_succ a.le
  · dsimp only [b]; rw [hg]; rfl

end OAI.NumberTheory.Transcendence.Schanuel.JetBound
