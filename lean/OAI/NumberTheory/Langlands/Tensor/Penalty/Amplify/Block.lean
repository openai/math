module

public import OAI.NumberTheory.Langlands.Tensor.Penalty.API
public import OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify.Packing
public import OAI.NumberTheory.Langlands.Tensor.Subbox

/-!
# Homogeneous block rates and superadditivity
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify

open Finset Filter Topology

/-- Variables for taking a power and total degrees on each input. -/
structure Block (I : Type) where
  W : Type
  [fin : Fintype W]
  [ne : Nonempty W]
  d : I → ℕ

attribute [instance] Block.fin Block.ne

namespace Block
variable {I X K : Type}

instance : Nonempty (Block I) := ⟨⟨Unit,fun _ => 0⟩⟩

def size (b : Block I) := Fintype.card b.W

lemma pos (b : Block I) : 0 < b.size := Fintype.card_pos

lemma real_pos (b : Block I) : 0 < (b.size : ℝ) := by exact_mod_cast b.pos

def density (b : Block I) (i : I) : ℝ := b.d i / b.size

lemma density_nn (b : Block I) (i : I) : 0 ≤ b.density i := by unfold density; positivity

def join (b c : Block I) : Block I := ⟨b.W ⊕ c.W, b.d + c.d⟩

variable [Field K] [Fintype I]

def linear (b : Block I) (A : ℝ) (s : I → ℝ) : ℝ := ∑ i, (A+s i)*b.d i

abbrev Idx (b : Block I) := Index b.W b.d

def raw (b : Block I) (p : Price X K) (x : X) (y : I → X) : ℝ :=
  (p.eval (fmt (W := b.W) (d := b.d) x y) mulK).unbotD 0

/-- Per-variable price, including linear fees. -/
def rate (b : Block I) (p : Price X K) (x : X) (y : I → X) (A : ℝ) (s : I → ℝ) : ℝ :=
  (b.raw p x y + b.linear A s) / b.size

lemma rate_add (b : Block I) (p : Price X K) (x : X) (y : I → X) (A : ℝ) (s v : I → ℝ) :
    b.rate p x y A (s+v) = b.rate p x y A s + ∑ i, b.density i * v i := by
  simp only [rate,linear,Pi.add_apply,density,← add_assoc,add_mul,sum_add_distrib,
    div_mul_eq_mul_div]
  simp_rw [mul_comm _ (v _)]
  rw [add_div]
  simp only [div_eq_mul_inv,sum_mul]

lemma mulK_ne (b : Block I) : (mulK : b.Idx → K) ≠ 0 := by
  let a : Args b.W b.d := Classical.ofNonempty
  let r : Mon b.W (∑ i, b.d i) :=
    ⟨∑ i, (a i).val, by simp_rw [Finset.sum_apply]; rw [sum_comm]; simp_rw [Mon.property]⟩
  intro h
  simpa [mulK,r] using congrFun h (r,a)

variable {p : Price X K} {τ : Tariff K}

lemma coe_raw (b : Block I) (hp : p.Law τ) (x : X) (y : I → X) :
    ↑(b.raw p x y) = p.eval (fmt (W := b.W) (d := b.d) x y) mulK := by
  unfold raw
  cases h : p.eval (fmt (W := b.W) (d := b.d) x y) mulK
  · exact (b.mulK_ne (hp.bot_iff.mp h)).elim
  · rfl

section
variable {W W' : Type} [Fintype W] [Fintype W'] {d e m : ℕ}

/-- Juxtapose exponent vectors. -/
def append (h : d+e=m) (a : Mon W d × Mon W' e) : Mon (W ⊕ W') m :=
  ⟨Sum.elim a.1.val a.2.val, by simp [Mon.property,h]⟩

lemma append_inj (h : d+e=m) :
    Function.Injective (append (W := W) (W' := W') h) := by
  intro _ _ e
  exact Prod.ext (Mon.ext (funext fun j => congrArg (fun z => Mon.val z (Sum.inl j)) e))
    (Mon.ext (funext fun j => congrArg (fun z => Mon.val z (Sum.inr j)) e))

end

variable {b c : Block I}

def appendIdx : b.Idx × c.Idx → (b.join c).Idx :=
  fun z => (append (by simp [join,sum_add_distrib]) (z.1.1,z.2.1),
    fun i => append rfl (z.1.2 i,z.2.2 i))

private lemma zip_subbox (x : X) (y : I → X) :
    ((fmt x y).prod (fmt x y)).Subbox ((Format.single x).prod
      (Format.pi fun i => Format.single (y i)))
      (fun z : b.Idx × c.Idx => ((z.1.1,z.2.1),fun i => (z.1.2 i,z.2.2 i))) := by
  constructor
  · simp [fmt,forall_and,and_assoc,and_left_comm]
  · exact fun z _ => ⟨((z.1.1,fun i => (z.2 i).1),(z.1.2,fun i => (z.2 i).2)),rfl⟩

lemma append_subbox (x : X) (y : I → X) :
    ((fmt x y).prod (fmt x y)).Subbox (fmt x y) (appendIdx (b := b) (c := c)) :=
  (zip_subbox x y).trans (.prod (.single _ (append_inj (by simp [join,sum_add_distrib])))
    (.pi fun _ => .single _ (append_inj rfl)))

lemma append_mul (z : b.Idx × c.Idx) :
    (mulK (appendIdx z) : K) = mulK z.1 * mulK z.2 := by
  unfold mulK
  simp only [funext_iff, Finset.sum_apply]
  simp [appendIdx,append,join]
  split_ifs <;> simp_all

omit [Fintype I] in
lemma eval_subbox [ScoreAPI] (hp : p.Law τ) {α β : Type} [Finite α] [Finite β]
    {A : Format X α} {B : Format X β} {f} (h : A.Subbox B f)
    {t : α → K} {u : β → K} (e : ∀ i, u (f i) = t i) :
    p.eval A t ≤ p.eval B u := by
  simpa [hp.score.const] using hp.score.subbox_le (σ := fun _ => 0) h e (.const 0) (fun _ => rfl)

lemma raw_add [ScoreAPI] (hp : p.Law τ) (b c : Block I) (x : X) (y : I → X) :
    b.raw p x y + c.raw p x y ≤ (b.join c).raw p x y := by
  rw [← WithBot.coe_le_coe,WithBot.coe_add,coe_raw _ hp,coe_raw _ hp,coe_raw _ hp,← hp.prod]
  exact eval_subbox hp (append_subbox x y) append_mul

theorem packs [ScoreAPI] (hp : p.Law τ) (x : X) (y : I → X) (A : ℝ) (s : I → ℝ) :
    Packs size fun b => (b.rate p x y A s, b.density) where
  pos := pos
  nn b := density_nn b
  mix b c := by
    refine ⟨b.join c,Fintype.card_sum, ?_, fun i => ?_⟩
    · simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,rate,
        mul_div_cancel₀ _ (real_pos _).ne']
      rw [add_add_add_comm]
      exact add_le_add (raw_add hp b c x y) (by simp [linear,join,mul_add,sum_add_distrib])
    · simp only [Prod.snd_add,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,density,smul_eq_mul,
        mul_div_cancel₀ _ (real_pos _).ne']
      simp [join]

end Block
end OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify
