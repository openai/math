module

public import OAI.NumberTheory.Transcendence.TensorRate.Copy.Interpolation
public import OAI.NumberTheory.Transcendence.TensorRate.Copy.Packing

/-!
# Costs via movement certificates

Includes code moved/generalized from Fleet.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate.Copy.Interpolation

open Tensor OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Classical

variable {E K X J Ω : Type} [RCLike K] [Fintype X] [Fintype J] [Fintype Ω]

lemma expand {Y : Type} (f : J → Y → X → ℤ) (sel : J → Ω) (v : Ω → X → K) :
    mix (stack f sel) v = ∑ j, act (f j) (v (sel j)) := by
  funext y
  simp only [mix, finsum_eq_sum_of_fintype, stack, Int.cast_sum, Finset.sum_mul,
    Finset.sum_apply, act]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]

namespace KernelBounds

variable {s : Finset E} {cap : ℕ} {err : ℝ} {μ : Ω → ℝ}
  {L : Layout E X} {src : Ω → Layout E X}
  {r : Bundle E} {f : J → X × r.Index → X → ℤ}
  {w : J → Ω → Bundle E} (b : KernelBounds s cap err μ L src r f w)
include b

lemma stock (sel : J → Ω) (y) : mass (stack f sel y) ≤ 2 ^ cap := by
  apply le_trans _ (b.bound y)
  simp only [mass,finsum_eq_sum_of_fintype,stack]
  refine (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => norm_sum_le ..).trans ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm]
  simp [apply_ite norm]

lemma identity (sel : J → Ω) (v : X → K) :
    mix (stack f sel) (fun _ => v) = tmul v (r.Y K) := by
  rw [expand]
  funext y
  simp only [act, Finset.sum_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← Int.cast_sum, b.unity]
  simp [tmul, Bundle.Y_apply, mul_comm]

lemma select (hm : ∀ e, 0 ≤ μ e) (h₁ : ∑ e, μ e = 1) (c : Ω → ℝ) (j : J) :
    ∃ e, W s * bits J + c e + (w j e).charge W ≤
      (∑ d, μ d * c d) + err + r.charge W := by
  have : Nonempty Ω := by by_contra!; simp at h₁
  let score (e) := W s * bits J + c e + (w j e).charge W
  obtain ⟨e,-,h⟩ := Finset.exists_min_image _ score Finset.univ_nonempty
  refine ⟨e, ?_⟩
  calc
    _ = ∑ d, μ d * score e := by rw [← Finset.sum_mul,h₁,one_mul]
    _ ≤ ∑ d, μ d * score d := Finset.sum_le_sum fun d hd =>
      mul_le_mul_of_nonneg_left (h d hd) (hm d)
    _ ≤ _ := by
      simp only [score,mul_add,Finset.sum_add_distrib, ← Finset.sum_mul,h₁]
      linarith only [b.average j]

variable [BorelSpace E]

lemma fee {p : Price K E} (hp : Test s p)
    (j : J) (e : Ω) {x : X → K} {c : ℝ} (h : Fits p (tensorObj (src e) x) c) :
    Fits p (tensorObj (L.prod r.layout) (act (f j) x)) ((w j e).charge W + c) := by
  obtain ⟨hw,-,g⟩ := b.supply j e
  have h₀ : Fits p (tensorObj (w j e).layout ((w j e).Y K)) ((w j e).charge W) :=
    fun _ => hp.ideal hw
  have res := g.hom (Int.castRingHom K)
  have cast : (fun x => Int.castRingHom K ((w j e).Y ℤ x)) = (w j e).Y K := by
    funext
    simp [Bundle.Y_apply]
  rw [cast] at res
  let M := (L.prod r.layout).prod (src e)
  let t (v : (X × r.Index) × X) := (f j v.1 v.2 : K)
  have affineBudget : Fits p (tensorObj M t) _ := h₀.res res
  refine (affineBudget.mul h).res ?_
  rw [← tensorObj_prod]
  refine res_sum (N := src e) (f := fun v => (v,v.2)) ?_ (fun _ => rfl)
  exact fun _ _ _ hv => ⟨hv,hv.2⟩

variable (K)

public lemma receipt (hm : ∀ e, 0 ≤ μ e) (h₁ : ∑ e, μ e = 1)
    (hL : L.supp ⊆ s) :
    KernelCost K s cap err μ L src r f w where
  toKernelBounds := b
  stack_mass := b.stock
  identity := b.identity
  expand := expand f
  choose c := by
    choose sel hs using b.select hm h₁ c
    refine ⟨sel,hs,fun p hp x u hx => ?_⟩
    have supp := (Layout.supp_prod ..).trans (Set.union_subset hL b.returned.1.supp)
    have term (j) : Fits p (tensorObj (L.prod r.layout) (act (f j) (x (sel j))))
        ((∑ e, μ e * c e) + u + err + r.charge W - W s * bits J) :=
      (b.fee hp j _ (hx _)).mono (by linarith only [hs j])
    rw [expand]
    refine (Fits.sum term supp).mono ?_
    rw [sub_add, sub_le_self_iff, sub_nonneg]
    exact mul_le_mul_of_nonneg_right (Test.fee hp (by rfl)) (bits_nonneg _)

end KernelBounds

namespace MaskBounds

variable {s a : Finset E} {y : E} {cap err : ℝ}
  {j : X → J} {r : Bundle E} {q : Lookup a J r} {D : Type}
  (b : MaskBounds K s a y cap err j r q D)
include b

lemma size (g : a → X → J) :
    bits {v // mask q g v = true} ≤ 2 * bits X + bits r.Index := by
  let V := {v // mask q g v = true}
  cases isEmpty_or_nonempty V with
  | inl h =>
    rw [bits_subsingleton]
    exact add_nonneg (mul_nonneg (by norm_num) (bits_nonneg _)) (bits_nonneg _)
  | inr h =>
    let v : V := Classical.ofNonempty
    have : Nonempty X := ⟨v.1.1.1⟩
    have : Fintype.card V ≤ Fintype.card ((X × X) × r.Index) := by
      choose z hz using show ∀ u : V, ∃ z, j z = u.1.1.2 from fun u => b.sparse _ u.2
      refine Fintype.card_le_of_injective (fun u => ((u.1.1.1, z u),u.1.2)) ?_
      intro u v e
      simp only [Prod.mk.injEq] at e
      exact Subtype.ext (Prod.ext (Prod.ext e.1.1 (by rw [← hz,← hz,e.1.2])) e.2)
    rw [two_mul, ← bits_prod, ← bits_prod, bits_le_iff, rpow_bits]
    exact_mod_cast this

public lemma slip [BorelSpace E] [Fintype D] [Nonempty D]
    (ha : insert y a ⊆ s) :
    MaskCost K s a y cap err j r q D where
  toMaskBounds := b
  size := b.size
  identity g x read := by
    funext v
    rw [masked, mask, tmul_apply, Bundle.Y_apply, copied]
    by_cases hx : x v.1.1 = 0
    · simp [hx]
    simp [read _ _ hx, b.good, ← ite_and, and_comm]
  cost L g hg x c h := by
    intro p hp
    have affineBudget : Fits p (tensorObj (stations (insert y a) D) (shared _ D K))
        (W (insert y a) * bits D) := by
      intro _
      refine (p.label _).trans_le ?_
      exact mul_le_mul_of_nonneg_right (Test.fee hp ha) (bits_nonneg D)
    have hq : Fits p (tensorObj (output (stations a J) y J r)
        (fun v => if q v then (1:K) else 0)) _ := affineBudget.res b.supply
    apply ((h p hp).mul hq).res
    rw [← tensorObj_prod]
    apply res_pull (f := fun v => (v.1.1, ((fun i => g i v.1.1),v.1.2), v.2))
    · intro z v w e
      refine ⟨e.1.1, ⟨?_,e.1.2⟩, e.2⟩
      rintro i rfl; exact hg i _ _ e.1.1
    · intro v; simp [masked, mask]; rfl

end MaskBounds

public lemma moves (ship : InterpolationBound K E) (gift : CopyBound K E)
    (read : Readable) : Moves K E where
  interpolate s I _ R ε hp := by
    obtain ⟨C,n₀,h⟩ := ship s I R ε hp
    use C, n₀
    intro n hn D _ hD Ω _ g μ c hm h₁ a b t z loc X hu
    obtain ⟨r,J,_,_,f,w,d⟩ := h n hn D hD Ω g μ hm h₁ a b hu
    obtain ⟨sel,-,hs⟩ := d.choose c
    rw [← Nat.cast_mul]
    exact ⟨r,d.returned,stack f sel,d.stack_mass sel,d.identity sel,hs⟩
  clone s R ε hp := by
    obtain ⟨C,n₀,h⟩ := gift s R ε hp
    use C, n₀
    intro n hn a ha hsa y hy X J _ _ _ hX L _ x j hj
    obtain ⟨r,q,D,_,_,d⟩ := h n hn a ha hsa y hy X J ((min_le_left ..).trans hX) j
    choose g hg eg _ using fun i : a =>
      read E X J L i Classical.ofNonempty (fun u k => x u ≠ 0 ∧ j u = k)
        (by rintro u v _ _ ⟨hu,rfl⟩ ⟨hv,rfl⟩; exact hj i i.property u v hu hv)
    refine ⟨r,d.returned,mask q g,d.identity g x (fun i u hu => eg i u _ ⟨hu,rfl⟩),
      fun _ hm => d.sparse _ hm, fun x' c hx p hp => ?_⟩
    apply (d.cost L g hg x' c hx p hp).mono
    linarith only [d.charge]

end OAI.NumberTheory.Transcendence.TensorRate.Copy.Interpolation
