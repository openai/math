module

public import OAI.NumberTheory.Langlands.Tensor.ForkAPI
import OAI.NumberTheory.Langlands.Tensor.SheetClosure
import OAI.NumberTheory.Langlands.Tensor.Format.Map
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge

/-!
# Switch inequalities

Expand the two forks as 2×2 block product. Remove a corner block by subtraction
(sum bound); the remaining triangular tensor dominates its diagonal (face).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Price

variable {X K : Type} [Field K] {p : Price X K} {τ}
  (L : p.SheetLaw τ) (side : τ.side = 0)
  {s t : Finset X} {A B : Type} {W : ℝ}

namespace ForkProof

private def size (W : ℝ) (x : EReal) := EReal.exp (x / W)

private theorem size_mono (h : 0 < W) : Monotone (size W) := by
  intro x y e; unfold size
  gcongr

private theorem size_soft (h : 0 < W) (f : Bool → EReal) :
    size W (esoft W f) = size W (f false) + size W (f true) := by
  rw [size, esoft, ite_eq_left h, ← EReal.mul_div,
    EReal.mul_div_cancel (by simp) (by simp) (by exact_mod_cast h.ne'), ENNReal.exp_log]
  simp [tsum_fintype, size, add_comm]

include L

private theorem total_neg {α} [Countable α] (a : SFormat X α) (v : α → K) :
    p.total a (-v) = p.total a v := by
  have e : Sheet.singleton (-1) * Sheet.mk a v = Sheet.mk a (-v) := by
    rw [Sheet.mul_def, Sheet.singleton_zipWith, Sheet.map_mk]
    simp
    rfl
  rw [← L.cost_mk, ← e, L.mul, L.singleton, L.cost_mk]
  simp

include side

private theorem total_add {α} (hW : W = p.width τ s) (h : 0 < W) (hs : s.Nonempty)
    (a : SFormat X α) (ha : a.fmt.On s) (u v : α → K) :
    size W (p.total a (u + v)) ≤ size W (p.total a u) + size W (p.total a v) := by
  let x (i : Bool) := bif i then v else u
  have e : (fun j => ∑ᶠ i, x i j) = u + v := by
    ext; simp [finsum_eq_sum_of_fintype, x, add_comm]
  have k := L.sum_le s hs a ha x
  rw [e, side, mul_zero, add_zero, ← hW] at k
  exact (size_mono h k).trans_eq (size_soft h _)

/-- Cost of two tagged blocks. -/
private theorem blocks {α : Bool → Type} [∀ i, Countable (α i)]
    (hs : s.Nonempty) (a : ∀ i, SFormat X (α i)) (ha : ∀ i, (a i).fmt.On s)
    (w : ∀ i, α i → K) :
    p.total (.direct s hs a ha) (fun j => w j.1 j.2) =
      esoft (p.width τ s) (fun i => p.total (a i) (w i)) := by
  have h := L.direct s hs (fun i => Sheet.mk (a i) (w i))
    (fun i => by rw [Sheet.support_mk]; exact Format.on_iff.mp (ha i))
  simpa only [Sheet.direct_mk, L.cost_mk, side, add_zero] using h

private theorem left_total {α : Bool → Type} {β}
    (hs : s.Nonempty) (hst : s ⊆ t) (a : ∀ i, SFormat X (α i))
    (ha : ∀ i, (a i).fmt.On s) (b : SFormat X β) (hb : b.fmt.On t)
    (hW : W = p.width τ t) (h : 0 < W)
    (z : (Σ i, α i) × β → K) :
    let g (i) := size W (p.total ((a i).prod b) (fun j => z (⟨i, j.1⟩, j.2)))
    size W (p.total ((SFormat.direct s hs a ha).prod b) z) ≤ g false + g true := by
  intro g
  let c := (SFormat.direct s hs a ha).prod b
  let m i (k : (Σ i, α i) × β) := if k.1.1 = i then z k else 0
  have eq (i) : g i = size W (p.total c (m i)) := by
    unfold g
    apply congrArg
    refine L.pad (fun j => (⟨i, j.1⟩, j.2)) ⟨?_, ?_, ?_⟩ (by intros; rfl)
    · simp [c]
    · simp [m]
    · rintro ⟨⟨i, k⟩, l⟩ h
      unfold m
      exact ite_eq_right (by rintro rfl; exact h ⟨(k, l), rfl⟩)
  rw [eq, eq]
  have hm : m false + m true = z := by
    funext k
    cases e : k.1.1 <;> simp [m, e]
  rw [← hm]
  exact total_add L side hW h (hs.mono hst) c (((Format.on_direct s hs _ ha).mono hst).prod hb)
    (m false) (m true)

section

variable [DecidableEq X] (hs : s.Nonempty) (ht : t.Nonempty)
  {α β : Bool → Type} [∀ i, Countable (α i)] [∀ i, Countable (β i)]
  (a : ∀ i, SFormat X (α i)) (ha : ∀ i, (a i).fmt.On s)
  (b : ∀ i, SFormat X (β i)) (hb : ∀ i, (b i).fmt.On t)
  (z : ((Σ i, α i) × (Σ j, β j)) → K)

local notation "fmt" => SFormat.prod (SFormat.direct s hs a ha) (SFormat.direct t ht b hb)
local notation "block(" i "," j ")" =>
  Price.total p (SFormat.prod (a i) (b j))
    (fun k => z (Prod.mk (Sigma.mk i (Prod.fst k)) (Sigma.mk j (Prod.snd k))))

set_option backward.isDefEq.respectTransparency.types false in
private theorem diagonal (d : ((Σ i, α i) × (Σ i, β i)) → K)
    (hd : ∀ i k l, d (⟨i, k⟩, ⟨i, l⟩) = z (⟨i, k⟩, ⟨i, l⟩))
    (off : ∀ m, m.1.1 ≠ m.2.1 → d m = 0) :
    p.total fmt d = esoft (p.width τ (s ∪ t)) (fun i => block(i, i)) := by
  have hon i := ((ha i).mono (Finset.subset_union_left (s₂ := t))).prod
    ((hb i).mono Finset.subset_union_right)
  refine Eq.trans ?_ (blocks L side (hs.mono Finset.subset_union_left)
    (fun i => (a i).prod (b i)) hon _)
  symm
  refine L.pad (fun k => (⟨k.1, k.2.1⟩, ⟨k.1, k.2.2⟩)) ⟨?_, fun _ => hd .., ?_⟩ (by intros; rfl)
  · rintro x ⟨i, k⟩ ⟨j, l⟩
    simp only [SFormat.prod_fmt, SFormat.direct_fmt, Format.prod_eqAt]
    by_cases e : i = j
    · subst j; simp
    constructor
    · rintro ⟨u, v⟩ hx
      rcases Finset.mem_union.mp hx with hx|hx
      · exact (e (Format.direct_eqAt_tag _ _ _ _ _ _ _ hx u)).elim
      · exact (e (Format.direct_eqAt_tag _ _ _ _ _ _ _ hx v)).elim
    · intro u
      constructor
      · intro hx
        exact (e (Format.direct_eqAt_tag _ _ _ _ _ _ _ (Finset.mem_union_left _ hx) u)).elim
      · intro hx
        exact (e (Format.direct_eqAt_tag _ _ _ _ _ _ _ (Finset.mem_union_right _ hx) u)).elim
  · rintro ⟨⟨i, k⟩, ⟨j, l⟩⟩ e
    apply off
    exact fun (h : i = j) => by subst j; exact e ⟨⟨i, (k, l)⟩, rfl⟩

private theorem switch_total (hW : W = p.width τ (s ∪ t)) (h : 0 < W) :
    size W block(false, false) + size W block(true, true) ≤
      size W (p.total fmt z) + size W block(false, true) := by
  let corner : ((Σ i, α i) × (Σ i, β i)) → K :=
    fun k => if k.1.1 = false ∧ k.2.1 = true then z k else 0
  have c : block(false, true) = p.total fmt (-corner) := by
    rw [total_neg L]
    refine L.pad (fun k => (⟨false, k.1⟩, ⟨true, k.2⟩)) ⟨?_, ?_, ?_⟩ (by intros; rfl)
    · simp
    · simp [corner]
    · rintro ⟨⟨i, k⟩, ⟨j, l⟩⟩ e
      exact ite_eq_right fun ⟨(hi : i = _), (hj : j = _)⟩ => by subst i j; exact e ⟨(k, l), rfl⟩
  rw [c]
  have hon : (fmt).fmt.On (s ∪ t) :=
    ((Format.on_direct s hs _ ha).mono Finset.subset_union_left).prod
      ((Format.on_direct t ht _ hb).mono Finset.subset_union_right)
  refine le_trans ?_ (total_add L side hW h (hs.mono Finset.subset_union_left) fmt hon _ _)
  let ψ : ((Σ i, α i) × (Σ i, β i)) → ℝ :=
    fun k => (bif k.1.1 then 1 else 0) + (bif k.2.1 then -1 else 0)
  have loc : (fmt).fmt.LocalSum ψ :=
    (Format.LocalSum.direct s hs ha
      (fun i => .const (bif i then 1 else 0))).prod
      (Format.LocalSum.direct t ht hb (fun j => .const (bif j then -1 else 0)))
  have ge : ∀ k, (z + -corner) k ≠ 0 → 0 ≤ ψ k := by
    rintro ⟨⟨_|_, _⟩, ⟨_|_, _⟩⟩ <;> simp [corner, ψ]
  refine le_trans ?_ (size_mono h (L.face_le _ _ loc 0 ge))
  rw [diagonal L side hs ht a ha b hb z, ← hW, size_soft h]
  · intro i k l
    cases i <;> simp [Set.indicator, ψ, corner]
  · rintro ⟨⟨_|_, _⟩, ⟨_|_, _⟩⟩ <;> simp [Set.indicator, ψ]

end

private theorem left_direct (hs : s.Nonempty) (hst : s ⊆ t)
    (x : Bool → Sheet X A) (y : Sheet X B)
    (hx : ∀ i, (x i).support ⊆ s) (hy : y.support ⊆ t)
    (hW : W = p.width τ t) (h : 0 < W) (f : A → B → K) :
    p.joint W f (.direct s hs x hx) y ≤ p.joint W f (x false) y + p.joint W f (x true) y := by
  unfold joint
  conv_lhs =>
    rw [Sheet.direct, ← Sheet.mk_out y, Sheet.zipWith_mk, L.cost_mk]
  conv_rhs =>
    unfold Sheet.zipWith
    rw [L.cost_mk, L.cost_mk]
  exact left_total L side hs hst _ _ _ (Format.on_iff.mpr hy) hW h _

private theorem switch_direct [DecidableEq X] (hs : s.Nonempty) (ht : t.Nonempty)
    (x : Bool → Sheet X A) (y : Bool → Sheet X B)
    (hx : ∀ i, (x i).support ⊆ s) (hy : ∀ j, (y j).support ⊆ t)
    (hW : W = p.width τ (s ∪ t)) (h : 0 < W) (f : A → B → K) :
    p.joint W f (x false) (y false) + p.joint W f (x true) (y true) ≤
      p.joint W f (.direct s hs x hx) (.direct t ht y hy) + p.joint W f (x false) (y true) := by
  unfold joint
  rw [Sheet.direct, Sheet.direct, Sheet.zipWith_mk, L.cost_mk]
  simp only [Sheet.zipWith, L.cost_mk]
  exact switch_total L side hs ht (fun i => (x i).shape) (fun i => Format.on_iff.mpr (hx i))
    (fun i => (y i).shape) (fun i => Format.on_iff.mpr (hy i))
    (fun z => f ((x z.1.1).val z.1.2) ((y z.2.1).val z.2.2)) hW h

omit L side in
private theorem swap (x : Sheet X A) (y : Sheet X B) (f : A → B → K) :
    p.joint W f x y = p.joint W (fun b a => f a b) y x := by
  unfold joint
  rw [Sheet.zipWith_comm]

private theorem law : p.ForkLaw τ where
  left hs hst _ _ _ _ _ hx hx' hy _ hW h f := by
    rw [Sheet.fork_def hs hx hx']
    exact left_direct L side hs hst _ _ _ hy hW h f
  right hs hst _ _ _ _ _ hx hy hy' _ hW h f := by
    conv_rhs =>
      lhs; rw [swap]
    conv_rhs =>
      rhs; rw [swap]
    rw [swap, Sheet.fork_def hs hy hy']
    exact left_direct L side hs hst _ _ _ hx hW h _
  switch hs ht _ _ x x' y y' hx hx' hy hy' _ hW h f := by
    rw [Sheet.fork_def hs hx hx', Sheet.fork_def ht hy hy']
    exact switch_direct L side hs ht (fun i => bif i then x' else x)
      (fun i => bif i then y' else y) _ _ hW h f

end ForkProof

end OAI.NumberTheory.Langlands.Tensor.Price

namespace OAI.NumberTheory.Langlands.Tensor

public theorem forkAPI : ForkAPI :=
  letI := sheetAPI
  ⟨fun hp => Price.ForkProof.law hp.sheet⟩

end OAI.NumberTheory.Langlands.Tensor
