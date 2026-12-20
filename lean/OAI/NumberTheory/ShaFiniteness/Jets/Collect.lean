module
public import OAI.NumberTheory.ShaFiniteness.Jets.Stamp
public import OAI.NumberTheory.ShaFiniteness.Jets.MatrixKit
public import OAI.NumberTheory.ShaFiniteness.Op.Cost
public import OAI.NumberTheory.ShaFiniteness.Op.Port
import OAI.NumberTheory.RankCircuits.Place.Complete

/-!
## Clearing denominators of matrices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits EC NSA Pas Growth Op Real

namespace Clears

variable {S : Obj.{0}} {K : Type} [Field K] [HIdx S] {n : ℕˢ}
    {X Y : Op S K Gate} {a b : ℝ}

lemma mono (h : Clears n a X) (hle : a ≤ b) : Clears n b X := by
  obtain ⟨x,hx,c,d,e,f⟩ := h
  exact ⟨x,hx,c,d.trans hle,e,f.trans hle⟩

lemma rat (h : Clears n a X) : X.Rat n := by
  obtain ⟨x,hx,c,-,e,-⟩ := h
  exact ⟨x,hx,c,e⟩

variable [NumberField K]

lemma free (h : X.Good n) (hz : X.cost n = 0) : Clears n 0 X :=
  ⟨1,one_ne_zero,by simpa [hz]⟩

lemma mul [Fits S n] (h : Clears n a X) (h' : Clears n b Y) :
    Clears n (a+b) (X*Y) := by
  obtain ⟨x,hx,c,d,e,f⟩ := h
  obtain ⟨y,hy,i,j,k,l⟩ := h'
  refine ⟨x*y,mul_ne_zero hx hy,?_⟩
  dsimp only
  rw [scalar_mul,(scalar_commute y X).mul_mul_mul_comm]
  exact ⟨c.mul i,(c.cost_mul_le i).trans (add_le_add d j),
    e.mul k,(e.cost_mul_le k).trans (add_le_add f l)⟩

end Clears

variable {K : Amb}

lemma Tag.mono {ι : Type*} {B : Matrix ι ι K} {a b} (h : Tag B a) (hle : a ≤ b) :
    Tag B b := by
  obtain ⟨f,x,y,z,t⟩ := h
  exact ⟨f,x,y,z.trans hle,t⟩

variable [NumberField K]

open OAI.NumberTheory.RankCircuits.Divisor in
private lemma batch {f : World → ℝ} (hf : ∀ w, 0 ≤ f w)
    (s : Finset K) (h : ∀ w x, x ∈ s → w.v x ≤ exp (f w)) :
    ∃ D : Divisor K, 0 ≤ D ∧ (∀ w, D (place K w) ≤ f w) ∧ ∀ x ∈ s, D.Cost x := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0,le_rfl,hf,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨D,hD,hfD,hs⟩ := ih fun w y hy => h w y (Finset.mem_insert_of_mem hy)
    refine ⟨prin x ⊔ D,le_sup_of_le_right hD,fun w => max_le ?_ (hfD w), ?_⟩
    · by_cases hx : x = 0
      · rw [hx,prin_zero]; exact hf w
      rw [prin_apply,log_le_iff_le_exp ((place K w).abs.pos hx),place_abs]
      exact h _ _ (Finset.mem_insert_self ..)
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact (cost_prin y).mono le_sup_left
    · exact (hs y hy).mono le_sup_right

open OAI.NumberTheory.RankCircuits.Divisor in
private lemma clear_tag {ι : Type*} [Fintype ι] {B : Matrix ι ι K} {a : ℝ}
    (h : Tag B a) :
    0 ≤ a ∧ ∃ x : K, x ≠ 0 ∧ (arch (a + adelicCost K)).Cost x ∧
      ∀ i j, (arch (a + adelicCost K)).Cost (x * B i j) := by
  classical
  let s := Finset.univ.image (fun p : ι × ι => B p.1 p.2)
  obtain ⟨f,hf,hf0,ha,hB⟩ := h
  have hs : ∀ w x, x ∈ s → w.v x ≤ exp (f w) := by
    intro w x hx
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hx
    exact hB ..
  obtain ⟨D,hD,kD,cD⟩ := batch hf0 s hs
  have hd : D.deg ≤ a := by
    rw [deg_def, ← asum_spec K D.val D.cofinite]
    exact (asum_mono (.place D.cofinite) hf kD).trans ha
  let := OAI.NumberTheory.RankCircuits.placeAPI
  obtain ⟨x,hx,hc⟩ := (arch (a + adelicCost K) - D).small
    (by rw [deg_sub,deg_arch]; linarith only [hd])
  refine ⟨(asum_nonneg hf hf0).trans ha,x,hx,hc.mono (sub_le_self _ hD),fun i j => ?_⟩
  simpa using hc.mul (cD (B i j) (Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _,rfl⟩))

variable {S A : Obj.{0}}

omit [NumberField K] in
@[internal] def HTag (M : HMatrix A A K) (x : ℝˢ) : Prop := ★(Tag M x)

variable {n : ℕˢ} [HIdx S]

omit [NumberField K] [HIdx S] in
lemma HTag.inflate {M : HMatrix A A K} {x} (h : HTag M x) (p : HP S A) :
    HTag (hpInflate p M) x := by
  standardize with h
  obtain ⟨f,hf,a,b,c⟩ := h
  refine ⟨f,hf,a,b,fun w i j => ?_⟩
  rw [Port.infM,Port.vary,Matrix.of_apply]
  split
  · exact c ..
  · simp [exp_nonneg]

open OAI.NumberTheory.RankCircuits.Divisor in
lemma HTag.clears_matrix [Fits S n] {M : HMatrix S S K} {a c}
    (h : HTag M a) (hc : HasSt (a / n) c) :
    Clears n c (ofMatrix M) := by
  let t := a + std (adelicCost K)
  have ht : HasSt (t / n) c := by
    unfold t
    rw [add_div]
    simpa using hc.add (st_std_div (Fits.large S (n := n)) (adelicCost K))
  have H : 0 ≤ a ∧ ∃ x : Hy K, x ≠ 0 ∧ hIntegral x ∧ archBdd x t ∧
      ∀ i j, hIntegral (x * M i j) ∧ archBdd (x * M i j) t := by
    unfold t
    have hs : HFinite S := inferInstance
    standardize with h hs
    let := Fintype.ofFinite S
    obtain ⟨z,x,hx,y,k⟩ := clear_tag h
    rw [cost_arch] at y
    exact ⟨z,x,hx,y.1,y.2,fun i j => cost_arch.mp (k i j)⟩
  obtain ⟨ha,x,hx,hi,hb,hm⟩ := H
  have c0 : 0 ≤ c := (HasSt.zero.le hc).mpr (.of_le (div_nonneg ha (cast_nonneg _)))
  have hs := (bdd_scalar hb).good (S := S) (G := Gate) (pure_scalar _).supp
    (integral_scalar hi) ht c0
  refine ⟨x,hx,hs.1,hs.2,Bdd.good ?_
    ((pure_scalar x).mul (pure_ofMatrix M)).supp ?_ ht c0⟩
  · apply bdd_iff.mpr
    intro i j g
    rw [coeff_scalar_mul,coeff_ofMatrix]
    split
    · exact (hm i j).2
    rw [mul_zero]
    standardize; simp [exp_nonneg]
  · apply integral_iff.mpr
    intro i j g
    rw [coeff_scalar_mul,coeff_ofMatrix]
    split
    · exact (hm i j).1
    rw [mul_zero]; standardize; exact isIntegral_zero

variable [Fits S n] {M : HMatrix A A K}

lemma HTag.clears {c : ℝ} (h : HTag M (n * std c)) (p : HP S A) :
    Clears n c (Op.inflate p (ofMatrix M)) := by
  rw [inflate_ofMatrix]
  refine (h.inflate p).clears_matrix ?_
  rw [mul_comm,mul_div_cancel_right₀ _ (cast_pos (Fits.large S)).ne']
  exact .of_std _

lemma HTag.rat {a} (h : HTag M a) (ha : a ≼ (n:ℝˢ)) (p : HP S A) :
    (Op.inflate p (ofMatrix M) : Op S K Gate).Rat n := by
  rw [inflate_ofMatrix]
  exact ((h.inflate p).clears_matrix (has_sts (by trop))).rat

end OAI.NumberTheory.ShaFiniteness.Jets
