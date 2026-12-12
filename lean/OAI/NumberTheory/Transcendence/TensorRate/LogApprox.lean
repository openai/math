module

public import OAI.NumberTheory.Transcendence.TensorRate.Compactness
public import OAI.NumberTheory.Transcendence.TensorRate.CompactApprox
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Log approximation

Instead of
sublattice, work directly with the algebra spanned by
the evaluations. (Even no denominator needed, using
log near 1.)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate

open Tensor
open OAI.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

open TensorClass

namespace LogApprox

variable {K S : Type} [Field K] {A : Type*} (v : A → Point K S)

def Approximable (f : A → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x y : Obj K S, x ≠ 0 ∧ y ≠ 0 ∧
    ∀ a, |Real.log (v a x) - Real.log (v a y) - f a| ≤ ε

lemma add {f g : A → ℝ} (hf : Approximable v f) (hg : Approximable v g) : Approximable v (f+g) := by
  intro ε he
  obtain ⟨x,y,hx,hy,h⟩ := hf _ (half_pos he)
  obtain ⟨x',y',hx',hy',h'⟩ := hg _ (half_pos he)
  refine ⟨_,_,mul_ne_zero hx hx',mul_ne_zero hy hy', fun a => ?_⟩
  rw [Point.mul,Point.mul,Real.log_mul ((v a).pos hx).ne' ((v a).pos hx').ne',
    Real.log_mul ((v a).pos hy).ne' ((v a).pos hy').ne',Pi.add_apply]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (h a),abs_le.mp (h' a)]

lemma neg {f : A → ℝ} (hf : Approximable v f) : Approximable v (-f) := by
  intro ε he
  obtain ⟨x,y,hx,hy,h⟩ := hf _ he
  exact ⟨y,x,hy,hx,fun a => by rw [Pi.neg_apply,← abs_neg]; convert h a using 2; ring⟩

private lemma error (B c : ℝ) (hc : 0 ≤ c) (ε : ℝ) (he : 0 < ε) :
    ∃ n m : ℕ, 0 < n ∧ ∀ t : ℝ, 0 ≤ t → t ≤ B →
      |(m * Real.log (n+t) - m * Real.log n) - c*t| ≤ ε := by
  obtain ⟨n,h⟩ := exists_nat_gt (max 0 (((c*B)+1)*B/ε))
  have hn := (max_lt_iff.mp h).1
  let m := ⌊c*n⌋₊
  refine ⟨n,m,by exact_mod_cast hn, fun t ht hb => ?_⟩
  have hp := add_pos_of_pos_of_nonneg hn ht
  rw [← mul_sub,abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add.mpr
    calc
      _ ≤ (m : ℝ) * (t/n) := by
        rw [← Real.log_div hp.ne' hn.ne']
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (Real.log_le_sub_one_of_pos (div_pos hp hn)).trans ?_
        field_simp
        linarith
      _ ≤ (c*n) * (t/n) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hc hn.le)) (by positivity)
      _ ≤ _ := by field_simp; linarith
  · have lo : (m : ℝ) * (t/(n+t)) ≤ m * (Real.log (n+t) - Real.log n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have q := Real.log_le_sub_one_of_pos (div_pos hn hp)
      rw [Real.log_div hn.ne' hp.ne'] at q
      have : n / (n+t) + t / (n+t) = 1 := by rw [← add_div,div_self hp.ne']
      linarith only [this,q]
    refine (sub_le_sub_left lo _).trans ?_
    have H : (c*(n+t) - (m:ℝ))*t ≤ (n+t)*ε := calc
      _ ≤ ((c*B)+1)*t := mul_le_mul_of_nonneg_right (by
        linarith only [show c*n < (m:ℝ)+1 from Nat.lt_floor_add_one _,
          mul_le_mul_of_nonneg_left hb hc]) ht
      _ ≤ ((c*B)+1)*B := by
        have := ht.trans hb
        gcongr
      _ ≤ _ := ((div_lt_iff₀ he).mp (max_lt_iff.mp h).2).le.trans (by gcongr; linarith)
    field_simp
    linarith only [H]

variable [Finite S] [Nonempty S]

lemma basic_nn (x : Obj K S) (c : ℝ) (hc : 0 ≤ c) : Approximable v (fun a => c * v a x) := by
  intro ε he
  obtain ⟨n,m,hn,h⟩ := error (tensorRank x) c hc ε he
  have : NeZero n := ⟨hn.ne'⟩
  let y : Obj K S := (Raw.label K id (Fin n)).obj
  have hy : y ≠ 0 := Raw.label_ne _ _ _
  obtain ⟨z,hz⟩ := tensorClass_onto (tensorClass y + tensorClass x)
  have hz' : z ≠ 0 :=
    (tensorClass_le.mp (show tensorClass y ≤ tensorClass z by rw [hz]; exact le_add_of_nonneg_right (TensorClass.nonneg _))).ne hy
  refine ⟨_,_,pow_ne_zero m hz',pow_ne_zero m hy, fun a => ?_⟩
  have vy : (v a) y = n := by rw [← Point.value_tensorClass,diag_fin,map_natCast]
  rw [Point.pow,Point.pow,vy,← Point.value_tensorClass,hz,map_add,Point.value_tensorClass,vy,Point.value_tensorClass,
    Real.log_pow,Real.log_pow]
  exact h _ ((v a).nonneg _) ((v a).le_rank _)

lemma basic (x : Obj K S) (c : ℝ) : Approximable v (fun a => c * v a x) := by
  rcases le_total 0 c with h | h
  · exact basic_nn _ _ _ h
  · convert neg v (basic_nn v x _ (neg_nonneg.mpr h)) using 1
    ext; simp

lemma zero : Approximable v 0 := by
  convert basic v 1 0 using 1
  ext; simp

theorem all [TopologicalSpace A] [CompactSpace A]
    (hv : Continuous v) (hi : Function.Injective v)
    (f : A → ℝ) (hf : Continuous f) : Approximable v f := by
  let eval : Obj K S →* C(A,ℝ) := {
    toFun := fun x => ⟨fun a => v a x,(Point.continuous_eval x).comp hv⟩
    map_one' := ContinuousMap.ext fun a => (v a).2.one
    map_mul' := fun x y => ContinuousMap.ext fun a => (v a).mul x y
  }
  let B := Algebra.adjoin ℝ (MonoidHom.mrange eval : Set C(A,ℝ))
  have sep : B.SeparatesPoints := by
    intro a b hab
    obtain ⟨x,hx⟩ : ∃ x, v a x ≠ v b x := by
      by_contra! he
      exact hab (hi (Subtype.ext (funext he)))
    exact ⟨_,⟨eval x,Algebra.subset_adjoin ⟨x,rfl⟩,rfl⟩,hx⟩
  have ok (g) (hg : g ∈ B.toSubmodule) : ∀ c : ℝ, Approximable v (⇑(c • g)) := by
    rw [Algebra.adjoin_eq_span,Submonoid.closure_eq] at hg
    induction hg using Submodule.span_induction with
    | mem _ hx => obtain ⟨x,rfl⟩ := hx; exact basic v x
    | zero => intro c; rw [smul_zero]; exact zero v
    | add x y _ _ ix iy => intro c; rw [smul_add]; exact add v (ix c) (iy c)
    | smul r x _ ix => intro c; rw [smul_smul]; exact ix _
  intro ε he
  obtain ⟨⟨g,hg⟩,h⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      B sep f hf _ (half_pos he)
  obtain ⟨x,y,hx,hy,hxy⟩ := (show Approximable v g from one_smul ℝ g ▸ ok g hg 1) _ (half_pos he)
  refine ⟨x,y,hx,hy,fun a => ?_⟩
  have : |g a - f a| < ε/2 := h a
  exact (abs_sub_le _ (g a) _).trans
    ((add_le_add (hxy a) this.le).trans (add_halves _).le)

/-- A closed subset is detected just by two-object comparisons.
This gives separation by logarithmic prices. -/
theorem detect (φ : Point K S) (s : Set (Point K S)) (hs : IsClosed s)
    (h : ∀ (x y : Obj K S), x ≠ 0 → y ≠ 0 →
      (∀ ψ ∈ s, (ψ : Point K S) x ≤ ψ y) → φ x ≤ φ y) :
    φ ∈ s := by
  by_contra hφ
  obtain ⟨f,h₀,h₁,_⟩ := exists_continuous_zero_one_of_isClosed hs isClosed_singleton
    (Set.disjoint_singleton_right.mpr hφ)
  obtain ⟨x,y,hx,hy,k⟩ := all id continuous_id Function.injective_id
    (fun ψ => f ψ - 1/2) (f.continuous.sub continuous_const) (1/4) (by norm_num)
  simp only [id_eq,abs_le] at k
  have e := h x y hx hy (fun ψ hψ =>
    (Real.log_le_log_iff (ψ.pos hx) (ψ.pos hy)).mp
      (by linarith only [k ψ, show f ψ = 0 from h₀ hψ]))
  linarith only [k φ, show f φ = 1 from h₁ rfl, Real.log_le_log (φ.pos hx) e]

end LogApprox

theorem CompactApprox.of_prerequisites : CompactApprox := by
  intro K S _ _ _ s hs f hf ε he
  let := isCompact_iff_compactSpace.mp hs
  obtain ⟨x,y,hx,hy,h⟩ := LogApprox.all _ continuous_subtype_val Subtype.val_injective f hf ε he
  exact ⟨x,y,1,hx,hy,Nat.one_pos,fun a => by simpa using h a⟩

theorem PointApprox.of_prerequisites : PointApprox where
  approx f hf ε he := by
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    obtain ⟨x,y,hx,hy,h⟩ := LogApprox.all id continuous_id Function.injective_id
      _ (hf.mul (continuous_const (y := Real.log 2))) _ (mul_pos he hl)
    refine ⟨x,y,1,hx,hy,Nat.one_pos, fun a => ?_⟩
    rw [Nat.cast_one,div_one,Real.logb,Real.logb,← sub_div,div_sub' hl.ne',
      abs_div,abs_of_pos hl,div_le_iff₀ hl,mul_comm (Real.log _)]
    exact h a

end OAI.NumberTheory.Transcendence.TensorRate
