module

public import OAI.NumberTheory.RankCircuits.ModGeo.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Modular.Mid

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Filter Topology
open scoped Classical


variable {S X : Type}

/-- A nonzero tensor with layout. -/
structure Token (S : Type) where
  label : Type
  [fin : Finite label]
  lay : Layout S label
  tensor : label → ℚ
  ne : tensor ≠ 0

namespace Token

attribute [instance] Token.fin

variable (A B : Token S)

theorem label_nonempty : Nonempty A.label := by
  by_contra! h
  exact A.ne (funext fun i => isEmptyElim i)

def cost (p : MPrice S) : ℝ := p.price.real A.lay A.tensor

lemma val (p : MPrice S) : p.price.val A.lay A.tensor = ↑(A.cost p) :=
  p.price.val_eq_real _ A.ne

def mul : Token S :=
  ⟨_, A.lay.prod B.lay, tmul A.tensor B.tensor, tmul_ne_zero A.ne B.ne⟩

lemma cost_mul (p : MPrice S) : (A.mul B).cost p = A.cost p + B.cost p :=
  p.price.real_tmul _ _ A.ne B.ne

def base (S : Type) : Token S :=
  ⟨Unit, Layout.subsingle S Unit, fun _ => 1, fun h => one_ne_zero (congrFun h ())⟩

lemma cost_base (p : MPrice S) : (base S).cost p = 0 := by
  unfold cost base FlexPrice.real
  rw [p.price.val_one]
  rfl

lemma cost_scale (p : MPrice S) (r : ℝ) (hr : 0 < r) :
    A.cost (p.scale r hr) = r * A.cost p := by
  apply WithBot.coe_injective
  rw [← A.val, p.scale_val, A.val]; rfl

/-- Stack two tensors with one bit of overhead. -/
lemma exists_stack [Fintype S] [Nonempty S] :
    ∃ D : Token S, ∀ p : MPrice S,
      max (A.cost p) (B.cost p) ≤ D.cost p ∧
      D.cost p ≤ max (A.cost p) (B.cost p) + p.W Finset.univ * Real.log 2 := by
  let a := Classical.arbitrary S
  let L := (Layout.atom a Bool).prod (A.lay.prod B.lay)
  let g (b : Bool) (i : Bool × A.label × B.label) : ℚ := if i.1 = b then 1 else 0
  let T (i : Bool × A.label × B.label) := A.tensor i.2.1 * g false i
  let U (i : Bool × A.label × B.label) := B.tensor i.2.2 * g true i
  obtain ⟨x⟩ := A.label_nonempty
  obtain ⟨y⟩ := B.label_nonempty
  have hx (x) : A.tensor x = (T + U) (false,x,y) := by simp [T,U,g]
  have hy (y) : B.tensor y = (T + U) (true,x,y) := by simp [T,U,g]
  have ne : T + U ≠ 0 := fun h => A.ne (funext fun x =>
    (hx x).trans (congrFun h (false,x,y)))
  let D : Token S := ⟨_, L, T+U, ne⟩
  refine ⟨D, fun p => ?_⟩
  rw [← WithBot.coe_le_coe, ← WithBot.coe_le_coe (a := D.cost p), WithBot.coe_add,
    WithBot.coe_max, ← D.val, ← A.val, ← B.val]
  constructor
  · refine max_le (p.price.val_le_of_pull (f := fun x => (false,x,y)) ?_ hx)
      (p.price.val_le_of_pull (f := fun y => (true,x,y)) ?_ hy)
    · exact fun _ _ _ h => ⟨fun _ => rfl, h, B.lay.refl ..⟩
    · exact fun _ _ _ h => ⟨fun _ => rfl, A.lay.refl .., h⟩
  · have hg (b) : L.Pure (g b) := Layout.At.pure (s := a) (by
      intro i j h; unfold g; rw [h.1 rfl])
    refine (p.price.val_add_le (L := L) Finset.univ_nonempty (by simp) T U).trans
      (add_le_add (max_le_max ?_ ?_) le_rfl)
    · exact p.price.val_le_of_pull_mul (f := fun i => i.2.1) (fun _ _ _ h => h.2.1)
        (hg false) (fun _ => trivAV_le_one _) (fun _ => rfl)
    · exact p.price.val_le_of_pull_mul (f := fun i => i.2.2) (fun _ _ _ h => h.2.2)
        (hg true) (fun _ => trivAV_le_one _) (fun _ => rfl)

end Token

/-- Signed observations (differences of costs). -/
def obs (S : Type) : AddSubgroup (MPrice S → ℝ) where
  carrier := {f | ∃ A B : Token S, ∀ p, f p = A.cost p - B.cost p}
  zero_mem' := ⟨Token.base S,Token.base S,by simp⟩
  add_mem' := by
    rintro f g ⟨A,B,hf⟩ ⟨C,D,hg⟩
    exact ⟨A.mul C,B.mul D, fun p => by
      rw [Pi.add_apply,hf,hg,Token.cost_mul,Token.cost_mul]; ring⟩
  neg_mem' := by
    rintro f ⟨A,B,hf⟩
    exact ⟨B,A,fun p => by rw [Pi.neg_apply, hf, neg_sub]⟩

lemma Token.cost_mem (A : Token S) : A.cost ∈ obs S :=
  ⟨A,Token.base S,fun p => by rw [Token.cost_base,sub_zero]⟩

lemma real_mem [Finite X] (L : Layout S X) {t : X → ℚ} (ht : t ≠ 0) :
    (fun p => p.price.real L t) ∈ obs S :=
  Token.cost_mem ⟨X,L,t,ht⟩

variable {f g D : MPrice S → ℝ}

lemma scale_obs (hf : f ∈ obs S) (p : MPrice S) (r : ℝ) (hr : 0 < r) :
    f (p.scale r hr) = r * f p := by
  obtain ⟨A,B,e⟩ := hf
  rw [e,e,Token.cost_scale,Token.cost_scale,mul_sub]

/-- If a positive observation is fixed, eventual agreement on all strict
positive tests ensures pointwise convergence. -/
lemma tendsto_obs {I : Type*} {l : Filter I} {ps : I → MPrice S} {p : MPrice S}
    (hD : D ∈ obs S) (hp : 0 < D p) (he : ∀ i, D (ps i) = D p)
    (h : ∀ g ∈ obs S, 0 < g p → ∀ᶠ i in l, 0 < g (ps i))
    (hf : f ∈ obs S) : Tendsto (fun i => f (ps i)) l (𝓝 (f p)) := by
  have lower {g : MPrice S → ℝ} (hg : g ∈ obs S)
      (a : ℝ) (ha : a < g p) : ∀ᶠ i in l, a < g (ps i) := by
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn ((div_lt_div_iff_of_pos_right hp).mpr ha)
    have e : (r : ℝ) = (r.num : ℝ) / r.den := by exact_mod_cast r.num_div_den.symm
    have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    rw [e, div_lt_div_iff₀ hp hd] at hr
    rw [e, div_lt_div_iff₀ hd hp] at hr'
    have hh := h _ ((obs S).sub_mem ((obs S).nsmul_mem hg r.den)
      ((obs S).zsmul_mem hD r.num))
    simp only [Pi.sub_apply, Pi.smul_apply, sub_pos, he] at hh
    simp only [nsmul_eq_mul,zsmul_eq_mul] at hh
    rw [mul_comm (g p)] at hr'
    filter_upwards [hh hr'] with i hi
    exact (mul_lt_mul_iff_right₀ hd).mp ((mul_comm _ a).trans_lt (hr.trans hi))
  refine tendsto_order.mpr ⟨lower hf, fun b hb => ?_⟩
  exact (lower ((obs S).neg_mem hf) (-b) (neg_lt_neg hb)).mono fun _ hi =>
    neg_lt_neg_iff.mp hi

section
variable [Fintype S] [Nonempty S]

/-- Combining two strict observations by soft minimum after
amplification. -/
lemma meet_positive {p : MPrice S}
    (hf : f ∈ obs S) (hg : g ∈ obs S) (hf' : 0 < f p) (hg' : 0 < g p)
    (z : ℝ) :
    ∃ n : ℕ, 0 < n ∧ ∃ h ∈ obs S, z < h p ∧
      (∀ q, h q ≤ n * f q) ∧ ∀ q, h q ≤ n * g q := by
  obtain ⟨n,hn⟩ := exists_nat_gt
    (max 0 ((z + p.W Finset.univ * Real.log 2) / min (f p) (g p)))
  rw [max_lt_iff, div_lt_iff₀ (lt_min hf' hg')] at hn
  obtain ⟨A,B,hA⟩ := (obs S).nsmul_mem hf n
  obtain ⟨C,D,hC⟩ := (obs S).nsmul_mem hg n
  simp only [Pi.smul_apply] at hA hC
  simp only [nsmul_eq_mul] at hA hC
  obtain ⟨T,hT⟩ := Token.exists_stack (B.mul C) (A.mul D)
  let h q := A.cost q + C.cost q - T.cost q
  refine ⟨n, by exact_mod_cast hn.1, h, ⟨A.mul C,T,by simp [h,Token.cost_mul]⟩, ?_, ?_, ?_⟩
  · have hnf := hn.2.trans_le (mul_le_mul_of_nonneg_left (min_le_left ..) hn.1.le)
    have hng := hn.2.trans_le (mul_le_mul_of_nonneg_left (min_le_right ..) hn.1.le)
    have hTp := (hT p).2
    rw [Token.cost_mul,Token.cost_mul] at hTp
    dsimp only [h]
    rcases max_choice (B.cost p + C.cost p) (A.cost p + D.cost p) with hm | hm <;>
      linarith only [hA p,hC p,hnf,hng,hTp,hm]
  · intro q
    have hb := (le_max_left ..).trans (hT q).1
    rw [Token.cost_mul] at hb
    dsimp only [h]; linarith only [hA q,hb]
  · intro q
    have hb := (le_max_right ..).trans (hT q).1
    rw [Token.cost_mul] at hb
    dsimp only [h]; linarith only [hC q,hb]

/-- Strict observation test (relative to p). -/
abbrev Test (p : MPrice S) := {f : MPrice S → ℝ // f ∈ obs S ∧ 0 < f p}

/-- A single detector enforcing given finitely many tests. We arrange
a global bound by an integer multiple of a designated test. -/
theorem detector {p : MPrice S} (s : Finset (Test p))
    (hD : D ∈ obs S) (hp : 0 < D p) (z : ℝ) :
    ∃ m : ℕ, 0 < m ∧ ∃ h ∈ obs S, z < h p ∧
      (∀ q, h q ≤ m * D q) ∧ (∀ q, 0 < h q → ∀ f ∈ s, 0 < f.val q) := by
  induction s using Finset.induction_on generalizing z with
  | empty =>
    obtain ⟨m,hm,h,hmem,hz,hq,_⟩ := meet_positive hD hD hp hp z
    exact ⟨m,hm,h,hmem,hz,hq,by simp⟩
  | @insert g s _ ih =>
    obtain ⟨m,hm,h,hmem,hz,hq,hpos⟩ := ih 0
    obtain ⟨n,hn,h',hm',hz',hb,hg⟩ := meet_positive hmem g.property.1 hz g.property.2 z
    have hn' : (0 : ℝ) ≤ n := by positivity
    refine ⟨n*m, Nat.mul_pos hn hm, h', hm', hz', ?_, ?_⟩
    · intro q
      rw [Nat.cast_mul,mul_assoc]
      exact (hb q).trans (mul_le_mul_of_nonneg_left (hq q) hn')
    · intro q hq f hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact pos_of_mul_pos_right (hq.trans_le (hg q)) hn'
      exact hpos q (pos_of_mul_pos_right (hq.trans_le (hb q)) hn') f hf

end
end OAI.NumberTheory.RankCircuits.Modular.Mid
