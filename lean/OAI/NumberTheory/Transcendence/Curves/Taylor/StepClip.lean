module

public import OAI.NumberTheory.Transcendence.Curves.Taylor.WindowKit
public import OAI.NumberTheory.Transcendence.Curves.RCost.DetCost
public import OAI.NumberTheory.Transcendence.Arith.Gauge.AbsoluteClip
public import OAI.NumberTheory.Transcendence.MatrixApprox.Defs
import OAI.NumberTheory.Transcendence.MatrixApprox.Basic
import OAI.NumberTheory.Transcendence.Curves.RCost.Wjets
import OAI.NumberTheory.Transcendence.Curves.Cover.Different
import OAI.NumberTheory.Transcendence.Arith.Gauge.Exact
import OAI.NumberTheory.Transcendence.Arith.Gauge.AbsoluteLaws
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A step matrix by clipping the section-evaluation relation

`cheap` builds a low-height matrix S agreeing, up to low rank, with a solution
of the relation `Rel` (input and output given by jets of the same section).
Apply absolute clipping to the joint jet map, parameterized by short sections
with shifts. Thus we only need the determinant estimate `DetCost` for the short
space; `WindowKit` controls the longer jets and the shifts. To make the joint
map injective, we include extra jets of all the short-section parameters.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover.Step

open MatrixApprox Arith Real
open scoped Classical

@[expose] public section
variable {k : Type} [Field k] {L : Line k} {A : Cover L}
    {I J : Type} {x y : k} {n m : ℕ}

def D (L : Line k) := L.d.natDegree+1

/-- A relation between a jet at x and a jet at y:
jointly evaluation of one section of degree ≤ n+D.
A solution of this relation in matrix form, column-by-column.
We allow arbitrary indexings of both fibers. -/
def Rel (u : I ≃ A.Fiber (.id k) x) (v : J ≃ A.Fiber (.id k) y)
    (S : Matrix (J × Fin m) (I × Fin n) k) : Prop :=
  ∀ i, ∃ a ∈ A.W (D L + (n : ℤ)),
    (∀ j : I × Fin n, A.jets x n a (u j.1, j.2) = if j = i then 1 else 0) ∧
    (∀ j : J × Fin m, A.jets y m a (v j.1, j.2) = S j i)

/-- Almost a solution. -/
def Almost [Fintype I] (u : I ≃ A.Fiber (.id k) x) (v : J ≃ A.Fiber (.id k) y)
    (r : ℝ) (S : Matrix (J × Fin m) (I × Fin n) k) : Prop :=
  ∃ T, Rel u v T ∧ LowRank r (S - T)

end

section
variable {L : Line qbar} (A : Cover L) {I J : Type} {x y : qbar}
    (u : I ≃ A.Fiber (.id qbar) x) (w : J ≃ A.Fiber (.id qbar) y) (n m : ℕ)

/-- Use copies of the short space to parameterize longer sections.
The clipping will work on this redundant domain. -/
abbrev V := Fin (n+1) → A.W (D L)

def pack : V A n →ₗ[qbar] A.W (D L + (n : ℤ)) :=
  ∑ i, A.Wpoly _ _ (Polynomial.X^i.val) (by simp; omega) ∘ₗ LinearMap.proj i

theorem pack_val (z : V A n) : (pack A n z : A) = ∑ i, A.t ^ i.val * (z i : A) := by
  simp [pack, LinearMap.sum_apply, t_eq]

theorem pack_surj : Function.Surjective (pack A n) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (A.frame.WBasis _).span_eq, Submodule.span_le]
  rintro _ ⟨⟨i,j⟩,rfl⟩
  let l : Fin (n+1) := ⟨min j.val n, by omega⟩
  let a : Fin (D L - (A.frame.wt i : ℤ) + 1).toNat :=
    ⟨j.val - l.val, by
      have := A.frame.wt_le i
      simp only [l]
      unfold D at *
      omega⟩
  refine ⟨Pi.single l (A.frame.WBasis (D L) ⟨i,a⟩), ?_⟩
  ext
  rw [pack_val, Finset.sum_eq_single l]
  · simp only [Pi.single_eq_same, Frame.WBasis_apply, ← mul_assoc, ← pow_add]
    rw [show l.val + a.val = j.val by simp [a, l]]
  · intro _ _ hk
    simp [hk]
  · simp

def p : V A n →ₗ[qbar] (I × Fin n → qbar) :=
  LinearMap.pi fun j => LinearMap.proj (u j.1,j.2) ∘ₗ A.Wjets _ x n ∘ₗ pack A n

theorem p_apply (z : V A n) (j : I × Fin n) :
    p A u n z j = A.jets x n (pack A n z) (u j.1,j.2) := rfl

theorem p_surj (hx : L.d.eval x ≠ 0) : Function.Surjective (p A u n) := by
  intro t
  obtain ⟨a,ha⟩ := A.frame.Wjets_surjective (m := D L + (n : ℤ)) (l := n) (A.isSplitting hx)
    (fun i => by have := A.frame.wt_le i; unfold D; omega) (fun j => t (u.symm j.1, j.2))
  obtain ⟨z,rfl⟩ := pack_surj A n a
  exact ⟨z, funext fun i => by simpa [p_apply, Wjets_apply] using congrFun ha (u i.1, i.2)⟩

abbrev Out (x : qbar) (J : Type) (n m : ℕ) :=
  (J × Fin m) ⊕ (Fin (n+1) × A.Fiber (.id qbar) x × Fin (D L+1))

def tiny (x : qbar) := A.Wjets (D L) x (D L+1)

theorem tiny_inj (hx : L.d.eval x ≠ 0) : Function.Injective (tiny A x) :=
  A.frame.Wjets_injective (A.isSplitting hx) (by omega)

def q (x : qbar) : V A n →ₗ[qbar] (Out A x J n m → qbar) :=
  LinearMap.pi <| Sum.elim
    (fun j => LinearMap.proj (w j.1,j.2) ∘ₗ A.Wjets _ y m ∘ₗ pack A n)
    (fun j => LinearMap.proj j.2 ∘ₗ tiny A x ∘ₗ LinearMap.proj j.1)

theorem q_inl (z : V A n) (j : J × Fin m) :
    q A w n m x z (.inl j) = A.jets y m (pack A n z) (w j.1,j.2) := rfl

theorem q_inr (z : V A n) (j) :
    q A w n m x z (.inr j) = tiny A x (z j.1) j.2 := rfl

theorem q_inj (hx : L.d.eval x ≠ 0) : Function.Injective (q A w n m x) := by
  intro z z' h
  exact funext fun i => tiny_inj A hx (funext fun j => congrFun h (.inr (i,j)))

open Gauge

def price (v : Emb qbar) (z : V A n) :=
  max (Gauge.sup v (p A u n z)) (Gauge.sup v (q A w n m x z))

def base (x : qbar) (v : Emb qbar) (a : A.W (D L)) :=
  Gauge.sup v (tiny A x a)

theorem good_base (hx : L.d.eval x ≠ 0) : Good (base A x) :=
  good_sup.comp (tiny_inj A hx)

theorem good_max [Finite I] [Finite J] {W : Type} [AddCommGroup W] [Module qbar W]
    (f : W →ₗ[qbar] (I → qbar)) (g : W →ₗ[qbar] (J → qbar)) (hg : Function.Injective g) :
    Good (fun v : Emb qbar => fun z => max (Gauge.sup v (f z)) (Gauge.sup v (g z))) := by
  let G : W →ₗ[qbar] (I ⊕ J → qbar) :=
    LinearMap.pi <| Sum.elim (fun i => LinearMap.proj i ∘ₗ f) (fun j => LinearMap.proj j ∘ₗ g)
  have hG : Function.Injective G := fun _ _ e => hg (funext fun j => congrFun e (.inr j))
  convert (good_sup (P := Emb qbar)).comp hG using 1
  funext v z
  apply le_antisymm
  · apply max_le
    · exact Gauge.sup_le (sup_nonneg ..) fun i => le_sup v (G z) (.inl i)
    · exact Gauge.sup_le (sup_nonneg ..) fun i => le_sup v (G z) (.inr i)
  · refine Gauge.sup_le ((sup_nonneg ..).trans (le_max_left ..)) ?_
    rintro (i|j)
    · exact (le_sup v (f z) i).trans (le_max_left ..)
    · exact (le_sup v (g z) j).trans (le_max_right ..)

variable [Fintype I] [Fintype J]

theorem good_price (hx : L.d.eval x ≠ 0) : Good (price A u w n m) :=
  good_max _ _ (q_inj A w n m hx)

omit [Fintype I] [Fintype J] in
theorem price_single (hm : m ≤ n) {v : Emb qbar} {l : ℝ}
    (hx : A.Window x v l) (hy : A.Window y v l)
    (a : A.W (D L)) (i : Fin (n+1)) :
    price A u w n m v (Pi.single i a) ≤
      exp ((2 * D L + 2 * (n : ℝ) + 1) * l) * base A x v a := by
  let s := pack A n (Pi.single i a)
  have h0 : (s : A) = A.t^i.val * (a : A) := by
    rw [pack_val, Finset.sum_eq_single i]
    · simp
    · intro _ _ h; simp [h]
    · simp
  have hb : 0 ≤ base A x v a := sup_nonneg ..
  have hj {c : qbar} (hc : A.Window c v l) {k : ℕ} (hk : k ≤ n) (j) :
      v.abv (A.jets c k s j) ≤ exp ((2 * D L + 2 * (n : ℝ) + 1) * l) * base A x v a := by
    have hs : (s : A) ∈ A.W ((D L+n : ℕ) : ℤ) := by push_cast; exact s.property
    refine (hc.jets_le hs k j).trans ?_
    rw [show (2 * D L + 2 * (n : ℝ) + 1) * l =
      ((D L+n : ℕ) + (n : ℝ)) * l + (D L + 1 : ℝ) * l by push_cast; ring, exp_add, mul_assoc]
    refine mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by gcongr) hx.nonneg)) ?_ (spectral_nonneg ..) (exp_nonneg _)
    rw [h0]
    exact (spectral_t_pow_mul_le _ a.property.1 _).trans <|
      hx.bound a.property hb (le_sup v (tiny A x a))
  have hpos := mul_nonneg (exp_nonneg ((2 * D L + 2 * (n : ℝ) + 1) * l)) hb
  apply max_le <;> apply Gauge.sup_le hpos
  · exact fun j => hj hx le_rfl (u j.1, j.2)
  rintro (j|⟨j,t⟩)
  · exact hj hy hm (w j.1, j.2)
  rw [q_inr]
  dsimp only
  rcases eq_or_ne j i with rfl|hne
  · rw [Pi.single_eq_same]
    exact (le_sup v (tiny A x a) t).trans (le_mul_of_one_le_left hb <|
      one_le_exp (mul_nonneg (by positivity) hx.nonneg))
  · simpa [hne] using hpos

open Module (finrank)

local instance : Module.Finite qbar (A.W (D L)) := A.frame.finite_W _

theorem finrank_V :
    (n+1) * A.deg ≤ finrank qbar (V A n) ∧
    finrank qbar (V A n) ≤ (n+1) * (A.deg * (D L + 1)) := by
  have h : A.deg ≤ finrank qbar (A.W (D L)) := by
    rw [A.frame.finrank_W]
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (g := fun i => (D L - (A.frame.wt i : ℤ) + 1).toNat) (f := fun _ => 1)
      (fun i _ => by have := A.frame.wt_le i; unfold D; omega)
  rw [Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  refine ⟨by gcongr, Nat.mul_le_mul_left _ ?_⟩
  simpa using A.frame.finrank_W_le (D L)

theorem cost_price (hm : m ≤ n) (hx : L.d.eval x ≠ 0)
    {l : Emb qbar → ℝ} (hl : Light l)
    (wx : ∀ v, A.Window x v (l v)) (wy : ∀ v, A.Window y v (l v))
    {H : ℝ} (hH : 0 ≤ H)
    (hd : RCost.jetCost A x (D L) (D L+1) ≤ A.deg * H) :
    cost (price A u w n m) ≤ finrank qbar (V A n) *
      (H + (log (n+1) + (2 * D L + 2 * (n : ℝ) + 1) * mean l)) := by
  have gp := good_price A u w n m hx
  have gb := good_base A hx
  refine (gp.cost_le_add gb.copies
    ((light_arch (log (Fintype.card (Fin (n+1))))).add
      (hl.const_mul (2 * D L + 2 * (n : ℝ) + 1)))
    (fun v z => (gb.seminorm v).bound_on_copies (gp.seminorm v)
      LinearMap.id (price_single A u w n m hm (wx v) (wy v)) z)).trans ?_
  rw [mean_add (light_arch _) (hl.const_mul _), mean_arch, mean_mul _ hl,
    Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  conv_rhs => rw [mul_add]
  apply add_le_add_left
  refine gb.cost_copies.1.trans ?_
  rw [Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
  rw [← mul_assoc, ← Nat.cast_mul]
  gcongr
  exact (finrank_V A n).1

theorem clip [AbsoluteClip.{0,0,0}] (hx : L.d.eval x ≠ 0)
    {δ H r : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hH : 0 ≤ H)
    (hc : cost (price A u w n m) ≤ finrank qbar (V A n) * H)
    (hr : δ * finrank qbar (V A n) ≤ r) :
    ∃ S : Matrix (J × Fin m) (I × Fin n) qbar, Almost u w r S ∧
      affineHeight (fun i : _ × _ => S i.1 i.2) ≤
        100 * (H + log ((finrank qbar (V A n) : ℝ) + 1) + 1) / δ := by
  obtain ⟨C,B,hC,hB,h⟩ := AbsoluteClip.graph (p A u n) (q A w n m x)
    (p_surj A u n hx)
    (fun _ _ hz => q_inj A w n m hx (hz.trans (map_zero _).symm))
    hδ hδ' hH hc
  refine ⟨B.submatrix Sum.inl id, ⟨C.submatrix Sum.inl id, fun i => ?_, ?_⟩, ?_⟩
  · obtain ⟨z,hp,hq⟩ := hC (Pi.single i 1)
    refine ⟨pack A n z, (pack A n z).property, fun j => ?_, fun j => ?_⟩
    · rw [← p_apply, hp, Pi.single_apply]
    · rw [← q_inl, hq]
      simp
  · exact LowRank.submatrix (show LowRank r (B - C) from hB.trans hr) Sum.inl id
  · exact le_trans (affineHeight_comp_le (Set.finite_range (fun i : _ × _ => B i.1 i.2))
      (Prod.map Sum.inl id)) h

lemma loss_ineq {l B C d t M : ℝ}
    (hl : 1 ≤ l) (hB : 1 ≤ B) (hC : 1 ≤ C) (hd : 0 ≤ d)
    (ht : 1 ≤ t) (hM : M ≤ B * l) :
    C * l + (log (2*t+1) + (2*d + 2*(2*t) + 1) * M) ≤
      (C + (2 + (2*d + 5) * B)) * (t*l) := by
  conv_rhs => rw [add_mul, add_mul]
  refine add_le_add (by gcongr; exact le_mul_of_one_le_left (by positivity) ht)
    (add_le_add ?_ ?_)
  · refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    nlinarith only [hl, ht]
  · refine (mul_le_mul_of_nonneg_left hM (by positivity)).trans ?_
    rw [show (2*d + 5)*B*(t*l) = (2*d+5)*t*(B*l) by ring]
    gcongr
    nlinarith only [hd,ht]

lemma clip_ineq {d a b v t h e : ℝ}
    (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v)
    (ht : 1 ≤ t) (he : 0 < e)
    (hl : 1 ≤ log (a+b+2))
    (hdim : v ≤ (2*t+1)*(a*(d+1))) :
    e / (3*(d+1)) * v ≤ a * (e*t) ∧
    100 * (h * (t * log (a+b+2)) + log (v+1) + 1) / (e / (3*(d+1))) ≤
      (100 * (h + (3*(d+1)+2)) * (3*(d+1))) * t * log (a+b+2) / e := by
  have hv' : v ≤ a * (3*(d+1)*t) :=
    hdim.trans <| by
      rw [show a * (3*(d+1)*t) = (3*t)*(a*(d+1)) by ring]
      gcongr
      linarith only [ht]
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left hv' he.le).trans ?_
    exact le_of_eq (by ring)
  have e1 : 1 ≤ 3*(d+1)*t := one_le_mul_of_one_le_of_one_le (by linarith only [hd]) ht
  have hv1 : v+1 ≤ (a+b+2)*(3*(d+1)*t) := by
    rw [add_mul,add_mul]
    nlinarith only [hv',hb,e1]
  have hv2 := log_le_log (by positivity) hv1
  rw [log_mul (by positivity) (by positivity)] at hv2
  rw [div_div_eq_mul_div]
  rw [show (100 * (h + (3*(d+1)+2)) * (3*(d+1))) * t * log (a+b+2) =
    100 * ((h + (3*(d+1)+2)) * (t * log (a+b+2))) * (3*(d+1)) by ring]
  gcongr 3
  nlinarith only [hv2, log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one e1), ht, hl, e1]

/-- A low joint-height matrix that almost solves the relation. -/
public theorem cheap [WindowKit] [RCost.DetCost] [AbsoluteClip.{0,0,0}]
    (L : Line qbar) (x y : qbar) (hx : L.d.eval x ≠ 0) (hy : L.d.eval y ≠ 0) :
    ∃ C : ℝ,
    ∀ {A T : Cover L} {I J : Type} [Fintype I] [Fintype J],
      0 < A.deg → A.SplitBy T → T.Regular →
      ∀ (u : I ≃ A.Fiber (.id qbar) x) (w : J ≃ A.Fiber (.id qbar) y)
      (m : ℕ), 1 ≤ m → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∃ S : Matrix (J × Fin m) (I × Fin (2*m)) qbar,
        Almost u w (A.deg * (ε*m)) S ∧
        affineHeight (fun i : _ × _ => S i.1 i.2) ≤
          C * m * log (A.deg + T.deg + 2) / ε := by
  obtain ⟨B,hB,f⟩ := WindowKit.family L {x,y}
  obtain ⟨C,hC,g⟩ := RCost.DetCost.spec L x hx
  let h := C + (2 + (2*(D L : ℝ)+5)*B)
  refine ⟨100*(h+(3*((D L:ℝ)+1)+2))*(3*(D L+1 : ℝ)),
    fun {A T I J} _ _ ha hs hT u w m hm ε he he' => ?_⟩
  obtain ⟨l,hl,_,hw⟩ := f T.deg
  let l₀ := log (A.deg + T.deg + 2)
  have h₀ : 1 ≤ l₀ :=
    (le_log_iff_exp_le (by positivity)).mpr <|
      exp_one_lt_three.le.trans (by exact_mod_cast (show 3 ≤ _ by omega))
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hc := cost_price A u w (2*m) m (by omega) hx hl.light
    (hw x (by simp) hx (hs.budget hT)) (hw y (by simp) hy (hs.budget hT))
    (H := C*l₀) (by positivity)
    ((g A T hs hT _ le_rfl (by omega) _ le_rfl (by omega)).trans <|
      le_of_eq (by dsimp [l₀]; ring))
  rw [Nat.cast_mul, Nat.cast_ofNat] at hc
  have hc' := hc.trans (mul_le_mul_of_nonneg_left
    (loss_ineq h₀ hB hC (by positivity) hm' (hl.cost.trans (by dsimp [l₀]; gcongr; simp)))
    (by positivity))
  obtain ⟨hr,hf⟩ := clip_ineq (h := h) (d := D L)
    (v := finrank qbar (V A (2*m)))
    (by positivity) (by positivity) (by positivity) (by positivity) hm' he h₀
    (by exact_mod_cast (finrank_V A (2*m)).2)
  obtain ⟨S,hS,hS'⟩ := clip A u w (2*m) m hx (by positivity)
    (div_le_one_of_le₀ (he'.trans (by linarith only [Nat.cast_nonneg (α := ℝ) (D L)]))
      (by positivity)) (by positivity) hc' hr
  exact ⟨S,hS,hS'.trans hf⟩
end

section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {L : Line k} {A : Cover L}
    {I J : Type} [Fintype I] {x y : k} {n m : ℕ}
    {u : I ≃ A.Fiber (.id k) x} {w : J ≃ A.Fiber (.id k) y}
    {S T : Matrix (J × Fin m) (I × Fin n) k}

/-- Any two solutions of the relation differ by low rank, by bounding
the dimension of sections with zero jets on the first half. -/
public theorem Rel.rank (h : Rel u w S) (h' : Rel u w T) (hx : L.d.eval x ≠ 0) :
    LowRank (A.deg * (D L + (1 : ℝ))) (S - T) := by
  let f := A.Wshift x n (le_of_eq (add_comm (n : ℤ) (D L)))
  let g : A.W (D L) →ₗ[k] (J × Fin m → k) :=
    LinearMap.pi fun j => LinearMap.proj (w j.1,j.2) ∘ₗ A.Wjets _ y m ∘ₗ f
  have hg : Submodule.span k (Set.range (S - T).col) ≤ LinearMap.range g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨a,ha,ha₁,ha₂⟩ := h i
    obtain ⟨b,hb,hb₁,hb₂⟩ := h' i
    let c : A.W (D L + (n : ℤ)) := ⟨a-b, sub_mem ha hb⟩
    have hc : c ∈ LinearMap.range f := by
      rw [← A.frame.ker_Wjets (A.isSplitting hx) (add_comm _ _), LinearMap.mem_ker]
      refine funext ?_
      rintro ⟨p,l⟩
      obtain ⟨j,rfl⟩ := u.surjective p
      change A.jets x n (a-b) (u j,l) = 0
      rw [map_sub, Pi.sub_apply, ha₁ (j,l), hb₁ (j,l), sub_self]
    obtain ⟨d,hd⟩ := hc
    refine ⟨d, funext fun j => ?_⟩
    change A.jets y m (f d) (w j.1,j.2) = S j i - T j i
    rw [hd]
    simp [c, ha₂, hb₂]
  rw [LowRank, Matrix.rank_eq_finrank_span_cols, ← Nat.cast_one, ← Nat.cast_add,
    ← Nat.cast_mul, Nat.cast_le]
  have := A.finite_W (D L)
  refine (Submodule.finrank_mono hg).trans (g.finrank_range_le.trans ?_)
  simpa using A.frame.finrank_W_le (D L)

public theorem Almost.rank {r : ℝ} (h : Almost u w r S) (h' : Rel u w T)
    (hx : L.d.eval x ≠ 0) :
    LowRank (r + A.deg * (D L + (1 : ℝ))) (S - T) := by
  obtain ⟨S',h₀,h₁⟩ := h
  rw [← sub_add_sub_cancel S S' T]
  exact h₁.add (h₀.rank h' hx)

end
end OAI.NumberTheory.Transcendence.Curves.Cover.Step
