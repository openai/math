module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LongView
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Tensor clearing of a would-be quotient
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Scores
open Shadow

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {V : Type} {P : Pool V}

/-- Can detect a pole after tensoring with a nonzero factor of finite depth. -/
class Torch (d : Model k P) (s : Scores A d.R) : Prop where
  lit {x y i j} : x ∈ d.onWord i → y ∈ d.onWord j → Disjoint i j →
    s.rat x → s.rat y → ∀ p : G.Pt, 0 ≤ s.depth (A.inc p) y →
    s.depth (A.inc p) y < ⊤ → 0 ≤ s.depth (A.inc p) (x*y) → s.depth (A.inc p) x ≠ ⊥

variable {d : Model k P} {s : Scores A d.R} [Torch d s]

instance (R : G.Region) : Torch d (s.restrict R) where
  lit ax by' dis hx hy p := Torch.lit (s := s) ax by' dis hx hy p.val

variable [Play d s] [s.Regular] [s.LongView]

/-- Enough power of `g` to clear `w` *after* tensoring with an
independent factor, tangent unit at p. -/
def Fuel (d : Model k P) (s : Scores A d.R) (w g : d.R) (p : A.Pt) : Prop :=
  ∃ m : ℕ, ∃ y i j, w * g^m ∈ d.onWord i ∧ y ∈ d.onWord j ∧ Disjoint i j ∧
    s.Strict y ∧ s.Strict (w * g^m * y) ∧ IsUnit (s.tan p y)

omit [Torch d s] in
private theorem bounded {y} (h : s.Strict y) (r : IsUnit y) (p : G.Pt) :
    ∃ t : ℝ, ∀ᶠ q in 𝓝 p, s.depth (A.inc q) y < t := by
  have rank : 0 < s.rank y := (s.rank_eq_one.mpr r).symm ▸ zero_lt_one
  obtain ⟨t,tp,qt⟩ := ((eventually_gt_atTop 0).and
    ((s.tendsto_rank (h.strictAt (A.inc p))).eventually (lt_mem_nhds rank))).exists
  have c : Continuous (fun q => s.q (A.inc q) t y) :=
    (Regular.cont h.rat).comp_continuous (f := fun q => (q,t))
      (continuous_id.prodMk continuous_const) (fun _ => h.strictAt _)
  exact ⟨t, ((c.tendsto p).eventually (lt_mem_nhds qt)).mono fun q pos =>
    lt_of_not_ge ((s.q_zero_iff (h.strictAt _) tp).not.mp pos.ne')⟩
variable [s.Compactifies] {w g : d.R} (hw : s.rat w) (hg : s.Strict g)
  (cont : Continuous A.inc) (prop : Tendsto A.inc (cocompact _) (cocompact _))
include hw hg cont prop

private theorem light {p} (h : Fuel d s w g (A.inc p)) :
    let Q (m : ℕ) q := 0 ≤ s.depth (A.inc q) (w*g^m)
    (∃ m, ∀ᶠ q in 𝓝 p, Q m q) ∧
    (∃ m, ∀ᶠ q in cocompact _, Q m q) ∧
    (∀ r (ε : ℝ), 0 < ε → (∀ᶠ q in 𝓝 r, ε ≤ s.depth (A.inc q) g) →
      ∃ m, ∀ᶠ q in 𝓝 r, Q m q) := by
  intro Q
  obtain ⟨m,y,i,j,a,b,e,hy,xy,test⟩ := h
  have unit := s.isUnit_of_tan (hy.strictAt _) test
  have pos {q} (fin : s.depth (A.inc q) y < ⊤) :
      0 ≤ s.depth (A.inc q) (w*g^m) + s.depth (A.inc q) y := by
    have r := s.mul.rat hw (s.rat_pow hg.rat m)
    have bound := Torch.lit a b e r hy.rat q (hy.ok _) fin (xy.ok _)
    rw [← (s.tensorPair a b e).depth _ r hy.rat bound
      (EReal.bot_lt_zero.trans_le (hy.ok _)).ne']
    exact xy.ok _
  have key (q) (n : 0 < s.q (A.inc q) 0 y) : Q m q := by
    rw [← s.rank_tan (hy.strictAt _)] at n
    have z : s.depth (A.inc q) y = 0 := s.depth_eq_zero (hy.strictAt _) (fun h => (n.trans_eq (by rw [h, s.rank_zero])).false)
    simpa [z] using pos (z.trans_lt EReal.zero_lt_top)
  refine ⟨⟨m, ?_⟩, ⟨m, ?_⟩, fun r ε εp near => ?_⟩
  · have n : 0 < s.q (A.inc p) 0 y := by
      rw [← s.rank_tan (hy.strictAt _), s.rank_eq_one.mpr test]
      exact zero_lt_one
    exact ((((s.continuous_q0 hy).tendsto _).comp
      (cont.tendsto p)).eventually (lt_mem_nhds n)).mono key
  · have n : 0 < s.rank y := by rw [s.rank_eq_one.mpr unit]; exact zero_lt_one
    exact (((s.tendsto_q0 hy).comp prop).eventually (lt_mem_nhds n)).mono key
  obtain ⟨t,qt⟩ := bounded hy unit r
  obtain ⟨n,tn⟩ := exists_lt_nsmul εp t
  refine ⟨m+n, (near.and qt).mono fun q ⟨l,u⟩ => ?_⟩
  have ht : t ≤ s.depth (A.inc q) (g ^ n) := by
    apply (EReal.coe_le_coe tn.le).trans
    rw [EReal.coe_nsmul]
    exact (nsmul_le_nsmul_right l n).trans (s.depth_pow _ hg.rat n)
  dsimp only [Q]
  rw [pow_add, ← mul_assoc]
  exact (pos (u.trans (EReal.coe_lt_top t))).trans
    ((add_le_add_right (u.le.trans ht) _).trans
      (s.mul.depth _ (s.mul.rat hw (s.rat_pow hg.rat m)) (s.rat_pow hg.rat n)))

theorem burn (surj : Function.Surjective A.inc) (U : Set G.Pt) (ne : U.Nonempty)
    (fuel : ∀ p ∈ U, Fuel d s w g (A.inc p))
    (cold : ∀ p ∉ U, ∃ ε : ℝ, 0 < ε ∧ (∀ᶠ q in 𝓝 p, ε ≤ s.depth (A.inc q) g)) :
    ∃ n : ℕ, s.Strict (w * g^n) := by
  let Q (m : ℕ) q := 0 ≤ s.depth (A.inc q) (w*g^m)
  obtain ⟨p,hp⟩ := ne
  obtain ⟨-, ⟨m,t⟩,h⟩ := light hw hg cont prop (fuel p hp)
  obtain ⟨K,c,t⟩ := mem_cocompact.mp t
  have loc (r) : ∃ n, ∀ᶠ q in 𝓝 r, Q n q := by
    by_cases i : r ∈ U
    · exact (light hw hg cont prop (fuel r i)).1
    obtain ⟨_,a,b⟩ := cold r i
    exact h r _ a b
  have mono {m n} (l : m ≤ n) (p) (h : Q m p) : Q n p := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
    dsimp only [Q]
    rw [pow_add, ← mul_assoc]
    exact (add_nonneg h ((hg.pow r).ok _)).trans (s.mul.depth _
      (s.mul.rat hw (s.rat_pow hg.rat _)) (s.rat_pow hg.rat _))
  have cov : ∃ n, ∀ p ∈ K, Q n p := by
    refine c.induction_on (p := fun E => ∃ n, ∀ p ∈ E, Q n p) ⟨0,by simp⟩ ?_ ?_ ?_
    · rintro _ _ sub ⟨n,d⟩; exact ⟨n,fun _ h => d _ (sub h)⟩
    · rintro _ _ ⟨m,a⟩ ⟨n,b⟩
      exact ⟨max m n,fun _ h => h.elim
        (fun hp => mono (le_max_left ..) _ (a _ hp))
        (fun hp => mono (le_max_right ..) _ (b _ hp))⟩
    · intro r _
      obtain ⟨n,h⟩ := loc r
      exact ⟨{q | Q n q}, nhdsWithin_le_nhds h,n,fun _ h => h⟩
  obtain ⟨n,k⟩ := cov
  refine ⟨max m n,s.mul.rat hw (s.rat_pow hg.rat _), fun q => ?_⟩
  obtain ⟨u,rfl⟩ := surj q
  by_cases b : u ∈ K
  · exact mono (le_max_right ..) _ (k _ b)
  · exact mono (le_max_left ..) _ (t b)

end OAI.NumberTheory.Langlands.FundamentalCurve.Scores
