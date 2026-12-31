module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Turnstile
public import OAI.ArithmeticGeometry.Langlands.PairStair
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Press

/-!
# Frame bound for roller sheets

Translate sums against Book combinations, via common chain pages.
Use the finite stair estimate; the error comes from
  * precision of layouts times entropy size (by roller growth), and
  * repetition count times entropy rate times frame threshold (by
    per-word rate tending to zero).

-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open ArithmeticGeometry.Langlands

section Pages

variable {P : Paper} {I : Tags}
variable {p q a b : Read P I}

lemma four (hp : p ≤ q) (hq : q ≤ a) (ha : a ≤ b) :
    ∃ (s : Press P I) (x y z w : s.Window),
      p = s.read x ∧ q = s.read y ∧ a = s.read z ∧ b = s.read w := by
  choose D fin page x y z w _ _ _ hx hy hz hw using fun n i =>
    Reading.exists_page_four (hp n i) (hq n i) (ha n i)
  exact ⟨⟨D, page⟩, x, y, z, w,
    funext fun n => funext (hx n), funext fun n => funext (hy n),
    funext fun n => funext (hz n), funext fun n => funext (hw n)⟩

lemma Press.ink_add (s : Press P I) (x y) (n i) :
    (s.ink x n i).add (s.ink y n i) = s.ink (x + y) n i :=
  Page.add_point ..

lemma Press.ink_scale (s : Press P I) (x) (k : ℕ) (n i) :
    (s.ink x n i).scale k = s.ink (k • x) n i := by
  unfold Press.ink
  rw [← Page.point_smul _ _ (Nat.cast_nonneg k), Nat.cast_smul_eq_nsmul]
  rfl

lemma Press.read_eq (s : Press P I) (x) (n i) :
    (s.read x n i).point = s.ink (s.mark x) n i :=
  congrFun (congrFun (s.ink_mark x).symm n) i

variable {T : Tube} (S : Sheet T P I) (u v : ℕ)

lemma Press.has_window (s : Press P I) (x) :
    s.Has S (S.ev (lit (s.read x))) (s.mark x) :=
  Press.has_lit Near.rfl

lemma Press.Has.near_of {s : Press P I} {x} {z : Pt T}
    (h : s.Has S z x) {y : Ink P I} (he : ∀ n i, y n i = s.ink x n i) :
    Near z (S.ev y) := by
  rw [show y = s.ink x from funext fun n => funext (he n)]
  exact h.near

lemma near_item (hp : p ≤ q) (hq : q ≤ a) :
    Near (S.ev (lit a) + (v • S.ev (lit q) + u • S.ev (lit p)))
      (S.ev fun n i => (a n i).point.add (stairFee u v (p n i) (q n i))) := by
  obtain ⟨s, x, y, z, _, rfl, rfl, rfl, _⟩ := four hp hq le_rfl
  rw [add_comm (v • _)]
  refine ((s.has_window S z).add (((s.has_window S x).smul u).add
    ((s.has_window S y).smul v))).near_of S ?_
  intro n i
  simp only [stairFee, Press.read_eq, Press.ink_scale, Press.ink_add]

lemma near_bill (d : StairSide) {m : ℕ} (hm : 1 ≤ m)
    (hp : p ≤ q) (hq : q ≤ a) (ha : a ≤ b) :
    Near (bill d m (S.ev (lit a)) (S.ev (lit b)) (v • S.ev (lit q) + u • S.ev (lit p)))
      (S.ev fun n i => (d.total m (a n i) (b n i)).add
        ((stairFee u v (p n i) (q n i)).scale m)) := by
  obtain ⟨s, x, y, z, w, rfl, rfl, rfl, rfl⟩ := four hp hq ha
  rw [add_comm (v • _)]
  have hf := (((s.has_window S x).smul u).add ((s.has_window S y).smul v)).smul m
  have hz := s.has_window S z
  have hw := s.has_window S w
  have cast : (m : ℝ) - 1 = ((m-1 : ℕ) : ℝ) := by rw [Nat.cast_sub hm, Nat.cast_one]
  cases d
  · refine (hw.add ((hz.smul (m-1)).add hf)).near_of S ?_
    intro n i
    simp only [stairFee, StairSide.total, cast, Press.read_eq, Press.ink_scale, Press.ink_add]
    rw [add_comm _ (s.mark w), add_assoc]
  · refine (hz.add ((hw.smul (m-1)).add hf)).near_of S ?_
    intro n i
    simp only [stairFee, StairSide.total, cast, Press.read_eq, Press.ink_scale, Press.ink_add]
    rw [add_assoc]

lemma near_item_along {J : Tags} {N : Sheet T P J} {f : Route J I}
    (h : N.Finer S f) {r : Read P J} (hp : p ≤ q) (hq : along f q ≤ r) :
    Near (N.ev (lit r) + (v • S.ev (lit q) + u • S.ev (lit p)))
      (N.ev fun n i => (r n i).point.add (stairFee u v (p n (f n i)) (q n (f n i)))) :=
  (Near.rfl.add (((h.near (budget_lit q)).smul v).add ((h.near (budget_lit p)).smul u))).trans
    (near_item N u v (p := along f p) (fun n i => hp n (f n i)) hq)

end Pages

open _root_.Filter Topology

lemma pr_sum_le_of {ι : Type} [Fintype ι] {T : Tube}
    {z y : Pt T} {x : ι → Pt T} (hz : Bd z)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n, ∑ i, pairing ((x i).run n) (z.run n) ≤
      pairing (y.run n) (z.run n) + e n * dist (z.run n) 0) :
    ∑ i, z ⬝ x i ≤ z ⬝ y := by
  simp only [pr_comm z]
  simp only [pr, ← map_sum]
  have he' := (sn_eq_zero _).mp (sn_zero_of_tendsto he)
  have hz' : sn (fun n => e n * dist (z.run n) 0) = 0 :=
    (sn_eq_zero _).mpr (he'.mul_limited hz)
  rw [← add_zero (sn fun n => pairing (y.run n) (z.run n)), ← hz', ← map_add]
  apply sn_mono
  intro n
  rw [Finset.sum_apply]
  exact h n

open Panel
attribute [local instance] ScoreReady.cat

public theorem rollFraming [ScoreReady] [BookAPI] [EvalAPI] [PairStair] :
    RollFraming := by
  intro P R X ι ft ne J I C D f hf K _ _ _ side a b line h p q hp hq v u z hz
  change R.Rig X J at C
  change ∀ i, R.Rig X (I i) at D
  change ∀ i, (D i).Arrow C (f i) at hf
  obtain ⟨k, s, _, h⟩ := h
  choose d ha hb h using h
  choose g hg h using h
  have hr (n) (i) (x) : ∃ y, dist y (g n (f i n x) i) ≤
      (((resChar K).val : ℝ) ^ (k+1))⁻¹ ∧
      (d n (f i n x)).along side (Word.redVec (s n) y) = line i n x := by
    obtain ⟨_, ⟨y, hy, hy'⟩, eq⟩ := h n _ i x rfl
    exact ⟨y, by rwa [dist_eq_norm], by rwa [hy.eq]⟩
  choose r hr line_r using hr
  have ab : a ≤ b := fun n j => by
    rw [← ha, ← hb]
    exact Stripe.base_le_full ..
  have lq (i) : along (f i) q ≤ line i := fun n x =>
    le_trans (hq n (f i n x)) (by rw [← line_r, ← ha]; exact Stripe.base_le_along ..)
  have item (i) := (near_item_along C.sheet u v ((D i).finer (hf i)) hp (lq i)).pr' hz
  have total := (near_bill C.sheet u v side (Fintype.card_pos (α := ι)) hp hq ab).pr' hz
  dsimp only
  simp only [Roller.atlas, item, total]
  obtain ⟨B, hB⟩ := R.calm (budget_lit b)
  have e1 : Tendsto (fun n => (R.pan n).rate * Nat.card (P.κ n) * k) atTop (𝓝 0) := by
    change Tendsto (fun n => (R.pan n).rate * P.count n * k) _ _
    simpa only [R.pan_rate, zero_mul] using R.decay.mul_const (k : ℝ)
  have e2 : Tendsto (fun n => R.η n * ((1+u+v) * R.rising B n)) atTop (𝓝 0) := by
    simpa only [mul_comm _ (R.η _), mul_assoc] using R.vanish B (1+u+v)
  apply pr_sum_le_of hz (tendsto_stairError K (Fintype.card ι) e1 e2)
  intro n
  let := C.finite n
  let : ∀ i, Finite (I i n) := fun i => (D i).finite n
  have calm : (R.pan n).Calm (fun j => (d n j).full.point) (R.rising B n) := by
    simp only [hb]
    exact hB n
  have qa (j) : q n j ≤ (d n j).base := by rw [ha]; exact hq n j
  have h := PairStair.full (R.pan n) side (d n) (r n) (a := fun i => f i n) (R.η_pos n)
    (C.fine₂ n) (fun i => (D i).fine₂ n) (fun i => (hf i n).mono (R.precision n))
    calm (hg n) (hr n) (hp n) qa (Nat.cast_nonneg u) (Nat.cast_nonneg v) (z.run n)
  simp only [line_r, ha, hb] at h
  exact h

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
