module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Bridge.Descent
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Split
import OAI.NumberTheory.Langlands.ULPlan.TotalJump
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Meal
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Primed.Reserve
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# From one descent to all at the same high asynchronous fare

By movement at fixed charge and a battery-doubling argument. We won't use continuity
in the doubling step: it is a literal summand calculation.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

private lemma plus_totalMap {I : Type} {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)]
    (P : ULPlan U C) [Serre.Available.{0}]
    {X Y : ∀ i, C i} (f g : ∀ i, Mor (X i) (Y i)) :
    P.totalMap X Y f + P.totalMap X Y g =
      P.totalMap X Y (fun i => f i + g i) := by
  unfold ULPlan.totalMap
  split
  · rw [ULPlan.map_add, Mor.add_seq, Mor.seq_add]
  · rw [add_zero]

private lemma split_mat {B : Bench} (R : Graded B.N Grade)
    {p q : Pkt B.N Grade} {d : Grade}
    (hp : ∀ i, (p.term i).g = d) (hq : ∀ i, (q.term i).g = d)
    (h : ∑ i, B.rank (q.term i).aux ≤ 2 * (∑ i, B.rank (p.term i).aux)) :
    ∃ (f g : Mat R B.A p q) (j k : Mat R B.A q p),
      j.seq f + k.seq g = Mat.id _ _ _ := by
  have hp' : ∀ i, ((p.plus p).term i).g = d :=
    fun i => by cases i <;> exact hp _
  have h' : ∑ i, B.rank (q.term i).aux ≤ ∑ i, B.rank ((p.plus p).term i).aux := by
    rw [two_mul] at h
    exact h.trans_eq (Fintype.sum_sum_type (fun i : p.idx ⊕ p.idx =>
      B.rank ((p.plus p).term i).aux)).symm
  obtain ⟨u,v,_,_,e⟩ := Straight.split R hq hp' ⟨1,le_top⟩ h'
  refine ⟨(Mat.inl _ _ _ _).seq v, (Mat.inr _ _ _ _).seq v,
    u.seq (.fst _ _ _ _), u.seq (.snd _ _ _ _), ?_⟩
  rw [Mat.seq_assoc u, Mat.seq_assoc u, ← Mat.seq_add]
  rw [← Mat.seq_assoc (Mat.fst _ _ _ _), ← Mat.seq_assoc (Mat.snd _ _ _ _),
    ← Mat.add_seq, Mat.plus_total, Mat.id_seq, e]

namespace Bridge

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {x : Lot K I} {y : Lot K J}
variable {q : Qty} {w : I → Qty} {d : I → Marker} {c : ℝ}
variable {a : Batch x.M.N} {b : Batch y.M.N}
variable {a' : Batch x.M.N} {b' : Batch y.M.N}
variable {B : Bight x y} (G : Bridge B) (X : Geo x) (Y : Geo y)

variable [GeneralizedBooleanAlgebra Z]
variable {G} {z : Z} {r : Chest y Z} {W : Qty → Prop} {c' : ℝ}

include X Y

lemma Descends.split (R : Live y.hedge.st r W) (wh : W q)
    (u : Ship x q a w d c) (u' : Ship x q a' w d c')
    (h : G.Descends r z q a)
    (sm : ∀ᶠ i in x.U.f, weight x.M a' i ≤ 2 * weight x.M a i ∧
      ∃ g, (∀ l, ((a i).term l).g = g) ∧ (∀ l, ((a' i).term l).g = g)) :
    G.Descends r z q a' := by
  have annual : ∃ (f g : Tape x.M a a') (j k : Tape x.M a' a), ∀ᶠ i in x.U.f,
      (j.val i).seq (f.val i) + (k.val i).seq (g.val i) = Mat.id _ _ _ := by
    let P (i : I) := weight x.M a' i ≤ 2 * weight x.M a i ∧
      ∃ g, (∀ l, ((a i).term l).g = g) ∧ (∀ l, ((a' i).term l).g = g)
    have ex (i : I) (h : P i) :
        ∃ (f g : Mat (x.M.R i) (x.M.bench i).A (a i) (a' i)) (j k : Mat _ _ _ _),
          j.seq f + k.seq g = Mat.id _ _ _ := by
      obtain ⟨l,_,v,v'⟩ := h
      exact split_mat _ v v' l
    choose! f g j k e using ex
    exact ⟨f,g,j,k,sm.mono (fun i => e i)⟩
  obtain ⟨f,g,j,k,e⟩ := annual
  refine h.double X Y R wh u u' (f := f) (g := g) (j := j) (k := k) ?_
  rw [← mealMap_seq _ _ (X.holds u), ← mealMap_seq _ _ (X.holds u), ← mealMap_id]
  unfold mealMap
  rw [plus_totalMap]
  apply ULPlan.totalMap_congr
  filter_upwards [e] with i hi
  unfold Tape.map
  rw [← Bench.Eye.map_add, ← Machine.fire_add]
  exact congrArg (fun m => (x.v.lamp i).eye.map (x.M.fire i m)) hi

end Bridge

open Stereo

private lemma grow (P : ℝ → Prop) (step : ∀ {c c' : ℝ}, 0 < c → 0 < c' →
    c' ≤ 2 * c → P c → P c') {c d : ℝ} (c0 : 0 < c) (d0 : 0 < d) (p : P c) : P d := by
  have dbl (n : ℕ) : P (2 ^ n * c) := by
    induction n with
    | zero => simpa using p
    | succ n ih => rw [pow_succ',mul_assoc]; exact step (by positivity) (by positivity) le_rfl ih
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (d/c) (show (1:ℝ) < 2 by norm_num)
  exact step (by positivity) d0
    (((div_lt_iff₀ c0).mp hn).le.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
    (dbl n)

variable [Serre.Available.{0}] [Coast]
variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {S : Theme I} {x : Years K S}
variable {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {m : S.Records}

variable {J Z : Type} [GeneralizedBooleanAlgebra Z] {y : Lot K J}
variable {B : Bight (x.harbor U F m) y} {G : Bridge B} (Y : Geo y)

include Y

theorem Bridge.Descends.high (hx : Primed U p s F m) {q : Qty}
    {z : Z} {r : Chest y Z} {lo hi : Qty → Prop} {t : Twin}
    (R : Live y.hedge.st r lo) (A : Async y.hedge.st t r hi) (l : lo q) (h : hi q)
    {a b} {c₀ c₁ : ℝ} (pos : 0 < c₀)
    (u : Carrier (x.harbor U F m) q c₀ a) (v : Carrier (x.harbor U F m) q c₁ b)
    (k : G.Descends r z q a) : G.Descends r z q b := by
  by_cases cp : 0 < c₁
  swap
  · obtain ⟨_,_,sv⟩ := v
    exact Bridge.descends_zero hx.geo sv cp
  have white : F.White q := by obtain ⟨_,_,su⟩ := u; exact su.white
  obtain ⟨d,_,f⟩ := hx.focal
  obtain ⟨w,fw,_⟩ := f q white
  let P (c : ℝ) := ∃ t, Carrier (x.harbor U F m) q c t ∧ G.Descends r z q t
  have step {c c' : ℝ} (p : 0 < c) (p' : 0 < c') (le : c' ≤ 2 * c) : P c → P c' := by
    rintro ⟨_,u,k⟩
    obtain ⟨a,e,_,sa⟩ := hx.pump fw p.le
    obtain ⟨b,e',_,sb⟩ := hx.pump fw p'.le
    refine ⟨_,⟨_,_,sb⟩,?_⟩
    have ka := k.move hx.geo Y hx.punt A h u ⟨_,_,sa⟩
    refine ka.split hx.geo Y R l sa sb ?_
    filter_upwards [e,e'] with i ei ei'
    refine ⟨?_, deg (w i), fun _ => rfl, fun _ => rfl⟩
    change weight (x.machine m) (.word w (fun i => (x i).wires (b i))) i ≤
      2 * weight (x.machine m) (.word w (fun i => (x i).wires (a i))) i
    rw [weight_word, weight_word]
    change (x i).rank (b i) ≤ 2 * (x i).rank (a i)
    rw [← ei', ← ei, ← mul_assoc] at le
    exact le_of_mul_le_mul_right le ((m.station U F).unit_pos _ _)
  obtain ⟨_,s,f⟩ := grow P step pos cp ⟨_,u,k⟩
  exact f.move hx.geo Y hx.punt A h s v

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
