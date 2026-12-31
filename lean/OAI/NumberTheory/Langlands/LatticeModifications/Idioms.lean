module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Talk

/-!
# Invariance of gated payments

A comparison criterion between local speeches e.g. under change of
gauge, and when replacing intrinsic prices by polynomial presentations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Insertion

variable {J C A I : Type*} [Fintype A]
    [LinearOrder J] [LinearOrder C] [Fintype J] [Fintype C] [Nonempty C]

namespace Insertion.Grid
variable {G H : Grid J C} {τ : ℝ}

structure Through (G H : Grid J C) (τ : ℝ) : Prop where
  bid (j) : G.bid j = H.bid j
  moves j c : G.cost j c = H.cost j c ∨ G.bid j + τ < min (G.cost j c) (H.cost j c)

namespace Through

set_option linter.unusedSectionVars false

lemma symm (h : G.Through H τ) : H.Through G τ where
  bid _ := (h.bid _).symm
  moves j c := by rw [eq_comm,min_comm,← h.bid]; exact h.moves j c

lemma of_moves (m : 0 ≤ τ)
    (h : ∀ j c, G.cost j c = H.cost j c ∨
      G.bid j + τ < min (G.cost j c) (H.cost j c)) : G.Through H τ := by
  refine ⟨fun j => le_antisymm ?_ ?_,h⟩
  · obtain ⟨c,hc⟩ := H.best j
    rw [← hc]
    rcases h j c with e|lt
    · exact (G.bid_le ..).trans_eq e
    · exact (le_add_of_nonneg_right m).trans (lt.le.trans (min_le_right ..))

  · obtain ⟨c,hc⟩ := G.best j
    have : G.cost j c = H.cost j c := (h j c).resolve_right (not_lt.mpr
      ((min_le_left ..).trans (hc.le.trans (le_add_of_nonneg_right m))))
    rw [← hc,this]
    exact H.bid_le ..

lemma penalty (h : G.Through H τ) {d} (k : Knot J C d)
    (l : G.penalty k.colors * (d+1) ≤ τ) :
    G.penalty k.colors = H.penalty k.colors := by
  refine Finset.sum_congr rfl fun j hj => ?_
  refine congrArg (· / _) (Finset.sum_congr rfl (fun c hc => ?_))
  rw [← h.bid]
  have d' : (k.colors j).card ≤ d+1 :=
    (Finset.card_le_card (fun _ ha => (mem_colors _).mpr ⟨j,ha⟩)).trans k.chamber.card_le
  have t : G.cost j c - G.bid j ≤ τ :=
    (penalty_close hj hc).trans
      ((mul_le_mul_of_nonneg_left (by exact_mod_cast d') (G.penalty_nonneg ..)).trans l)
  rw [(h.moves j c).resolve_right (not_lt.mpr
    ((min_le_left ..).trans (sub_le_iff_le_add'.mp t)))]

end Through
end Insertion.Grid

namespace Link

variable {P : Dialect J C A I}

/-- What is used to glue heights in representations on joint valuation sites. -/
structure Soundings (P : Dialect J C A I) where
  pad : ℝ
  chunk : J → ℝ
  tip : Knot J C P.d → Tip ℝ

namespace Speech

def sounds (s : Speech A I) (P : Dialect J C A I) : Soundings P :=
  ⟨s.pad P,s.chunk P,s.tip P⟩


/-- The floor that clamps bills to the site/well. -/
def floor (s : Speech A I) (P : Dialect J C A I) :=
  min (s.gate P) s.cap

structure Echo (s t : Speech A I) (P : Dialect J C A I) : Prop where
  floor : s.floor P = t.floor P
  wide : ((P.shoulder ≤ s.cap ∧ s.box P) ∨ (P.shoulder ≤ t.cap ∧ t.box P)) →
    s.z = t.z ∧ (s.grid P).Through (t.grid P) P.τ

variable {s t : Speech A I} (f : P.Fit)
include f

namespace Good

/- Pad costs too are clipped to floor off box; allow synthetic
competitor with zero cost at the default vertex. -/
omit [LinearOrder J] [LinearOrder C] [Nonempty C] in
lemma pad_floor (g : s.Good P)
    (e : ¬ (P.shoulder ≤ s.cap ∧ s.box P)) :
    s.pad P = s.floor P := by
  apply min_eq_right
  by_contra! lt
  have l : P.shoulder ≤ P.offset + P.σ * P.bias s.z none := by
    rw [Dialect.shoulder,Dialect.offset,Simplex.bias,← mul_assoc P.σ,
      mul_comm (P.σ * _), ← show P.unit = P.σ * P.j from rfl, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg f.small_.sigma.le P.pos.le)
    have lo : ∑ _ : A, -P.D ≤ ∑ i, s.z i := Finset.sum_le_sum fun i _ => g.lo i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at lo
    rw [show Simplex.read s.z none = 0 from rfl]
    linarith only [f.depth, mul_le_mul_of_nonneg_left lo P.common.le,
      mul_le_mul_of_nonneg_right P.small (show 0 ≤ P.D by linarith only [f.depth])]

  apply e
  refine ⟨l.trans (lt.le.trans (min_le_right ..)), P.gate_box (v := none) ?_⟩
  have l' : _ ≤ s.gate P := lt.le.trans (min_le_left ..)
  have : P.bias s.z none ≤ P.gate s.z :=
    le_of_mul_le_mul_left (le_of_add_le_add_left l') f.small_.sigma
  linarith only [this,P.pos]

lemma chunk_floor (g : s.Good P)
    (e : ¬ (P.shoulder ≤ s.cap ∧ s.box P)) (j) :
    s.chunk P j = s.floor P := by
  refine min_eq_right ?_
  by_contra! lt
  refine e (g.within f j ?_)
  rw [chunk,min_eq_left lt.le]
  exact le_add_of_nonneg_right (by linarith only [f.κ])

end Good

private lemma rival_through {k : Knot J C P.d}
    (h : (s.grid P).Through (t.grid P) P.τ) (e : ¬ (s.tip P k).Flat) :
    s.rival P k = t.rival P k := by
  have pe := h.penalty k ((mul_le_mul_of_nonneg_right (discounted f e).1
    (show 0 ≤ (P.d:ℝ)+1 by positivity)).trans f.room)
  simp only [rival,raw,h.bid,pe]

omit f in
private lemma tip_congr (hc : s.chunk P = t.chunk P) {k : Knot J C P.d}
    (hr : ¬(s.tip P k).Flat ∨ ¬(t.tip P k).Flat → s.rival P k = t.rival P k) :
    s.tip P k = t.tip P k := by
  by_cases h : ¬(s.tip P k).Flat ∨ ¬(t.tip P k).Flat
  · rw [tip,tip,hr h,hc]
  push Not at h
  have ha : (s.tip P k).apex = (t.tip P k).apex :=
    congrArg (fun b : J → ℝ => ∑ j ∈ k.keep, b j) hc

  exact (Tip.mk.injEq ..).mpr ⟨ha,h.1.1.symm.trans (ha.trans h.2.1),
    h.1.2.symm.trans (ha.trans h.2.2)⟩

lemma Echo.eq (hs : s.Good P) (ht : t.Good P) (e : s.Echo t P) :
    s.sounds P = t.sounds P := by
  rw [sounds,sounds,Soundings.mk.injEq]
  by_cases h : (P.shoulder ≤ s.cap ∧ s.box P) ∨ (P.shoulder ≤ t.cap ∧ t.box P)
  · obtain ⟨z,q⟩ := e.wide h
    have c : s.chunk P = t.chunk P := by
      funext j
      simp only [chunk,raw,q.bid]
      exact congrArg _ e.floor
    refine ⟨?_,c,funext fun k => tip_congr c (Or.rec (rival_through f q) (fun h' =>
      (rival_through f q.symm h').symm))⟩
    simp only [pad,z]
    exact congrArg _ e.floor
  rw [not_or] at h
  have c : s.chunk P = t.chunk P := by
    funext j
    rw [hs.chunk_floor f h.1,ht.chunk_floor f h.2,e.floor]
  rw [hs.pad_floor f h.1,ht.pad_floor f h.2,e.floor]
  refine ⟨rfl,c,funext fun k => tip_congr c ?_⟩
  rintro (a|a)
  · exact (h.1 (hs.discount_box f a)).elim
  · exact (h.2 (ht.discount_box f a)).elim


omit f in
/-- Prices agree close to the winning index in each vertex. -/
def Mirrors (P : Dialect J C A I) (x y : Option A → I → ℝ) : Prop :=
  ∀ v i, x v i = y v i ∨
    ∃ k, x v k - P.T v k + P.ε < min (x v i) (y v i) - P.T v i

lemma through (z : s.z = t.z) (m : Mirrors P s.x t.x) :
    (s.grid P).Through (t.grid P) P.τ := by
  apply Grid.Through.of_moves f.small_.tau
  intro j c
  obtain ⟨⟨v,i⟩,rfl⟩ := P.label.symm.surjective c
  unfold grid
  rw [← z]
  rcases m v i with e|⟨k,lt⟩
  · exact Or.inl (by rw [Canvas.cost_label,Canvas.cost_label,e])
  right
  refine lt_of_le_of_lt ((add_le_add ((P.grid _ s.x).bid_le j _)
    le_rfl).trans (f.small_.cost_bounds _ s.x j v k).2) ?_
  rw [lt_min_iff]
  constructor
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (by
      linarith only [lt,min_le_left (s.x v i) (t.x v i)]) f.small_.sigma)
      (f.small_.cost_bounds ..).1
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (by
      linarith only [lt,min_le_right (s.x v i) (t.x v i)]) f.small_.sigma)
      (f.small_.cost_bounds ..).1

omit f [LinearOrder J] [LinearOrder C] [Nonempty C] [Fintype J] [Fintype C] in
/-- Candidate criterion from tier proximity: earlier taxes shelter the
candidate or both prices agree through twice this index's tax. -/

lemma mirrors [LT I] {x y : Option A → I → ℝ} {K}
    (h : Hierarchy P.T P.ε K)
    (lo : ∀ v i, 0 ≤ min (x v i) (y v i))
    (unit : ∀ v, ∃ i, x v i = 0)
    (cond : ∀ v i, (∀ k, k < i → P.T v k / 2 ≤ x v k) →
      x v i = y v i ∨ P.T v i ≤ min (x v i) (y v i)) :
    Mirrors P x y := by
  intro v i
  by_cases a : ∀ k, k < i → P.T v k / 2 ≤ x v k
  · rcases cond v i a with e|high
    · exact Or.inl e
    obtain ⟨k,hk⟩ := unit v
    exact Or.inr ⟨k, by linarith only [hk,h.pos v k,h.large v k,high]⟩
  push Not at a
  obtain ⟨k,hk,low⟩ := a
  exact Or.inr ⟨k, by linarith only [low,h.drop v hk,h.large v k,lo v i]⟩

end Speech
end Link
end OAI.NumberTheory.Langlands.LatticeModifications
