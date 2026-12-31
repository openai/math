module

public import OAI.NumberTheory.Langlands.Words
public import OAI.NumberTheory.Langlands.Rack.Kernel
public import OAI.NumberTheory.Langlands.Rack.Cut.Cuts
import OAI.NumberTheory.Langlands.Mean.Invariant
import OAI.NumberTheory.Langlands.Rack.Bid.Bids
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.LMS.ShearLe
import Mathlib.Tactic.LinearCombination

/-!
# Rate systems

Our market gives normalized prices on each row. Record the properties
we need, all of which will persist through shift averaging.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Rack

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*}

@[expose] public section

/-- Price kernels on all rows. -/
abbrev Rates (S : LMS C) (Ω : Type*) :=
  ∀ {A : Row C}, (Ω → S A) → S A → ℝ

variable {S : LMS C}

structure ProperRates (J : JensenTest Ω) (g : Gens S Ω) (p : Rates S Ω) : Prop where
  nonneg {A} {x : Ω → S A} (bx : HasBound x) (u : S A) : 0 ≤ p x u
  rank {A} {x : Ω → S A} (bx : HasBound x) (u : S A) :
    rk u - J.source (fun s ↦ rk (x s)) ≤ p x u
  cost {A} {x y : Ω → S A} (bx : HasBound x) (by' : HasBound y) (u v : S A) :
    p x u - p y v ≤ gap u v + J.source (fun s ↦ gap (y s) (x s))
  free {A} {x : Ω → S A} (hx : In J S g x) : p x (x J.center) = 0
  act {A B} (e : Row.Iso A B) {x} (bx : HasBound x) (u : S A) :
    p (fun s ↦ S.act e (x s)) (S.act e u) = p x u
  sum {A B} (h : Row.Same A B) {x y} (bx : HasBound x) (by' : HasBound y) (u : S A) (v : S B) :
    h.sum.dim * p (fun s ↦ S.sum h (x s) (y s)) (S.sum h u v) = A.dim * p x u + B.dim * p y v
  cut {A B} {h : Row.Same A B} {x y} (bx : HasBound x) (by' : HasBound y)
      {u : S A} {v : S B} {w} (c : Cut h u v w) :
    A.dim * p x u + B.dim * p y v ≤ h.sum.dim * p (fun s ↦ S.sum h (x s) (y s)) w

def InvariantRates (J : JensenTest Ω) (p : Rates S Ω) : Prop :=
  ∀ ⦃A⦄ ⦃x : Ω → S A⦄, HasBound x → ∀ ⦃t⦄, t ∈ J.h → ∀ u : S A,
    p (fun s ↦ shift (x s) (t s)) (shift u (t J.center)) = p x u

end

variable {S : LMS C} {J : JensenTest Ω} {g : Gens S Ω}

private lemma normalize (q : ∀ i, Bid.Q Ω S i → ℝ) :
    ∃ p : Rates S Ω, ∀ {A i} (r : A.grade = i) {x : Ω → S A} (bx : HasBound x) u,
      A.dim * p x u = q i (Bid.q ⟨A,r,x,bx,u⟩) := by
  classical
  refine ⟨fun {A} x u ↦ if b : HasBound x then q _ (Bid.q ⟨A,rfl,x,b,u⟩) / A.dim else 0, ?_⟩
  rintro A _ rfl x b u
  beta_reduce
  rw [dite_eq_left b, mul_div_cancel₀ _ A.dim_ne_zero]

public lemma proper_rates (j : Joint J S g) : ∃ p, ProperRates J g p := by
  choose q hq using fun i ↦ (Bid.market J j i).pricing
  obtain ⟨p,f⟩ := normalize q
  refine ⟨p, ?_,?_,?_,?_,?_,?_,?_⟩
  · intro A x bx u
    rw [← mul_le_mul_iff_right₀ A.dim_pos, mul_zero, f rfl bx]
    exact le_trans (Bid.F_bounds J ⟨A,rfl,x,bx,u⟩).1 ((hq _).bounds _)
  · intro A x bx u
    rw [← mul_le_mul_iff_right₀ A.dim_pos, f rfl bx]
    exact le_trans (Bid.F_bounds J ⟨A,rfl,x,bx,u⟩).2 ((hq _).bounds _)
  · intro A x y bx by' u v
    rw [← mul_le_mul_iff_right₀ A.dim_pos, mul_sub,f rfl bx,f rfl by']
    exact (hq _).cost (Bid.cost J rfl bx by' u v)
  · intro A x hx
    rw [← mul_eq_zero_iff_left A.dim_ne_zero,f rfl (j.bounded_word hx)]
    exact (hq _).free (.intro _ hx rfl)
  · intro A B e x bx u
    apply mul_left_cancel₀ A.dim_ne_zero
    rw [f e.same.grade_eq bx,e.dim_eq,f rfl (bx.act e)]
    exact (congrArg _ (Bid.sound ⟨e, fun _ ↦ rfl,rfl⟩)).symm
  · intro A B h x y bx by' u v
    rw [f rfl (bx.lmsSum h by'),f rfl bx,f h.symm.grade_eq by']
    exact (hq _).add (Bid.q ⟨A,rfl,x,bx,u⟩) (Bid.q ⟨B,h.symm.grade_eq,y,by',v⟩)
  · intro A B h x y bx by' u v w c
    rw [f rfl (bx.lmsSum h by'),f rfl bx,f h.symm.grade_eq by']
    exact (hq _).above (.intro ⟨A,rfl,x,bx,u⟩ ⟨B,h.symm.grade_eq,y,by',v⟩ c)

namespace ProperRates

variable {p : Rates S Ω} (P : ProperRates J g p)
include P
variable {A : Row C} {x y : Ω → S A}

private lemma uncross (bx : HasBound x) (by' : HasBound y) (hxy : x ≤ y) :
    Uncross (p x) (p y) := by
  intro u v
  let h := Row.Same.refl A
  let e := Row.Iso.shear h (aid _)
  have r := P.act e (bx.lmsSum h by') (S.sum h u v)
  have k (s) : S.act e (S.sum h (x s) (y s)) = S.sum h (x s) (y s) :=
    (S.shear_sum_eq_iff ..).mpr (hxy s)
  simp only [k] at r
  rw [← mul_le_mul_iff_right₀ A.dim_pos,mul_add,mul_add, ← P.sum h bx by' u v, ← r]
  exact P.cut bx by' (Cut.shear u v)

public lemma price (bx : HasBound x) : Price (p x) :=
  ⟨fun u v ↦ by
    simpa only [gap_self,J.source.const,add_zero] using P.cost bx bx u v,
   P.uncross bx bx le_rfl⟩

public lemma prescribed (j : Joint J S g) (hx : In J S g x) (u) :
    p x u = gap u (x J.center) := by
  have b := j.bounded_word hx
  have k := P.price b
  have f := P.free hx
  apply le_antisymm
  · simpa only [f,sub_zero] using k.lip u (x J.center)
  · have h := P.rank b (u ⊔ x J.center)
    rw [j.rank_word hx, ← gap_eq] at h
    linear_combination h + k.uncross u (x J.center) + P.nonneg b (u ⊓ x J.center) + f

public lemma kernel (j : Joint J S g) (h : InvariantRates J p) (A) :
    Kernel J (@p A) where
  price := P.price
  uncross := P.uncross
  cost bx by' u := by simpa only [gap_self,zero_add] using P.cost by' bx u u
  fix v := P.prescribed j (.const v)
  equivariant bx _ hh := h bx hh


/-! ## Averaging to impose shift invariance -/

omit P

variable {ι : Type*} {r : ι → Rates S Ω}

private lemma bound (R : ∀ i, ProperRates J g (r i)) (bx : HasBound x) (u : S A) :
    HasBound (fun i ↦ r i x u) := by
  refine .of_le (fun i ↦ (R i).nonneg bx u)
    (b := gap u 0 + J.source (fun s ↦ gap 0 (x s))) (fun i ↦ ?_)
  have k := (R i).cost bx (HasBound.const 0) u 0
  rwa [(R i).free (.const 0),sub_zero] at k

private lemma average (μ : Mean ι) (R : ∀ i, ProperRates J g (r i)) :
    ProperRates J g (fun x u ↦ μ (fun i ↦ r i x u)) where
  nonneg bx u := μ.nonneg (bound R bx u) (fun i ↦ (R i).nonneg bx u)
  rank bx u := μ.const_le (bound R bx u) (fun i ↦ (R i).rank bx u)
  cost bx by' u v := by
    rw [← μ.sub]
    exact μ.le_const ((bound R bx u).sub (bound R by' v)) (fun i ↦ (R i).cost bx by' u v)
  free hx := (μ.congr (fun i ↦ (R i).free hx)).trans (μ.const _)
  act e _ bx u := μ.congr (fun i ↦ (R i).act e bx u)
  sum h _ _ bx by' u v := by
    simpa only [μ.add, μ.const_mul] using μ.congr (fun i ↦ (R i).sum h bx by' u v)
  cut bx by' _ _ _ c := by
    simp only [← μ.const_mul, ← μ.add]
    exact μ.mono (((bound R bx _).const_mul _).add ((bound R by' _).const_mul _))
      ((bound R (bx.lmsSum _ by') _).const_mul _) (fun i ↦ (R i).cut bx by' c)

private def orbit (p : Rates S Ω) (h : J.h) : Rates S Ω :=
  fun x u ↦ p (fun s ↦ shift (x s) (h.val s)) (shift u (h.val J.center))

include P in
private lemma orbit_ok (t : J.h) : ProperRates J g (orbit p t) := by
  unfold orbit
  have b := J.bounded t.prop
  constructor
  · exact fun bx u ↦ P.nonneg (bx.btShift b) _
  · intro A x bx u
    simpa only [BT.rk_shift,S.mass,one_mul,Mean.add,J.harmonic t.prop,
      add_sub_add_right_eq_sub] using P.rank (bx.btShift b) (shift u (t.val J.center))
  · intro A x y bx by' u v
    simpa only [gap_shift_shift] using P.cost (bx.btShift b) (by'.btShift b)
      (shift u (t.val J.center)) (shift v (t.val J.center))
  · exact fun hx ↦ P.free (.shift t.prop hx)
  · intro A B e x bx u
    simp only [← S.act_shift]
    exact P.act e (bx.btShift b) _
  · intro A B h x y bx by' u v
    simp only [← S.sum_shift]
    exact P.sum h (bx.btShift b) (by'.btShift b) _ _
  · intro A B h x y bx by' u v w c
    simp only [← S.sum_shift]
    exact P.cut (bx.btShift b) (by'.btShift b) (c.move _)

public theorem exists_invariant (j : Joint J S g) :
    ∃ p, ProperRates J g p ∧ InvariantRates J p := by
  obtain ⟨p,R⟩ := proper_rates j
  obtain ⟨μ,w⟩ := Mean.exists_invariant J.h
  refine ⟨_, average μ R.orbit_ok, ?_⟩
  intro B x bx t ht u
  exact Eq.trans (μ.congr (fun k ↦ by simp only [orbit, BT.shift_shift]; rfl))
    (w _ (bound R.orbit_ok bx u) ⟨t,ht⟩)

end ProperRates
end OAI.NumberTheory.Langlands.Rack
