module

public import OAI.NumberTheory.Langlands.ED.Framed.Ratio
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Tiles

/-!
# Sheet walks

Generate systems by steps in a frame, keeping track of total
width equivariantly up to units. For a lift of a cash token, this
writes a multiple of the lift as a difference of systems,
with widths scaled sheets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open Analysis.Langlands

open FundamentalCurve Trop ED
open Filter Topology

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
  [Division] [Algebra K0 k]

section

variable {ι : Type} [Fintype ι] {p : Framed k ι R}

/-- From any width, a walk by W at system X up to a unit. -/
def Route (p : Framed k ι R) (W : Width ι) (X : System k R) : Prop :=
  ∀ V, ∃ (l : List (ι → GaussRat)) (u : Rˣ),
    advance l = W ∧ p.pathSystem V l * System.single k u = X

namespace Route

theorem twice [Division.Laws] (p : Framed k ι R) (x : ι → GaussRat) :
    Route p (twice x) (p.system 0 x) := by
  intro V
  obtain ⟨u, h⟩ := p.system_ratio 0 V x
  refine ⟨[x], u, by simp, ?_⟩
  rw [p.pathSystem_cons, p.pathSystem_nil, mul_one, h, mul_comm]

theorem single (p : Framed k ι R) (u : Rˣ) : Route p 0 (System.single k u) :=
  fun _ => ⟨[], u, rfl, by simp⟩

theorem one (p : Framed k ι R) : Route p 0 1 := by
  simpa only [System.single_one] using single p 1

variable {W Z : Width ι} {X Y : System k R}

theorem mul (h : Route p W X) (g : Route p Z Y) :
    Route p (W + Z) (X * Y) := by
  intro V
  obtain ⟨l,u,rfl,rfl⟩ := h V
  obtain ⟨r,v,rfl,rfl⟩ := g (V + advance l)
  exact ⟨l ++ r, u*v, advance_append ..,
    by rw [p.pathSystem_append, System.single_mul, mul_mul_mul_comm]⟩

theorem pow (h : Route p W X) (n : ℕ) : Route p (n • W) (X ^ n) := by
  induction n with
  | zero => rw [pow_zero, zero_smul]; exact one _
  | succ n ih => rw [pow_succ, succ_nsmul]; exact ih.mul h

theorem prod {σ : Type} [Fintype σ] {w : σ → Width ι} {f : σ → System k R}
    (h : ∀ i, Route p (w i) (f i)) :
    Route p (∑ i, w i) (∏ i, f i) := by
  classical
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact one p
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i).mul ih

noncomputable def turn (h : Route p W X) : Rˣ :=
  (h 0).choose_spec.choose

theorem exact {L : Type*} [Lattice L] [Nonempty L] {A : Width ι → L}
    {r : LatticeData k R L} (h : Route p W X) (ha : p.Accurate r A) :
    r.Exact X (A 0) (r.perm h.turn (A W)) := by
  let l := (h 0).choose
  obtain ⟨hl, hu⟩ : advance l = W ∧ p.pathSystem 0 l * System.single k h.turn = X :=
    (h 0).choose_spec.choose_spec
  have a := ha.path 0 l
  rw [hl, zero_add] at a
  simpa only [hu] using a.mul (r.exact_single h.turn _)

end Route

end

open Forms

variable {d : ℕ}

/-- Scaled sheet witnesses for a lift. -/
structure Toll (c : Dial) (p : Framed k (Spread d) R) (D : Trop k R) where
  q : ℕ
  qpos : 0 < q
  x : Bool → Bool → System k R
  route s t : Route p (q • sheet c d s t) (x s t)
  lift t : (x false t).term - (x true t).term = q • D

variable [Points k] [Points.FramesAPI k] {p : Framed k (Spread d) R}

def tag (p : Framed k (Spread d) R) :
    Square ℚ (Phi (.of k R)) :=
  ∑ r, 2 • Square.sq ℚ (p.phi (slip false r)) -
    ∑ r, 2 • Square.sq ℚ (p.phi (slip true r))

theorem toll (c : Dial) [Division.Laws] [Points.HeightAPI k] {D : Trop k R}
    (hm : ManyUnits k R) (h : Phi.SquareLift (tag p) D) :
    Nonempty (Toll c p D) := by
  let X (s : Bool) := ∏ r, p.system 0 (slip s r)
  have hX (s) : Phi.SquareLift (∑ r, 2 • Square.sq ℚ (p.phi (slip s r))) (X s).term := by
    unfold X
    rw [System.term_prod]
    apply Phi.LiftOf.sum
    intro r _
    have a := (p.lift_system 0 (slip s r)).squareLift.smul 2
    simpa only [smul_inv_smul₀ (two_ne_zero (α := ℚ)), two_smul] using a
  obtain ⟨q,hq,u,hu⟩ := h.sub_mem ((hX false).sub (hX true)) hm.isFlatRing

  let v : Bool → Rˣ := fun s => if s then 1 else u
  let Y t := p.system 0 (pin c d t)
  refine ⟨⟨q, hq, fun s t => (Y t * X s)^q * System.single k (v s), ?_, ?_⟩⟩
  · intro s t
    have a : Route p (sheet c d s t) (Y t * X s) :=
      (Route.twice p _).mul (Route.prod fun r => Route.twice p _)
    simpa only [add_zero] using (a.pow q).mul (Route.single p (v s))
  · intro t
    have he : prin k (v false) = q • (D - ((X false).term - (X true).term)) := hu.symm
    simp only [System.term_mul, System.term_pow, System.term_single, he,
      show v true = 1 from rfl, prin_one, smul_add, smul_sub]
    abel

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
