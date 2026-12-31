module

public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Read
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Match
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Extent
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.SupportLaw.SupportMany
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.MatchBase

/-! # Formula on a carrier for a sum of scripts -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Desk
open Collapse

variable {κ : Type*} [Fintype κ]

/-- A formula on a joint support for a linear combination of scripts. -/
def SumFormula (P : Desk) (s : κ → P.Script) (c : κ → ℂ)
    (r : List P.E) (a : P.Poly) :=
  ∀ (d : κ → P.E) (b : κ → P.Poly), (∀ k, (d k, b k) ∈ s k) →
    P.ZeroOn (r ++ Finset.univ.toList.map d) ((∑ k, c k • b k) - a)

namespace Laws

variable {P : Desk} {D : TriCat} {S : P.E → D → Prop} {χ : D → P.Poly}
  (h : P.Laws D S χ)
  {r : List P.E} {a : P.Poly} {s : κ → P.Script}
include h

lemma sum_read {Q : κ → D → P.Poly} {c}
    (q : ∀ k, P.Reads D S χ (s k) (Q k))
    (g : ∀ k, P.Sound (s k))
    (f : P.SumFormula s c r a)
    (hr : r ≠ []) :
    ∀ X, Joint S r X → (∑ k, c k • Q k X) = Euler.diff a (χ X) := by
  classical
  have add : D.AddOn (S P.top) (fun X => ∑ k, c k • Q k X) := by
    intro _ _ _ i j k e
    simp only [fun t => (q t).add i j k e, smul_add, Finset.sum_add_distrib]
  -- Split the support one script at a time
  suffices main : ∀ (t : Finset κ) (u : List P.E), u ≠ [] → r ⊆ u →
      (∀ k ∉ t, ∃ d ∈ u, ∃ b, (d,b) ∈ s k) →
      ∀ X, Joint S u X → (∑ k, c k • Q k X) = Euler.diff a (χ X) from
    main .univ r hr (by simp) (by simp)
  intro t
  induction t using Finset.induction_on with
  | @insert k t nk ih =>
    intro u hu i l
    refine h.by_cases (g k) hu add (h.diff_addOn _ _) ?_
    intro d b m
    refine ih _ (by simp) (fun _ j => List.mem_cons_of_mem _ (i j)) ?_
    intro j hj
    rcases eq_or_ne j k with rfl|ne
    · exact ⟨_,List.mem_cons_self,b,m⟩
    obtain ⟨e,z,w,h⟩ := l j (by simp [ne,hj])
    exact ⟨e,List.mem_cons_of_mem _ z,w,h⟩
  | empty =>
    intro u hu i l X x
    simp only [Finset.notMem_empty, not_false_eq_true, forall_true_left, ← exists_prop] at l
    choose d v b m using l
    have y := Joint.iff_forall.mp x
    have k := h.equal (f d b m) X (Joint.iff_forall.mpr fun e n => by
      rcases List.mem_append.mp n with n|n
      · exact y _ (i n)
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp n
      exact y _ (v j))
    simp_rw [← k, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      fun j => (q j).piece (m j) X (y _ (v j))]

end Laws
end OAI.NumberTheory.Langlands.LatticeModifications.Desk

end

/-! # Matching a formula after taking a linear combination -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

namespace Counter

variable {R : Roster} {S : Shape R} {σ : Type}

/-- Points on joint support of a list of depths. -/
def whereAll (Q : Counter S σ) (r : List Q.E) : Set Q.X.Pt :=
  {y | ∀ d ∈ r, y ∈ Q.extent d}

end Counter

namespace Mint.Node

variable {k : Type} [Field k] {ι : Type} [Finite ι] {κ : Type*} [Fintype κ]

/-- A criterion matching a complex linear combination of classes to
a polynomial.

Test by arbitrary functionals (rational-linear on K and
complex-linear on polynomials), provided they give the same
value on the two sides of any `Match`. For example, if there's a single
class $y$ such that every rational-linear functional on the K group sees
$y$ as equal to this linear combination, and there's a Match of $y$ to $A$,
then we satisfy this criterion. Likewise for sums with coefficients. -/
def Balance (X : Node k) (H : (ι → ℝ) →ₗ[ℝ] EPicR X.gd)
    (j : ℕ) (x : κ → X.K) (c : κ → ℂ) (A : MvPolynomial ι ℂ) :=
  ∀ (m : X.K →ₗ[ℚ] ℂ) (f : MvPolynomial ι ℂ →ₗ[ℂ] ℂ),
    (∀ ⦃y B⦄, X.Match H j y B → m y = f B) →
    ∑ i, c i * m (x i) = f A

/-- Balance after pulling the classes to a reduced geometry over support t.
Can be checked just on reduction of t itself (`balanceOn_of_red`). -/
def BalanceOn (X : Node k) (H : (ι → ℝ) →ₗ[ℝ] EPicR X.gd)
    (j : ℕ) (t : Set X.space.Pt) (x : κ → X.K) (c : κ → ℂ) (A : MvPolynomial ι ℂ) :=
  ∀ ⦃Y⦄ (u : Map Y X), Reduced Y.space → (∀ y, ptMap u.f y ∈ t) →
    Y.Balance ((EPicR.pull u.map).comp H) j (fun i => u.kPull (x i)) c A

variable {X Y : Node k} {H : (ι → ℝ) →ₗ[ℝ] EPicR X.gd}
  {j : ℕ} {x : κ → X.K} {c : κ → ℂ} {A : MvPolynomial ι ℂ} {t : Set X.space.Pt}

lemma Balance.pull (h : X.Balance H j x c A) (u : Map Y X) :
    Y.Balance ((EPicR.pull u.map).comp H) j (fun i => u.kPull (x i)) c A :=
  fun m f w => h (m.comp u.kPull) f (fun _ _ e => w (e.pull u))

lemma Balance.on_set (h : X.Balance H j x c A) :
    X.BalanceOn H j t x c A :=
  fun _ u _ _ => h.pull u

lemma BalanceOn.pull (h : X.BalanceOn H j t x c A) (u : Map Y X) :
    Y.BalanceOn ((EPicR.pull u.map).comp H) j (ptMap u.f ⁻¹' t) (fun i => u.kPull (x i)) c A := by
  intro W v r a
  have b := h (v.trans u) r (fun y => by simpa [Map.trans] using a y)
  simp_rw [Map.kPull_trans] at b
  convert b using 1
  exact LinearMap.ext fun _ => (EPicR.pull_comp _ _ _).symm

lemma balanceOn_of_red
    (h : let m := X.fromRestrict (X.space.red t).ι
         Balance _ ((EPicR.pull m.map).comp H) j (fun i => m.kPull (x i)) c A) :
    X.BalanceOn H j t x c A := by
  intro W v r a
  let m := X.fromRestrict (X.space.red t).ι
  let f := (X.space.red t).lift v.f fun z => map_mem_red v.f (fun _ _ => a _) (r z)
  let u : Map W (X.restrict (X.space.red t).ι) :=
    ⟨f,v.map.lift f rfl,fun z hz => v.sub (by
      change ptMap _ (ptMap f z) ∈ X.cap at hz
      rw [← ptMap_comp] at hz
      exact hz)⟩
  have b := h.pull u
  simp_rw [← Map.kPull_trans] at b
  convert b using 1
  · exact LinearMap.ext fun z => EPicR.pull_comp u.map m.map (H z)
  · rfl

end Mint.Node
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

end
