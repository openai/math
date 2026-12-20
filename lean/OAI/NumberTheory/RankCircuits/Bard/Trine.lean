module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import OAI.NumberTheory.RankCircuits.MW.Rotor.Main

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace MW.Rotor
open HX HX.Obj Cabinet
open scoped Square.CastFees
variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} {R : Rotor C S}

namespace Trine

private def tri {α : Type*} (x y z : α) : Fin 3 → α
  | 0 => x
  | 1 => y
  | 2 => z

variable (k l q : C.G.R)
private def weight := tri k (l/2) (l/2)
private def single := tri 0 q q
private def pair := tri (tri 0 q q) (tri q 0 (4*q)) (tri q (4*q) 0)

variable {k l q} {β : Ink}

structure Works (R : Rotor C S) (k l q : C.G.R) (β : Ink) : Prop where
  k0 : 0 ≤ k ∧ k ≼ₐ[R.B] 1
  l0 : 0 ≤ l ∧ l ≼ₐ[R.B] 1
  unit : 1 ≼ₐ[R.B] l*q
  one : q =ₐ[R.B] R.charge β
  two : 4*q =ₐ[R.B] R.charge (β+β)

private theorem table (a : Works R k l q β) :
    R.Table (tri 0 β (-β)) (weight k l) (single q) (pair q) (k+l) (l*q) where
  weight i := by
    have h : 0 ≤ l/2 ∧ l/2 ≼ₐ[R.B] 1 := by trop -triggers only [a.l0]
    fin_cases i <;> first | exact a.k0 | exact h
  single i := by
    fin_cases i <;> simp [single, tri, a.one, AlmostEq.refl]
  pair i j := by
    fin_cases i <;> fin_cases j <;> simp [pair, tri, a.one, a.two, AlmostEq.refl]
    rw [show -β - β = -(β + β) by abel, charge_neg]
    exact a.two
  mass := by
    rw [Fin.sum_univ_three]
    dsimp [weight,tri]
    xtrop -triggers only
  bid := by
    rw [Fin.sum_univ_three]
    dsimp [weight,single,tri]
    xtrop -triggers only
  unit := a.unit
  center i := by
    rw [Fin.sum_univ_three]
    fin_cases i <;> dsimp [weight,pair,single,tri] <;> xtrop -triggers only

/-- Three distances correction (the paid flag may be a moved one,
but these distances use pre-move placements). -/
def window {K : Type*} {X : Type*} [Field K] (D : X → X → K)
    (k l : K) (f x y b : X) :=
  k * D f b + (k + 2*l) * (D b x + D b y)/2
    - k * (D f x + D f y)/2 - l * D x y

variable {u : C.Loop} {v : C.Line} {c : ℝˢ}
  {f x y f' x' y' : S.V.Flag}

theorem draw
    (a : Works R k l q β)
    (b : C.Works v)
    (cap : R.Cap c)
    (p : R.Places u c v 0 f f')
    (r : R.Places u c v β x x')
    (s : R.Places u c v (-β) y y') :
    ∃ (w : S.V.Flag), ∃ e, w.box c ∧ Blue e ∧
      (k+l) * S.height ((C.play S.s v).move w) +
        (l*q) * R.energy u e w + (l*q)/2 * window sqDist k l f x y w
        ≤ₐ[R.B] k * S.height f' + l*(S.height x' + S.height y')/2 ∧
      ∀ d : S.V.Flag, d.box c →
        S.height ((C.play S.s v).move w) + (l*q)*(sqDist w x + sqDist w y)/4
        ≤ₐ[R.B] S.height ((C.play S.s v).move d) + (l*q)*(sqDist d x + sqDist d y)/4 := by
  obtain ⟨w,e,h⟩ := R.bg u (F:=tri f x y) (P:=tri f' x' y') b cap (table a) (by
    intro i; fin_cases i
    · exact p
    · exact r
    · exact s)
  refine ⟨w,e,h.box,h.blue,?_,?_⟩
  · have g := h.main
    simp only [Fin.sum_univ_three,tri,weight,single,pair,mul_zero,zero_mul,zero_div,zero_add,add_zero] at g
    rw [sqDist_comm w f,sqDist_comm y f,sqDist_comm x f,sqDist_comm y x] at g
    unfold window
    xtrop -triggers only [g]
  · intro d t
    have g := h.prox d t
    simp only [Fin.sum_univ_three,tri,weight,single,mul_zero,zero_mul,zero_div,zero_add] at g
    xtrop -triggers only [g]

end Trine
end MW.Rotor
end OAI.NumberTheory.RankCircuits
