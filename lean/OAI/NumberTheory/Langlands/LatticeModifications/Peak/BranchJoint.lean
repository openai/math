module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Branch
public import OAI.NumberTheory.Langlands.BandDef

/-!
# Comparing primary readings on different branches

To transport continuous functionals of both a price and a charge,
it is useful to actually construct bridges between the different
priced categories. We give an interface of *finite zigzags*.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open Lab DG _root_.CategoryTheory Filter Topology


structure Knot extends Metal where
  pay : C.Obj → ℂ

namespace Knot

/-- Uniform control half of a zigzag. -/
structure Good (k : ℝ) (S : Knot) : Prop where
  complete : S.price.Complete
  capped : S.price.Capped S.pay k

structure Offers (S T : Knot) (f : S.C ⟶ T.C) (r : ℝ) : Prop where
  shows : f.Shows S.price T.price r
  pay (x) : T.pay (f.obj x) = r * S.pay x

/-- Zigzag of (unscaled) displays. -/
inductive Match (k : ℝ) : (S : Knot) → S.C.Obj → (T : Knot) → T.C.Obj → Prop
  | step {S T : Knot} (g : S.Good k) (h : T.Good k)
    (f : S.C ⟶ T.C) (a : S.Offers T f 1) (x y) (i : f.obj x ≅ y) : Match k S x T y
  | symm {S T x y} : Match k S x T y → Match k T y S x
  | trans {S T V x y z} : Match k S x T y → Match k T y V z → Match k S x V z

variable {I : Type} {U : UFrame I}

def target (S : I → Knot) (K : BUP U (fun i => (S i).C))
    (h : K.MatchesNow (fun i => (S i).price)) (q : K.cat.Obj → ℂ) : Knot where
  C := K.cat
  price := K.nowPrice (fun i => (S i).price) h.priced
  pay := q

/-- Joint ultralimit: the object in T matches the corresponding
object in some (matching) BUP. -/
def Joint (U : UFrame I) (k : ℝ)
    (S : I → Knot) (x : ∀ i, (S i).C.Obj)
    (T : Knot) (y : T.C.Obj) : Prop :=
  ∃ K : BUP U (fun i => (S i).C),
    ∃ h : K.MatchesNow (fun i => (S i).price),
    ∃ q : K.cat.Obj → ℂ,
    (target S K h q).Good k ∧
    (∀ z : K.pre.Obj, Tendsto (fun i => (S i).pay (z.1 i)) U.f (𝓝 (q (K.ob z)))) ∧
    ∃ w : K.pre.Obj, (∀ i, Nonempty (x i ≅ w.1 i)) ∧
      Match k (target S K h q) (K.ob w) T y

end Knot

namespace Branch

variable {ι σ : Type} {S : Test ι} {L : Lab σ} (b : Branch S L)

def spot (z : σ → ℂ) (M : Metal) (f : S.Feasible M.C) : Knot where
  C := (b.face M f).C
  price := (b.face M f).P.price z
  pay := b.bill M f

/-- Strong compatibility of primary reading with coefficient operations. -/
structure Tied (z : σ → ℂ) (k : ℝ) : Prop where
  good (M : Metal) : M.price.Complete → ∀ f, (b.spot z M f).Good k
  display (M N : Metal) : M.price.Complete → N.price.Complete → ∀ F : Enh M.C N.C,
    ∀ r, (DMap.mk F).Shows M.price N.price r → ∀ f g,
    ∃ d : (b.face M f).C ⟶ (b.face N g).C,
      (b.spot z M f).Offers (b.spot z N g) d r ∧
      (∀ X, Nonempty (d.obj ((b.showRep M f).obj X) ≅ (b.showRep N g).obj (F.comp X)))
  joint {I : Type} {U : UFrame I} [U.CI] (M : I → Metal) :
    (∀ i, (M i).price.Complete) → ∀ K : BUP U (fun i => (M i).C),
    ∀ h : K.MatchesNow (fun i => (M i).price),
    let N : Metal := { C := K.cat, price := K.nowPrice (fun i => (M i).price) h.priced }
    ∀ (f : ∀ i, S.Feasible (M i).C) (g : S.Feasible K.cat) (X : (S.Rep K.pre).Obj),
      Knot.Joint U k
        (fun i => b.spot z (M i) (f i))
        (fun i => (b.showRep _ _).obj ((K.eval i).enh.comp X))
        (b.spot z N g) ((b.showRep N g).obj (K.q.comp X))

variable (H : σ → ℚ)

/-- Compatibilities for Rees specialization. Only *primary*
prices must have compatible slicing; at the reference point we
additionally track the payment itself via knots. -/
structure Plumb : Prop where
  heading : L.Pos (qr H)
  feasible (M : Metal) : M.price.Complete → S.Feasible M.C
  complete (M : Metal) : M.price.Complete → ∀ f z, 0 < z.im →
    (b.primary H M f z).Complete
  access (M : Metal) : M.price.Complete → ∀ f z, 0 < z.im → ∃ c,
    (b.primary H M f Complex.I).Close (b.primary H M f z) c
  primary_fits (z : ℂ) : 0 < z.im → b.Fits (fun M f => b.primary H M f z)
  tied : ∃ k, b.Tied (Complex.I • rc (qr H)) k

end Branch
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
