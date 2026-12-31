module

public import OAI.Probability.Langlands.Amal.Tuple
public import OAI.Probability.Langlands.Amal.Pure
public import OAI.NumberTheory.Langlands.ActionA.ModuleRestrict
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Supply for pins
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac

open Filter
open scoped Topology

variable {Λ : Type} {A B C D : Ac.{0}}

namespace Tuple

open NumberTheory

def bip (t u : Tuple Λ C) : Tuple Λ C :=
  ⟨Langlands.bip t.obj u.obj, fun l => _root_.OAI.NumberTheory.Langlands.bip.map (t.op l) (u.op l)⟩

/-- Finite filtration with specified associated graded. -/
inductive Filtered [Abel C] : Tuple Λ C → Tuple Λ C → Prop
 | iso {t gr} (e : Same t gr) : Filtered t gr
 | step {t gr s g q}
     (h : Filtered s g)
     (a : Mor s.obj t.obj)
     (b : Mor t.obj q.obj)
     (ha : s.Inter t a)
     (hb : t.Inter q b)
     (hex : ShortExactA a b)
     (he : Same gr (bip g q)) :
     Filtered t gr

/-- Test with external coefficients. -/
def test [Tensor A] [Tensor C] (t : Tuple Λ C) (j : TFun A C)
    {ι : Type} [Fintype ι] (w : ι → List Λ) {X Y : A} (f : ι → Mor X Y) :
    Mor (t.obj ⊗ₒ j X) (t.obj ⊗ₒ j Y) :=
  ∑ i, t.word (w i) ⊗ₐ j.map (f i)

end Tuple

variable [Tensor A] [Tensor B] [Tensor C]
variable [Abel A] [Measured A] [Abel B] [Measured B] [Abel D] [Measured D]

open ActionA

/-- Output package for the amalgamation theorem.

C is the "standard" word level (before abelian completion). The functors to B
at each approximation index are already additive module functors. Evaluation F
at the limit only serves to compute ranks and certify PP purity.
-/
structure Kit (j : TFun A B) (x : Tuple Λ B) (y : Tuple Λ A)
    (J : TFun A C) (F : AF C D) where
  pure : PureTensor F
  base {X Y} (f : Mor X Y) :
    (len D).rk (F.map (J.map f)) = (len A).rk f
  len_y : len A y.obj = 1
  z : ℕ → Tuple Λ C
  battery (c) : len D (F (z c).obj) = 1
  test_y {ι : Type} [Fintype ι] (w : ι → List Λ) {X Y : A} (f : ι → Mor X Y) :
    (len A).rk (y.test (.id A) w f) = (len B).rk (x.test j w f)
  test (c) {ι : Type} [Fintype ι] (w : ι → List Λ) {X Y : A} (f : ι → Mor X Y) :
    (len D).rk (F.map ((z c).test J w f)) = (len B).rk (x.test j w f)
  act : Equiv.Perm ℕ → TFun C C
  act_one : act 1 = TFun.id C
  act_seq (σ τ) : (act σ).seq (act τ) = act (τ * σ)
  act_base (σ) : J.seq (act σ) = J
  act_tuple (σ) (c) : ((z c).map (act σ).toAF).Same (z (σ c))
  act_rk (σ) {X Y} (f : Mor X Y) :
    (len D).rk (F.map ((act σ).map f)) = (len D).rk (F.map f)
  I : Type
  U : Ultrafilter I
  pin : I → ModFun ((regular C).restrict J) ((regular B).restrict j)
  pin_limit {X Y} (f : Mor X Y) :
    Tendsto (fun i => (len B).rk ((pin i).map f)) U (𝓝 ((len D).rk (F.map f)))
  pin_len (i) (X) : len B (pin i X) = len D (F X)
  filtered (i) (c : ℕ) (S : C) :
    ∃ P : B, len B P = len D (F S) ∧
      ((if c = 0 then x else y.map j.toAF).right P).Filtered
        (((z c).right S).map (pin i).toAF)

/-- Supply conclusion. -/
def Supply (j : TFun A B) (x : Tuple Λ B) : Prop :=
  ∃ (y : Tuple Λ A) (C D : Ac.{0}) (_ : Tensor C) (_ : Abel D) (_ : Measured D)
    (J : TFun A C) (F : AF C D), Nonempty (Kit j x y J F)

end OAI.Probability.Langlands.Amal
