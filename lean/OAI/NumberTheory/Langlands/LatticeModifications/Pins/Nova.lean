module

public import OAI.Probability.Langlands.Amal.Pins
public import OAI.NumberTheory.Langlands.RawPP.Length.PPRank
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import OAI.NumberTheory.Langlands.WireSys.WireBasic

/-!
# Nova

Binds the amalgamation-law kit, with PP certificates. Used to isolate
the syntax-only step from amplification. The private pin uses only
right compatibility with plain slots; no monoidality.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pins

open scoped Ac
open Probability.Langlands.Amal ActionA Filter
open scoped Topology

variable {Λ : Type} {A B C : Ac.{0}} [Tensor A] [Tensor B] [Tensor C]
variable [Abel A] [Measured A] [Abel B] [Measured B]

structure Nova (j : TFun A B) (x : Tuple Λ B) (y : Tuple Λ A)
    (J : TFun A C) (P : WireSys C) where
  base {X Y} (f : Mor X Y) :
    P.len.rank (J.map f) = (len A).rk f
  len_y : len A y.obj = 1
  z : ℕ → Tuple Λ C
  battery (c) : P.mass (z c).obj = 1
  test_y {ι : Type} [Fintype ι] (w : ι → List Λ) {X Y : A} (f : ι → Mor X Y) :
    (len A).rk (y.test (.id A) w f) = (len B).rk (x.test j w f)
  test (c) {ι : Type} [Fintype ι] (w : ι → List Λ) {X Y : A} (f : ι → Mor X Y) :
    P.len.rank ((z c).test J w f) = (len B).rk (x.test j w f)
  act : Equiv.Perm ℕ → TFun C C
  act_one : act 1 = TFun.id C
  act_seq (σ τ) : (act σ).seq (act τ) = act (τ * σ)
  act_base (σ) : J.seq (act σ) = J
  act_tuple (σ) (c) : ((z c).map (act σ).toAF).Same (z (σ c))
  act_rk (σ) {X Y} (f : Mor X Y) :
    P.len.rank ((act σ).map f) = P.len.rank f
  I : Type
  U : UFrame I
  pin : I → ModFun ((regular C).restrict J) ((regular B).restrict j)
  pin_limit {X Y} (f : Mor X Y) :
    Tendsto (fun i => (len B).rk ((pin i).map f)) U.f (𝓝 (P.len.rank f))
  pin_len (i) (X) : len B (pin i X) = P.mass X
  filtered (i) (c : ℕ) (S : C) :
    ∃ R : B, len B R = P.mass S ∧
      ((if c = 0 then x else y.map j.toAF).right R).Filtered
        (((z c).right S).map (pin i).toAF)

end OAI.NumberTheory.Langlands.LatticeModifications.Pins
