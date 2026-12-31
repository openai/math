module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.SecantUniform

/-!
# Secant blocks and cluster limits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Filter Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {I J K : Type} [Finite J] {X : B.R.N}

structure ClusterScope (T : Tower B) : Prop where
  /-- Escape across blocks (input-indexing map determines blocks),
  internal offsets within compact sets. -/
  blocks {I J K : Type} [Finite J] {A : K → B.R.N} {X : B.R.N}
    (t : Probe A X) (p : ∀ k, T.unary.pred (A k)) (j : K → J)
    (z : I → J → T.Z) (l : Filter I)
    (s : K → Set T.Z) (hs : ∀ k, IsCompact (s k)) (h : T.Escapes z l)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ (v : K → T.Z), (∀ k, v k ∈ s k) →
      |rk (t.eval T.unary (fun k => T.D.action.act (v k * z i (j k)) (p k))) -
        rk (t.eval (T.prod J) (fun k => T.axis (j k) (T.D.action.act (v k) (p k))))| < ε
  /-- Every sequence has a subsequence with a block description of every probe rank. -/
  subsequence {J : Type} [Finite J] (z : ℕ → J → T.Z) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (I : Type) (_ : Finite I) (q : J → I),
      Function.Surjective q ∧ ∃ v : J → T.Z,
      ∀ {K} {A : K → B.R.N} {X} (t : Probe A X) (p : ∀ k, T.unary.pred (A k)) (j : K → J),
        Tendsto (fun n => rk (t.eval T.unary (fun k => T.D.action.act (z (φ n) (j k)) (p k))))
          atTop (𝓝 (rk (t.eval (T.prod I)
            (fun k => T.axis (q (j k)) (T.D.action.act (v (j k)) (p k))))))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
