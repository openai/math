module

public import OAI.NumberTheory.ShaFiniteness.Activation.Safe
import OAI.NumberTheory.ShaFiniteness.Op.CRT
import OAI.NumberTheory.ShaFiniteness.FS.Proximity

/-!
# Passage from local to rational branch operators

Approximation by bounded cost operators can preserve safety (gate support)
and constancy on inertia blocks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Script.Bop
open OAI.NumberTheory.RankCircuits

lemma Local.crt {D : Script} {q : Nat.Primes} {u : FinEmb D.K q} {A : D.Bop} {d : ℝ}
    (h : A.Local u) (hd : 0 ≤ d) :
    ∃ B : D.Bop, B.Good ∧ (A - B).DivAt u d ∧
      (∀ H, A.Safe H → B.Safe H) ∧
      (A.BlockConst u → B.BlockConst u) := by
  classical
  let goal (X : D.R) (v : VPlace D.K q) (Y : D.R) :=
    Y.Good D.n ∧ (X - Y).DivAt D.n v.rep d ∧ Y.Like X
  let y X v := Classical.epsilon (goal X v)
  let p σ := VPlace.mk (D.emb u σ)
  let B : D.Bop := fun σ => y (A σ) (p σ)
  have hp (σ) : VPlace.mk (p σ).rep = VPlace.mk (D.emb u σ) := VPlace.mk_rep _
  have hb (σ) : goal (A σ) (p σ) (B σ) := by
    apply Classical.epsilon_spec
    obtain ⟨Y,hY,hG,_,hD,_⟩ := (h σ).crt D.n hd
    exact ⟨Y,hG,hD.congr (hp σ).symm,hY⟩
  refine ⟨B, fun σ => (hb σ).1, fun σ => (hb σ).2.1.congr (hp σ),
    fun H hh σ => (hb σ).2.2.supported (hh σ), ?_⟩
  intro ha σ τ k
  exact congrArg₂ y (ha σ τ k) k.proximity

lemma Local.approx {D : Script} {q : Nat.Primes} {u : FinEmb D.K q} {A : D.Bop} {d : ℝ}
    (h : A.Local u) {H} (k : A.Safe H) (hd : 0 ≤ d) :
    ∃ B : D.Bop, B.Valid u H ∧ (A - B).DivAt u d ∧
      (A.BlockConst u → B.BlockConst u) := by
  obtain ⟨B,hG,hD,hS,hB⟩ := h.crt hd
  exact ⟨B,hG.valid (hS _ k) _,hD,hB⟩

end OAI.NumberTheory.ShaFiniteness.Script.Bop
