module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Rig.Cloudless
import OAI.NumberTheory.Langlands.LatticeModifications.XP.Lit

/-! # Good weather implies radially live -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open DG Lab _root_.Filter Supply PIT Emission XP
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false


open Flight

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {b : x.Buttons} {s : ℕ → ℕ}
  {c z : Seal.Mode}
  {σ : Type} [Fintype σ] {d : σ → ℕ}

namespace Rig

variable (r : Rig t U F a m b s c z d)

private lemma go_left {l : σ → ℚ} (hl : Sky.Left l) :
    ∃ u : σ → ℚ, l ≤ u ∧ ∀ i, r.k.s.mat u i < 0 := by
  obtain ⟨v,g⟩ := (r.high.eventually
    (eventually_ge_atTop (fun i => r.k.s.origin i + 1))).exists
  have tiny (i) : ∀ᶠ t : ℚ in 𝓝[<] 0, l i ≤ t * v i := by
    have h : ContinuousAt (fun t => t * v i) 0 :=
      continuousAt_id.mul continuousAt_const
    exact h.continuousWithinAt.eventually (le_mem_nhds (by simpa using hl i))
  obtain ⟨e,h,neg⟩ :=
    ((eventually_all.mpr tiny).and (self_mem_nhdsWithin (α := ℚ))).exists
  refine ⟨e • v,h,fun i => ?_⟩
  have pos : 1 ≤ r.k.s.mat v i := le_of_add_le_add_left (g i)
  rw [map_smul]
  exact mul_neg_of_neg_of_pos neg (zero_lt_one.trans_le pos)

variable {r} {w : (x.scene U F m).seed.Obj} {q} {y : ℚ}

theorem Weather.near (p : r.Weather w y q) :
    ∀ᶠ t : ℚ in 𝓝[<] 1, Live F a (t • r.total w q) y := by
  obtain ⟨l,h,g⟩ := p.grows
  obtain ⟨u,hu,neg⟩ := r.go_left h
  have left := g u hu
  have close (i : F) :
      ∀ᶠ t : ℚ in 𝓝[<] 1, r.total w (u+q) i ≤ t * r.total w q i := by
    have ls : r.total w (u+q) i < r.total w q i := by
      rw [total_add, Pi.add_apply, Face.extend_apply, dite_eq_left i.2]
      exact add_lt_of_neg_right _ (neg i)
    have c : ContinuousAt (fun t => t * r.total w q i) 1 :=
      continuousAt_id.mul continuousAt_const
    exact c.continuousWithinAt.eventually (le_mem_nhds (by simpa using ls))
  filter_upwards [eventually_all.mpr close,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with t h pos
  exact ⟨(p.live.scale pos).white,p.live.nonneg,left.le.trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i m => h ⟨i,m⟩) r.pos.le)⟩

end Rig
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
