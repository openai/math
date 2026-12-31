module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Green

/-!
# Paired states
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
section
namespace Machine.Emb
variable {N : Ac.{0}} {P : Palette N} {m n d l : Machine P}

/-- Pair embeddings. -/
def pair (i : m.Emb n) (j : d.Emb l) : (m.pair d).Emb (n.pair l) :=
  ⟨i.a.sumMap j.a, ((Ctx.Iso.relabelPair ..).symm.emb).trans
    ((i.p.relabel (Plug.plug (fstA n.A l.A))).pair (j.p.relabel (Plug.plug (sndA n.A l.A))))⟩

lemma left_pair (i : m.Emb n) (j : d.Emb l) :
    (left ..).trans (i.pair j) = i.trans (left ..) := rfl

lemma right_pair (i : m.Emb n) (j : d.Emb l) :
    (right ..).trans (i.pair j) = j.trans (right ..) := rfl

end Machine.Emb
end

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F G : N} {A : Shape}

namespace Arc
variable {i : m.Emb n} {j : d.Emb l}

lemma Free.pair (hi : D.Free i) (hj : D.Free j) : D.Free (i.pair j) := by
  rw [D.free_iff] at *
  intro κ q hq
  rw [M.mul_entry] at hq
  obtain ⟨x, hx, ex⟩ := hi (q.submatrix id Sum.inl) (by
    rw [M.mul_entry]
    exact Matrix.ext fun a p => congrArg (fun z => z a (.inl p)) hq)
  obtain ⟨y, hy, ey⟩ := hj (q.submatrix id Sum.inr) (by
    rw [M.mul_entry]
    exact Matrix.ext fun a p => congrArg (fun z => z a (.inr p)) hq)
  refine ⟨fromCols x y, ?_, ?_⟩
  · rw [M.mul_entry] at hx hy ⊢
    refine Matrix.ext fun a k => ?_
    cases k with
    | inl k => exact congrArg (fun z => z a k) hx
    | inr k => exact congrArg (fun z => z a k) hy
  · rw [D.L.queries_pair_machine, ModeAlg.box, fromCols_mul_fromBlocks,
      Matrix.mul_zero, Matrix.mul_zero, add_zero, zero_add, ex, ey]
    exact Matrix.ext fun _ p => by cases p <;> rfl

lemma Legal.pair {X Y} (hx : D.Legal m X) (hy : D.Legal d Y) :
    D.Legal (m.pair d) (M.attach X 0 Y) := by
  have h := D.green_pair hx.green hy.green
  refine ⟨h.spread, h.pd, ?_⟩
  rw [D.L.fullCov_pair hx.margin.base hy.margin.base,
    ← M.attach_sub, sub_self, M.pd_attach_zero]
  exact ⟨hx.margin.diff, hy.margin.diff⟩

lemma At.pair {X Y} (hi : D.At i X) (hj : D.At j Y) :
    D.At (i.pair j) (M.attach X 0 Y) := by
  refine ⟨D.green_pair hi.green hj.green, hi.free.pair hj.free, ?_⟩
  rw [Arc.cov, Meter.cov, D.L.fullCov_pair hi.green.pd hj.green.pd, ← hi.cov, ← hj.cov]
  exact M.attach_submatrix _ _ _ i.a j.a

end Arc
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
