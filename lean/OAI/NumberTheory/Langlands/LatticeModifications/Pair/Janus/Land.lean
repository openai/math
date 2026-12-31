module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Arch
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RectPipe

/-! # Connections at prescribed indices -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Janus

open CategoryTheory.Langlands
open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {x : Hall S} {y : Hall S} {z : Hall S} {M : Type}
  (D : Deal x y M) (D₀ : Deal z y M)
  (a : Arch x.toHouse z.toHouse)

/-- Holds at a prescribed source index. -/
def Connect (i : x.ix) (k : z.ix) :=
  ∃ c : a.Square (x.atom i) (z.atom k), ∀ j ω B, len S B = 1 →
    a.Match c (amp B (D.ker i j ω)) (amp B (D₀.ker k j ω))

-- As Arch.holds_batchL.
open Arch in
theorem connect_sum [TensorExact S] (ex : x.real.Exact) (ez : z.real.Exact) (ec : a.coeff.Exact)
    {I : Type} [Finite I] {i : I → x.ix} {k : I → z.ix}
    (h : ∀ j, Connect D D₀ a (i j) (k j)) :
    Connect D.batchL D₀.batchL a (Batch.sum i) (Batch.sum k) := by
  choose c m using h
  refine ⟨sum_square c, fun j ω B hB => ?_⟩
  change a.Match (sum_square c) (amp B (meet _)) (amp B (meet _))
  rw [amp_meet, amp_meet]
  refine match_meet ex ez ec fun v => ?_
  rw [← pull_amp_left, ← pull_amp_left]
  exact match_proj c ex ez ec v (m v j ω B hB)


variable (b : Booth z)

/-- Rendered contact on the common landing. -/
def echo (i : b.shape.Label) (j : y.ix) (Ω : M) (B : S) :
    Sb ((b.here.screen.view i) (b.here.w (B ⊗ₒ y.wire j))) :=
  ((z.atom (b.idx i)).run _).hom.push (z.real.sub (amp B (D₀.ker (b.idx i) j Ω)))

theorem land (g : a.Good) (ix : b.shape.Label → x.ix)
    (h : ∀ i, Connect D D₀ a (ix i) (b.idx i)) :
    ∃ p : Port x b.here, (∀ X, p.obj X = a.obj X) ∧ (∀ i, p.idx i = ix i) ∧ p.Good ∧
      ∀ i j Ω B, len S B = 1 → p.link D i j Ω B = echo D₀ b i j Ω B := by
  choose c m using h
  refine ⟨⟨a.send,a.seed,ix,fun _ => a.coeff,c⟩,
    fun _ => rfl, fun _ => rfl, ⟨fun _ => g.scale, g.shift⟩, fun i j Ω B hB => ?_⟩
  have e := m i j Ω B hB
  let T := B ⊗ₒ y.wire j
  let k := z.atom (b.idx i)
  have q : (a.run (c i) T).hom = (a.chart (c i) T).hom ≫ₐ (k.run T).hom := by
    change _ = (_ ≫ₐ (k.run T).inv) ≫ₐ _
    rw [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
  rw [Arch.Match] at e
  change (a.run (c i) T).hom.push (a.coeff.sub (x.real.sub (amp B (D.ker (ix i) j Ω)))) = _
  rw [e, q, Mor.seq_push, (a.chart _ _).hom_epic.push_pull]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Janus
