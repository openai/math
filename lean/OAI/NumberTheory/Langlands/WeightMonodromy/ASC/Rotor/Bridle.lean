module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.EchoCharge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadClear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LossMove

/-! Bundle transport for cabin weaving. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open scoped Ac

variable {R : Arith} (r : Regs finiteKit.groupoid R) (X : Row R.B)
    {A B : Alphabet}

/-- A weave simply adds a tile and transports by a bundle isomorphism. -/
theorem bridle (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) :
    ∃ E : Alphabet, ∃ e : (cabin r X A * r.row E).Iso (cabin r X B), ∀ u,
      r.weave X.bdl p u = e.bdlGen.hom.push (Sb.tensor u ⊤) := by
  obtain ⟨E, g, rfl⟩ := p.exists_gate
  refine ⟨E, (fold r X A E).trans (sleeve r X g), fun u => ?_⟩
  rw [Regs.weave_trans, weave_sleeve, weave_fold, ← Mor.seq_push]
  change _ = (R.gen.map ((fold r X A E).hom ≫ₐ (sleeve r X g).hom)).push _
  rw [R.gen.map_seq]
  rfl

variable [Ambient R] {v : R.Place} {s : Specialization v} {ι : Type} [Fintype ι]

theorem weave_lossAt [s.Good]
    (read : s.CanRead v.len) (hX : X.bdl.Neutral)
    (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (x : ι → (cabin r X A).bdl.Cut) :
    s.lossAt v.len (cabin r X B).bdl (fun i => r.weave X.bdl p (x i)) =
      s.lossAt v.len (cabin r X A).bdl x := by
  have move {U V : Row R.B} (e : U.Iso V) (x : ι → U.bdl.Cut) :
      s.lossAt v.len V.bdl (fun i => e.bdlGen.hom.push (x i)) = s.lossAt v.len U.bdl x :=
    s.lossAt_push .total (Specialization.monicHere_iso v U.bdl V.bdl e.bdlObj) x
  obtain ⟨E, e, he⟩ := bridle r X p
  simp only [he, Sb.tensor_top, ← Sb.pair_left]
  have pair : s.ReadPair v.len (cabin r X A).bdl (r.row E).bdl :=
    read.pair (hX.tensor (r.neutral A)) (r.neutral E) (cabin r X A).dim_pos (r.row E).dim_pos
  rw [move]
  refine (pair.loss_left x).trans ?_
  rw [show (r.row E).bdl.rank = 1 from r.dim E, one_mul]

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
