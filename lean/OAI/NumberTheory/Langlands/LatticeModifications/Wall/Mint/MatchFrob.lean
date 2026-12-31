module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.MatchBase
public import OAI.NumberTheory.Langlands.AG.KoszFrob
import OAI.NumberTheory.Langlands.AG.FrobLine

/-! # Frobenius compatibility of matching -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint

open AG Space Lab

lemma expPart_nsmul {ι : Type} [Finite ι] (j n : ℕ) (x : ι → ℝ) :
    expPart j (n • x) = (n^j:ℚ) • expPart j x := by
  simp only [expPart,map_nsmul]
  rw [smul_comm]
  congr 1
  rw [← Nat.cast_pow,Nat.cast_smul_eq_nsmul]
  simp only [nsmul_eq_mul,mul_pow,Nat.cast_pow]

namespace Node

variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [ZeroCast k p]
  {X Y : Node k}

lemma Map.kPull_frob (u : Map X Y) (x) :
    u.kPull (WK.frobG p x) = WK.frobG p (u.kPull x) := WK.pullG_frobG ..

variable {ι : Type} [Finite ι] {H : (ι → ℝ) →ₗ[ℝ] EPicR X.gd} {j : ℕ}

lemma Match.frob {x A} (h : X.Match H j x A) :
    X.Match H j (WK.frobG p x) ((p^j:ℚ) • A) := by
  have m {L : ELine X.gd} {z} (e : EPicR.cls L = H z) :
      EPicR.cls (L.frobPull p) = H (p • z) := by
    rw [map_nsmul,← e,EPicR.cls,ELine.cls_frobPull,map_nsmul]
    rfl
  induction h with
  | line _ _ e =>
    rw [WK.frobG_enlarge,WK.frobG_LE,← expPart_nsmul]
    exact .line _ _ (m e)
  | slice _ _ _ e g =>
    rw [WK.frobG_mul,WK.frobG_LE,WK.frobG_koszE,smul_sub,
      ← expPart_nsmul,← expPart_nsmul,smul_add]
    exact .slice _ _ _ (m e) (m g)
  | zero => rw [map_zero,smul_zero]; exact .zero
  | add _ _ a b => rw [map_add,smul_add]; exact a.add b
  | smul _ _ a => rw [map_smul,smul_comm]; exact a.smul _

end Node
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
