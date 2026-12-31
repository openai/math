module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Delivery
public import OAI.NumberTheory.Langlands.Jensen.Expression
public import OAI.NumberTheory.Langlands.Jensen.Stile
import OAI.NumberTheory.Langlands.Stiles

/-! # Delivery, thermal and expression passes together

Each thermal arena is all-open, gluing-closed, `MarkOn`-closed.
In scalar models such as each sample, we may continue with expressions
and even re-admit regular results (two-sided or harmonic valuation)
for more thermal motion.

See StileMotion for a useful thermal operation. -/

public section

namespace OAI.NumberTheory.Langlands
open Rack

namespace Jensen.Stile.Closed

open CategoryTheory.Langlands

universe u v
variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
    [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
    [LMS.CompletionTheory.{u}] [Subsingleton (Eval C)]
    {K : Type v} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]
    [NatTransferWorks.{u,v}] [TransferAPI.{u,v}]
    {D U : Set (BLine K)} {g : Set (BLine K) → Gens (FB.system C) K}
    (h : Stile.Closed D g) (o : IsOpen U) (s : U ⊆ D)
    {A : Row (FB C)} {x : K → FB.system C A}
    (r : RegOn U (fun z => A.asCell (x z)))

include h o s r

/-- Expression feedback, even with d₁ approximation (see CellExpr.limit). -/
theorem mem_of_both
    (p : CellExpr (g U) U .pos (fun z => A.asCell (x z)))
    (n : CellExpr (g U) U .neg (fun z => A.asCell (x z))) : x ∈ g U A :=
  (h.mem_iff o s).mpr (.of_signed
    (cellSignedOn_asCell.mp ((p.weak (h.onOpen o s)).signed r))
    (cellSignedOn_asCell.mp ((n.weak (h.onOpen o s)).signed r)))

theorem mem_of_expr {i}
    (p : CellExpr (g U) U i (fun z => A.asCell (x z)))
    (v : BLine.HarmOn U (fun z => rk (A.asCell (x z)))) : x ∈ g U A :=
  (h.mem_iff o s).mpr (cellMarkOn_asCell.mp (((p.weak (h.onOpen o s)).signed r).mark v))

end Jensen.Stile.Closed

namespace ArithmeticIntersections.Reel.Tested
open Jensen Arith

variable [LMS.RevalueAPI.{0}] [LMS.CompletionTheory.{0}] [LMS.HaveSections.{0,0}]
    {B : Base} [SlopeTensor B.R] {m : Marking B} {p : Nat.Primes} [(B.prime p).Central]
    [IsAlgClosed (Ground p)]
    (t : Tested m p) (h : m.SoundAt p) {S : StudyOf p} (a : S.Admissible)

include t h a

theorem thermal_sampled [GenericKit.{0}] [NatTransferWorks.{0,0}] [TransferAPI.{0,0}]
    (e : (B.prime p).Eval) (s : e.asLocal.Sample) :
    ∃ g, (fun U => graphed (s.good.emb e s.len_eq) U (m.expanded p e S U)) ≤ g ∧
      Stile.Closed S.region g ∧ ∀ U, S.Domain U → ExprComparison (g U) U := by
  obtain ⟨g,mn,c⟩ := Stile.extend (show Stile S.region
      (fun U => graphed (s.good.emb e s.len_eq) U (m.expanded p e S U)) from
    { anti := fun o d o' i => graphed_mono _ i (h.expanded.anti e ⟨a,o,d⟩ ⟨a,o',i.trans d⟩ i)
      onOpen := fun o d => t.sampled e s ⟨a,o,d⟩ })
  refine ⟨g,mn,c,?_⟩
  rintro U ⟨-,o,d⟩
  exact (c.onOpen o d).exprComparison o

theorem thermal_ordinary :
    ∃ g, (fun U => graphed (B.prime p).formalEmbedding U (m.ordinary p S U)) ≤ g ∧
      Stile.Closed S.region g :=
  Stile.extend
    { anti := fun o d o' i => graphed_mono _ i (h.ordinary_anti ⟨a,o,d⟩ ⟨a,o',i.trans d⟩ i)
      onOpen := fun o d => t.ordinary ⟨a,o,d⟩ }

end ArithmeticIntersections.Reel.Tested
end OAI.NumberTheory.Langlands
