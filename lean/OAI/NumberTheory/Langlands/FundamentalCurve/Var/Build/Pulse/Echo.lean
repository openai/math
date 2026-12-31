module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Vessel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Pulse.Listen
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Parallel


/-!
# Ships listening
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable [Ready t] [Serre.Available.{0}]
variable {A B : Shape} {ι κ : Type}
variable (m n : Machine (palette T))

namespace Pulse
open Ctx Emb
variable (p : Pulse T A) (q : Pulse T B)
variable (f : A.pos ↪ m.A.pos) (g : B.pos ↪ n.A.pos)
variable (i : Tick)

def ping := p.listen i ((deck m).row i ∘ Sum.inl ∘ f)

def echo := ((vessel m).inc i).pull (p.ping m f i)

lemma echo_off (h : p.live = false) : p.echo m f i = ⊤ := by
  rw [echo,ping,p.listen_off _ _ h,Mor.pull_top]

lemma core_ping : t.s.Core _ (p.ping m f i) :=
  p.core_listen _ _ ((deck m).paper.tick i).clear

lemma core_echo : t.s.Core (R.ofN _) (p.echo m f i) :=
  Ready.valid.act.core_pull (p.core_ping m f i) (R.neutral_ofN _) ((vessel m).int _)

lemma act_echo {z : Tick → TimeGroup G} {w}
    (h : Tendsto z later (𝓝 w)) :
    t.s.act (R.ofN _) (z i) (p.echo m f i) = (p.move h).echo m f i := by
  rw [echo,Ready.valid.act.act_pull (p.core_ping ..) (R.neutral_ofN _) ((vessel m).int _),
    ping,p.act_listen _ _ ((deck m).paper.tick i).clear h]
  rfl

lemma ping_joint :
    (p.ping m f i).tensor (q.ping n g i) =
      (p.join q).listen i
        (fun j ↦ (whole m n).row i
          (Sum.map Sum.inl Sum.inl ((f.sumMap g) j))) := by
  rw [listen_join,Sb.tensor_eq_inf,← insertA_inl,← insertA_inr,
    ping,ping,insert_listen,insert_listen]
  rfl

lemma echo_link (l : Link m n) :
    (R.nGen.map (l.l i).hom).push ((p.echo m f i).tensor (q.echo n g i)) =
      (p.join q).echo (m.pair n) (f.sumMap g) i := by
  rw [echo,echo,← pre_tensor _ _ ((vessel m).mono _) ((vessel n).mono _)]
  refine (l.load i _).trans (congrArg _ ?_)
  rw [ping_joint,insert_listen]
  simp only [l.rows,ping]
  apply congrArg
  funext j
  cases j <;> rfl

end Pulse
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
