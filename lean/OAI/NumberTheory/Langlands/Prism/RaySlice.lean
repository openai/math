module

public import OAI.NumberTheory.Langlands.RankLimit.Reaches
public import OAI.NumberTheory.Langlands.Prism.RayLimit

/-!
# Solar charge on slices
-/

set_option autoImplicit false
public section

namespace OAI.NumberTheory.Langlands.Prism
open BT Filter

class FluidAPI : Prop where
  fluid {L X : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X] [CompleteSpace X]
    {o : X} (P : Prism L o) : P.Fluid

variable {I : Type} {U : UFrame I} {c : I → ℝ}
    {L : I → Type} {M : Type} {X Y : I → Type} {Z : Type}
    [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
    [CompleteLattice M] [Ranked M] [CutOK M]
    [∀ i, Lattice (X i)] [∀ i, Ranked (X i)] [∀ i, BT (X i)]
    [∀ i, Lattice (Y i)] [∀ i, Ranked (Y i)] [∀ i, BT (Y i)]
    [Lattice Z] [Ranked Z] [BT Z]
    {o : ∀ i, X i} {p : ∀ i, Y i} {b : Z}
    {k : ∀ i, L i}
    {R : RankLimit U (fun i => RankIcc (bot_le (a := k i))) c M}
    {T : BTLimit U p c b}
    {P : ∀ i, Prism (L i) (o i)}
    {Pc : ∀ i, Prism (RankIcc (bot_le (a := k i))) (p i)}
    {Q : Prism M b}
    {d : ∀ i, Dimmer (o i) (p i)}
    [∀ i, MetricSpace (X i)] [∀ i, BTMetric (X i)] [∀ i, CompleteSpace (X i)]
    [∀ i, MetricSpace (Y i)] [∀ i, BTMetric (Y i)] [∀ i, CompleteSpace (Y i)]
    [MetricSpace Z] [BTMetric Z] [CompleteSpace Z]


theorem Limits.claim_slice [FluidAPI] {f : ∀ i, Score (L i)} {F : Score M}
    (h : Limits Pc Q R T) (hd : ∀ᶠ i in U.f, Dims (P i) (Pc i) RankIcc.val (d i))
    (hf : ∀ᶠ i in U.f, (f i).L2) (hn : 0 ≤ F)
    (hr : R.Reaches (fun i => (f i).slice bot_le) F) :
    Q.Claim R T (fun i => (d i).restrict ((P i).send (f i))) F
      (fun i u => (P i).J (.ind u.val) ((P i).send (f i))) := by
  refine h.claim hr.hasScore hr.capsTrace hr.bounded hn
    (.of_forall fun _ => FluidAPI.fluid _) ?_
  filter_upwards [hd,hf] with i hd hf
  exact hd.tracks_slice (FluidAPI.fluid _) (FluidAPI.fluid _) hf

end OAI.NumberTheory.Langlands.Prism
