module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Chart
public import OAI.NumberTheory.Langlands.AFExact

/-!
# Pushing frames along exact functors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

namespace Deform

open ActionA Wk Kronecker

variable {A H : Ac.{0}} [Tensor A] {T : ActionA H A} {ι : Type}

variable {B : Ac.{0}} {S : ActionA B A} [Fintype ι]

theorem combine_post {G : Strict S} {R : Wk (J A ι) S}
    (I : Wk S T) (y : ι → Mor R (tail G)) :
    combine (F := post I G) (fun i => (post I).map (y i)) =
      (post I).map (combine y) := by
  unfold combine
  rw [AF.map_sum]
  exact Finset.sum_congr rfl (fun i _ => ((post I).map_seq (y i) (link G i)).symm)

theorem pencil_post {F G : Strict S} (I : Wk S T) (a : ι → Mor F G) :
    pencil (fun i => (post I).map (a i)) = (post I).map (pencil a) :=
  combine_post I (fun i => tail.map (a i))

variable [Abel B] [Abel H]

def Frame.push (c : Frame ι S) (I : Wk S T) (ex : (af I).Exact) : Frame ι T where
  F := post I c.F
  G := post I c.G
  f i := (post I).map (c.f i)
  g i := (post I).map (c.g i)
  P := post I c.P
  Q := post I c.Q
  i := (post I).map c.i
  q := (post I).map c.q
  d := (post I).map c.d
  mono D := ex.map_monic (c.mono D)
  epi D := ex.map_epic (c.epi D)
  ker D := by rw [pencil_post]; exact ex.map_exact (c.ker D)
  coker D := by rw [pencil_post]; exact ex.map_exact (c.coker D)

def Chart.push (c : Chart ι S) (I : Wk S T) (ex : (af I).Exact) : Chart ι T where
  toFrame := c.toFrame.push I ex
  R := post I c.R
  p := (post I).map c.p
  y i := (post I).map (c.y i)
  comm := by
    change (post I).map c.p ≫ₐ (post I).map c.d =
      combine (F := post I c.G) _ ≫ₐ (post I).map c.q
    rw [combine_post, ← AF.map_seq, c.comm, AF.map_seq]

end Deform
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
