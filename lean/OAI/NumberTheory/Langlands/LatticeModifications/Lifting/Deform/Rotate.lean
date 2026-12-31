module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Chart
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Wk.Strict

/-!
# Rotating a chart
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

namespace Deform

open ActionA Wk Kronecker

variable {A H : Ac.{0}} [Tensor A] {T : ActionA H A} {ι : Type}

variable [Fintype ι]

omit [Fintype ι] in
theorem j_coherent : (J A ι).Coherent :=
  coherent (regular_coherent A)

theorem combine_rotate {G : Strict T} {R : Wk (J A ι) T} (y : ι → Mor R (tail G)) :
    combine (F := rotate (regular_coherent A) T G)
      (fun i => (rotate j_coherent T).map (y i)) =
      (rotate j_coherent T).map (combine y) := by
  unfold combine
  rw [AF.map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [AF.map_seq]
  rfl

theorem pencil_rotate {F G : Strict T} (a : ι → Mor F G) :
    pencil (fun i => (rotate (regular_coherent A) T).map (a i)) =
      (rotate j_coherent T).map (pencil a) :=
  combine_rotate (fun i => tail.map (a i))

variable [Abel H]

def Frame.rot (c : Frame ι T) (b : Flat T) :
    letI := Strict.abel b
    Frame ι (strictAction T) :=
  letI := Strict.abel b
  {
    F := rotate (regular_coherent A) T c.F
    G := rotate (regular_coherent A) T c.G
    f i := (rotate (regular_coherent A) T).map (c.f i)
    g i := (rotate (regular_coherent A) T).map (c.g i)
    P := rotate j_coherent T c.P
    Q := rotate j_coherent T c.Q
    i := (rotate j_coherent T).map c.i
    q := (rotate j_coherent T).map c.q
    d := (rotate j_coherent T).map c.d
    mono D := c.mono (J A ι D (tUnit A))
    epi D := c.epi (J A ι D (tUnit A))
    ker D := by rw [pencil_rotate]; exact c.ker (J A ι D (tUnit A))
    coker D := by rw [pencil_rotate]; exact c.coker (J A ι D (tUnit A))
  }

def Chart.rot (c : Chart ι T) (b : Flat T) :
    letI := Strict.abel b
    Chart ι (strictAction T) :=
  letI := Strict.abel b
  {
    toFrame := c.toFrame.rot b
    R := rotate j_coherent T c.R
    p := (rotate j_coherent T).map c.p
    y i := (rotate j_coherent T).map (c.y i)
    comm := by
      dsimp only [Frame.rot]
      rw [combine_rotate, ← AF.map_seq, c.comm]
      exact (rotate _ T).map_seq _ _
  }

theorem Chart.Pure.rot {c : Chart ι T} (hp : c.Pure) (b : Flat T) :
    letI := Strict.abel b
    (c.rot b).Pure :=
  fun u => hp ((J A ι).map u (aid (tUnit A)))

end Deform
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
