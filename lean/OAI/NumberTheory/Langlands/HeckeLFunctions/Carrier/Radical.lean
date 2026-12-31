module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Conclusion
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Bound
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Sharp

/-! The nuclear inequality. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier

open FundamentalCurve Forms _root_.CategoryTheory TimeGroup
open scoped Ac
attribute [local instance low] InnerProductSpace.complexToReal

variable {n : ℕ}

private theorem absolute (p : PairIdx n) (x : Fin n → ℝ) :
    |x p.i + x p.j| ≤ ∑ i, |x i| := by
  refine (abs_add_le ..).trans ?_
  have e : ∑ i ∈ {p.i, p.j}, |x i| = |x p.i| + |x p.j| := by simp [p.ne]
  rw [← e]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => abs_nonneg _)

open Pairing

variable {k : Type} [Field k] [Points k] [Points.HeightAPI k]
  {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
  {D : Dock T k} [D.U.W.Laws] {d : D.Valid} {u : Aim D} {f : D.U.G.Z → T.Z}
  {M : Mosaic T n} {C : Fan.Chart T n} {v : (D.venue M C).Valid} {a : v.hall.Action}
  {m : Metering D.U.K}

theorem Rail.report (r : Rail (v.colors a) m)
    (p : r.plane.Valid) (s : System r.plane.disks)
    (door : Door d u M r.plane) (g : Gale u f)
    (im : m.Imprints) (sharp : a.axes.Sharp m) :
    Report d u M r.plane where
  colors := rfl
  scalars := rfl
  door := door
  valid := p
  system := s
  bounds := {
    projective := s.norm
    trace := s.trace _
    motion b := bounds door g b p rfl s
    nuclear t i := by
      refine max_le ((absolute i _).trans (s.trace _ _))
        (r.estimate p im s ?_)
      intro b
      obtain ⟨a, e⟩ := sharp b.act b.rat b.good b.tracks
      exact ⟨a, fun h => e h t i⟩
  }

end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier
