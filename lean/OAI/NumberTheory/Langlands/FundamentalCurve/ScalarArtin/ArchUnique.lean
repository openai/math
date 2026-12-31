module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin.Cell

/-! Hard scalar uniqueness at infinity. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin

open ArithmeticIntersections Arith Patch Filter

variable {B : Base} [B.Valid] [B.R.Grouping] [B.R.GroupingEval]
    (p : B.Prelim)
local notation "m" => B.artin F

variable [B.R.Ambient] [TotalOnKit B.R]
    {L : ℝ} {t : Tape B.P L} {l : t.Label G} (h : BeamScene l (B.artin F))

variable [SlopeTensor B.R] [EvalPointKit B.R] [HavePointCore] [RectangleTheory]

include p h

theorem arch_unique : (m).ArchUnique := by
  intro e d he hd
  by_contra ne
  have s : (m).Staged := ⟨_,_,_,h.toOrbitScene⟩
  let y : Bool → (B.compact none).Eval := Bool.rec e d
  have lit (i) : (m).Lit (y i) := by cases i; exact he; exact hd
  let pt (i) : (m).Pt := ⟨_, s.ng (lit i)⟩
  have pitch (i) := pitch_lit p s none _ (lit i) (pt i) rfl
  let U (i) := ({pt i} : Set (m).Pt)
  have fix (i) (z : Z) : z • pt i = pt i :=
    (pitch i z).mpr (by rw [wave_none]; trivial)
  have ho (i) : IsOpen (U i) := by
    rw [show U i = (fun z : Z => z • pt i) '' Set.univ from Set.ext (fun a => by
      constructor
      · rintro rfl; exact ⟨1,trivial,fix i _⟩
      · rintro ⟨z,-,rfl⟩; exact fix i _)]
    exact h.spec.orbit (pt i) _ isOpen_univ
  have disj : Pairwise (Function.onFun Disjoint U) := by
    have hne : pt false ≠ pt true := fun c => ne (congrArg WireSys.SubRightAct.Pt.toPoint c)
    rintro (_|_) (_|_) h
    · exact (h rfl).elim
    · exact Set.disjoint_singleton.mpr hne
    · exact Set.disjoint_singleton.mpr hne.symm
    · exact (h rfl).elim
  have bound : (2:ℝ) * (x G).mass ≤ 101 * 0.0205 := by
    have f := cash p h none y pt (fun _ => rfl) ho disj (fun _ hn i =>
      miss p s hn (by rintro _ rfl; exact pitch i))
      (x_good G) (fun i z _ => fix i z)
    suffices b : (Fintype.card Bool : ℝ) * (x G).mass ≤ 101 * cap none by simpa [cap] using b
    refine f (fun ε hε => ((eventually_ge_atTop _).and (eventually_all.mpr (fun i => ?_))).exists)
    exact h.fire_double (p.finite F none) (fun z => by
      rw [depth_lit p s none _ (lit i), wave_none]; trivial) hε
  linarith [x_mass G]

end OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin
