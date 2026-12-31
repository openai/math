module

public import OAI.NumberTheory.Langlands.Tiller
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Walk
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome

/-! # Availability on bare steps -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG Lab PIT Supply Bench ArithmeticShtukas.Caravel

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I : Type} {S : Theme I}

variable (x : Years K S) (U : UFrame I) (c : Seal.Mode)
  (F : Face) (m n t : S.Records)

variable {x U F m n t}
variable {p : x.Buttons} {s : ℕ → ℕ}

variable [DayLaw] [BookLaw] [SealLaw]

theorem Years.Incl.landing {r : ℝ} (i : x.Incl U p s F m n r) :
    Nonempty (x.Landing U c F m n) := by
  obtain ⟨d, h⟩ := i.src
  obtain ⟨e, k⟩ := i.tgt
  let u := (h.sale c k i.aug).admit
  exact ⟨⟨u.includes, u.gen.some⟩⟩

variable {c}
  {d : (x.venue U c F m).C ⟶ (x.venue U c F n).C}

theorem Depot.Step.tiller (i : (bareDepot K c).Step U x p s F m n t d) :
    Nonempty (x.Tiller U c F m n t d) :=
  ⟨⟨(i.left.landing c).some, (i.right.landing c).some, i.iso, Tack.spin i.eq⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
