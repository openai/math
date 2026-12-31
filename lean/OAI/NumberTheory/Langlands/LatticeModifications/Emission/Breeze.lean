module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.Crossing

/-!
# Connected resize of a crossing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT Filter ArithmeticShtukas.Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
variable {S : Theme I} {T : Theme J}
variable {x : Years K S} {b : U.Branch V} {y : Years K T}

variable [Serre.Available.{0}] {k : Shift x b y} {p : x.Buttons} {q : y.Buttons}
    {s : ℕ → ℕ} {F g : Face}
variable {β : TempoBand U} {γ : TempoBand V} {A : S.Patch} {B : T.Patch}
    {r : Face → ℝ}

variable {m : S.Records} {n : T.Records} {d : ℝ}

omit [Serre.Available] in
theorem Years.Ground.resize (h : x.Ground β p s A g F) (a : x.Layouts)
    (ha : ∀ᶠ i in U.f, (a i).Valid) : (x.resize a).Ground β p s A g F :=
  ⟨h.toSunrise.resize a ha, h.ne, h.sub⟩

omit [Serre.Available] in
theorem Years.Grown.resize (h : x.Grown U p s F m)
    (a : x.Layouts) (ha : ∀ᶠ i in U.f, (a i).Valid) :
    (x.resize a).Grown U p s F m :=
  h.imp fun _ v => v.resize a ha

omit [Serre.Available] in
theorem Years.Incl.resize {n} (h : x.Incl U p s F m n d)
    (a : x.Layouts) (ha : ∀ᶠ i in U.f, (a i).Valid) :
    (x.resize a).Incl U p s F m n d :=
  ⟨h.src.resize a ha, h.tgt.resize a ha, h.aug⟩

variable {a : x.Layouts} {c : y.Layouts}

theorem Shift.Crossing.resize (h : k.Crossing β γ p q s A B g F r)
    (t : k.Connects a c)
    (ha : ∀ᶠ i in U.f, (a i).Valid) (hc : ∀ᶠ j in V.f, (c j).Valid) :
    (k.resize a c).Crossing β γ p q s A B g F r :=
  ⟨h.left.resize a ha, h.right.resize c hc, h.ignited.resize t, h.lets.resize a c⟩

theorem Shift.Air.resize (h : k.Air p q s F m n d) (t : k.Connects a c)
    (ha : ∀ᶠ i in U.f, (a i).Valid) (hc : ∀ᶠ j in V.f, (c j).Valid) :
    (k.resize a c).Air p q s F m n d :=
  ⟨h.ignited.resize t, h.src.resize a ha, h.tgt.resize c hc, h.links.resize a c, h.rate⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
