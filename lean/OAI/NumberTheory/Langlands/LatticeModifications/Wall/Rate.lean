module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LintelOrchard
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Tracer

/-!
# Screen rates

Degree charged on the special fibre of a screen, by expectation over the labels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory MeasureTheory

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  {S : Shape R} {D : Setting R} {O : Layer S}


namespace Shape

open Classical in
/-- The local degree of a cycle against the Wing map.
Intended when that fibre is isolated here and dim X ≤ overhead. -/
def wingNumber (S : Shape R) {l : ℕ} [NeZero l] {X : Space R.k} (f : X ⟶ S.atlas l)
    (z : ECy X (S.overhead l)) (x : X (baseAlg R.k)) : ℚ :=
  epsilon fun q => ∀ {U : Space R.k} (u : U ⟶ X), PQPChart u → ∀ y, u.app y = x →
    q = localDegree ((u ≫ f) ≫ wing (f.app x)) ((ptIso _).hom ≫ ofPoint y)
      (ECy.eval u z) ((R.meadowOp _).eval (ptClass _))

end Shape

namespace Reading

def labelSample (r : Reading D O) (b : Badge S (baseAlg R.k))
    (v : O.sp (baseAlg R.k) → ℝ) : LocallyConstant D.Stone ℝ :=
  ⟨fun d => v (r.lands b d), by
    let : PerfectRing (baseAlg R.k) R.p := inferInstanceAs (PerfectRing R.k R.p)
    have h : IsLocallyConstant (r.lands b) := IsLocallyConstant.iff_isOpen_fiber.mpr (r.lc b.inspector)
    exact h.comp v⟩

/-- Stone landing at one badge; sample the total of Wing numbers over the landing. -/
def wingSample (r : Reading D O) [NeZero O.level] (b : Badge S (baseAlg R.k))
    {X : Space R.k} (f : X ⟶ O.sp) (z : ECy X (S.overhead O.level)) :
    LocallyConstant D.Stone ℝ :=
  r.labelSample b fun y =>
    ↑(∑ᶠ x : {x // f.app x = y}, S.wingNumber (f ≫ O.spBase) z x)

structure Rated (r : Reading D O) [NeZero O.level] (ν : D.Trace)
    (μ : Cup.Degree O.spAct.gd (S.overhead O.level)) : Prop where
  valid : μ.Valid
  orchard {I : Type} [Fintype I] {b : I → Badge S (baseAlg R.k)} :
    Orchard b O.level →
    ∀ {X : Space R.k} {f : X ⟶ O.sp}, Cup.Thin O.spAct.gd (S.overhead O.level) f →
    Set.range (ptMap (f ≫ O.spBase)) ⊆ (⋃ i, (b i).canopy O.level) →
    ∀ z, μ.mass f z = ∑ i, ν (r.wingSample (b i) f z) / R.Haar.real (b i).stabilizer

open Classical in
@[no_expose]
def rate (r : Reading D O) (ν : D.Trace) : Cup.Degree O.spAct.gd (S.overhead O.level) :=
  if _hl : NeZero O.level then
    if h : ∃ μ, r.Rated ν μ then h.choose else ⟨fun _ => 0⟩
  else ⟨fun _ => 0⟩

lemma rated_of [hl : NeZero O.level] {r : Reading D O} {ν : D.Trace} (h : ∃ μ, r.Rated ν μ) :
    r.Rated ν (r.rate ν) := by
  rw [rate,dite_eq_left hl,dite_eq_left h]
  exact h.choose_spec

end Reading
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
