module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AnyMoment

/-!
# Coverage by exact marker charts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Filter Rain

set_option autoImplicit false

variable {R : Roster} {S : Shape R} {D : Setting R}
variable {B : Set R.I} {a : ℕ} {q : Eon}
variable {A C : R.Alg}

/-- For a raw test, on any perfect base change and slot:
if the slot is basic at all points, there is a marking. -/
def Shape.Comprehensive (S : Shape R) (x : S.atlas ⊤ A) : Prop :=
  ∀ {C : R.Alg} (_ : PerfectRing C R.p) (φ : A ⟶ C) j,
    (∀ (P : Prism R.k) (g : C ⟶ P.R),
      j ∈ rainBasic P ((S.atlas ⊤).map g ((S.atlas ⊤).map φ x))) →
    S.Markable ((S.atlas ⊤).map φ x) j

variable [PerfectRing A R.p] (h : q.Valid (S.arrow B) a)

/-- An exact marker chart on the branch, with inspector (including full raw point)
providing markings even on specialization. -/
structure MarkerChart (z : h.brooch.Z A) (i : Inspector S A) : Prop where
  low : (S.forget le_top).app i.x = h.brooch.f.app z
  comprehensive : S.Comprehensive i.x
  retained : ∃ b, b.inspector = i.aim B ∧ Badge.Seals b z.1.1

variable (O : Screen D S) (e : (O.level : ℕ∞) ≤ q.l)

variable {h} {z : h.brooch.Z A} {i : Inspector S A}

lemma MarkerChart.shift (m : MarkerChart h z i) {j} (hj : j ∈ (R.aim B).ker) :
    MarkerChart h z (j • i) := by
  obtain ⟨b,bi,k⟩ := m.retained
  refine ⟨m.low,m.comprehensive,b,?_,k⟩
  calc
    _ = ((1 : R.JAll) • i).aim B := by rw [one_smul,bi]
    _ = _ := by rw [Inspector.aim_smul, Inspector.aim_smul, map_one, show R.aim B j = 1 from hj]

def MarkerChart.sheet (m : MarkerChart h z i) (d : D.D) :
    h.brooch.markedSpace O e A :=
  ⟨(O.reading.pick i (D.plaques.diagram d),z), (O.reading.base ..).trans
    ((S.forget_forget _ _ e).symm.trans (congrArg _ m.low))⟩

/-- Over a marker chart the actual locus is a union of graphs: the
observations there for that label, allowing any change of the markings
outside B by constant shifts. (Equality by all geometric points.) -/
def CoversLocus (h : q.Valid (S.arrow B) a) : Prop :=
  ∀ {A : R.Alg} [PerfectRing A R.p] {z i} (m : MarkerChart h (A := A) z i)
    (d : D.D) (P : Prism R.k) (φ : A ⟶ P.R) (y : h.brooch.markedSpace O e P.R),
    y.1.2 = h.brooch.Z.map φ z →
      (point y P.star ∈ h.brooch.actualLocus O e d ↔
        ∃ j, ∃ hj : j ∈ (R.aim B).ker, y =
          (h.brooch.markedSpace O e).map φ ((m.shift hj).sheet O e d))

structure MarkerChartLaw (S : Shape R) : Prop where
  cover {B : Set R.I} {a : ℕ} {q : Eon} (h : q.Valid (S.arrow B) a)
    {A : R.Alg} [PerfectRing A R.p] (z : h.brooch.Z A) :
    Shape.WithCover (fun _ _ φ => ∃ i, MarkerChart h (h.brooch.Z.map φ z) i)
  graphs {D : Setting R} {O : Screen D S} (v : O.Valid) (B : Set R.I) (a : ℕ) :
    ∀ᶠ q in Eon.high, ∀ (h : q.Valid (S.arrow B) a) (e : (O.level : ℕ∞) ≤ q.l),
      CoversLocus O e h

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
