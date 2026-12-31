module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Pane
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.DeletionAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.ViewGeometry

/-!
# Support property for recognition on one stage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Sites Shape PrimeSpectrum CategoryTheory

variable {k l : Type} [CommRing k] [CommRing l] {D : Display k} {E : Display l}

/-- Patch is fppf locally principal. -/
def Thin (U : D.Patch) : Prop :=
  ∀ X, Locally X (fun Y _ => ∃ b, U.on Y = basicOpen b)

theorem CutPatch.thin {U : D.Patch} (h : CutPatch U) : Thin U :=
  fun _ => Locally.all fun Y _ => h Y

theorem thin_view [IsPrest D] [IsPrest E] {e : Retag k l} (f : View e D E) [IsDenseView f]
    (U : E.Patch) : Thin (U.view f) ↔ Thin U := by
  refine ⟨fun h X => (f.hit X).bind ?_, fun h X => f.comapLocally (h (f.obj X))⟩
  rintro _ _ ⟨Y,g,i,rfl⟩
  suffices l : Locally (f.obj Y) (fun Z _ => ∃ b, U.on Z = basicOpen b) from l.pull g
  refine f.mapLocally (h Y) ?_
  rintro Z _ ⟨b,h⟩ T a
  have h' : U.on (f.obj Z) = basicOpen b := h
  exact ⟨_,by rw [← U.map a,h',preimage_basicOpen]⟩

/-- Can test local principality at actual Zariski points. -/
def Narrow (D : Display k) : Prop :=
  ∀ U : D.Patch, Thin U → ∀ X p, SingleAt (U.on X) p

def Escapes (U : Nat.Primes → D.Patch) : Prop :=
  (∀ p, CutPatch (U p)) ∧
  ∀ (I : Cof) (V : D.Patch), (∀ p ∈ I.val, U p ⊔ V = ⊤) →
    (∀ X t, (∀ p ∉ I.val, t ∈ (U p).on X) → SingleAt (V.on X) t) →
      ∀ X t, (∀ p ∉ I.val, t ∈ (U p).on X) → t ∈ V.on X

def Lamps (P : Pseudo k Timed) : Prop :=
  (∃ U, Indexed P U ∧ Escapes U) ∧ (∀ I, Narrow (P.obj ⟨right I⟩))

theorem Lamps.deletion {P : Pseudo k Timed} (l : Lamps P) : Deletion P := by
  obtain ⟨⟨_,h,-⟩,-⟩ := l
  exact ⟨_,h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
