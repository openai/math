module

public import OAI.NumberTheory.Langlands.WireSys.Fan
public import OAI.NumberTheory.Langlands.WireSys.Amplifier.LiftAmp

/-!
# Lifting fan triangles through amplifiers

Common stored batteries; every crossing closes at exactly the
same battery. Common middle amplifier. Target need not be full.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.Fuze
open Amplifier

variable {C : Ac} [Tensor C] {S : Store} {B : ChartBook S}
  {M : PackOn B C}
  {I J K : Type} {U : UFrame I} {V : UFrame J} {W : UFrame K}
  {X X' : I → WireSys C} {Y Y' : J → WireSys C} {Z Z' : K → WireSys C}
  {D : ∀ i, (X i).Amplifier M (X' i)}
  {E : ∀ j, (Y j).Amplifier M (Y' j)}

abbrev amp (f : Fuze X Y) (d : ∀ i, (D i).Full)
    (E : ∀ j, (Y j).Amplifier M (Y' j)) : Fuze X' Y' :=
  fun i j => (d i).liftSpec (E j) (f i j)

theorem amp_close (f : Fuze X Y) (d : ∀ i, (D i).Full)
    (E : ∀ j, (Y j).Amplifier M (Y' j))
    (i j t) {A} (x) :
    (f.amp d E i j).sp (X := A) ((D i).close t x) =
      (E j).close t ((f i j).sp x) :=
  liftSpec_close ..

private theorem pulse {P Q : WireSys C} (D : P.Amplifier M Q)
    (t) {A} (x y) :
    dist (D.close (X := A) t x) (D.close t y) = dist x y :=
  (D.hide t).dist_app ..

variable {b : U.Branch V} {c : V.Branch W}
  {f : Fuze X Y} {g : Fuze Y Z} {h : Fuze X Z}

theorem Triangle.amp (H : Triangle b c f g h)
    (d : ∀ i, (D i).Full) (e : ∀ j, (E j).Full)
    (F : ∀ k, (Z k).Amplifier M (Z' k)) :
    Triangle b c (f.amp d E) (g.amp e F) (h.amp d F) := by
  filter_upwards [H] with i hi A x
  obtain ⟨t, w, rfl⟩ := d i x
  have m := hi _ w
  change Filter.Tendsto _ _ _ at m ⊢
  simpa only [amp_close, pulse] using m

theorem Twin.amp {I' J' : Type} {U' : UFrame I'} {V' : UFrame J'}
    {r : I' → I} {s : J' → J} {a : U'.Branch V'}
    {p : Fuze (X ∘ r) (Y ∘ s)}
    (H : Twin b a r s f p)
    (d : ∀ i, (D i).Full)
    (E : ∀ j, (Y j).Amplifier M (Y' j)) :
    Twin b a r s (f.amp d E) (p.amp (D := fun i => D (r i))
      (fun i => d (r i)) (fun j => E (s j))) := by
  refine ⟨H.bridges, ?_⟩
  filter_upwards [H.near] with i hi A x
  obtain ⟨t, w, rfl⟩ := d (r i) x
  have m := hi _ w
  change Filter.Tendsto _ _ _ at m ⊢
  refine m.congr fun j => ?_
  exact ((congrArg₂ dist (liftSpec_close (d _) _ (p i j) t w)
    (f.amp_close d E (r i) (s j) t w)).trans (pulse ..)).symm

theorem amp_id {P Q : WireSys C} {L : P.Amplifier M Q} (d : L.Full)
    {e : P.Spec P} (he : ∀ A (x : P.pred A), e.sp x = x)
    (A) (x : Q.pred A) :
    (d.liftSpec L e).sp x = x := by
  obtain ⟨t,w,rfl⟩ := d x
  rw [liftSpec_close, he]

end OAI.NumberTheory.Langlands.WireSys.Fuze
