module

public import OAI.NumberTheory.Transcendence.Geo.PD.Smooth
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCDefs
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed

/-! # Labeled SNC strata in SFT as Thom pairs
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.SFT

universe u

variable {S : Scheme.{u}} {X Y U : SFT S} {ι : Type*} {D : ι → X.X.IdealSheafData}

lemma Hom.snc_comap (f : Y ⟶ X) [Smooth f.hom] (h : X.π.SNC D) :
    Y.π.SNC (fun i => (D i).comap f.hom) := by
  rw [← f.over]
  exact h.precomp _

lemma Hom.snc_label (f : Y ⟶ X) [IsClosedImmersion f.hom]
    (h : X.π.SNC D) (i : ι) (he : f.hom.ker = D i) :
    Y.π.SNC (fun j : {j // j ≠ i} => (D j).comap f.hom) := by
  rw [← f.over]
  exact h.stratum_one i he

lemma Hom.rdim_label (f : Y ⟶ X) [IsClosedImmersion f.hom]
    (h : X.π.SNC D) (i : ι) (he : f.hom.ker = D i) (y : Y.X) :
    X.π.rdim (f.hom y) = Y.π.rdim y + 1 := by
  rw [← f.over]
  simpa using (h.sncAt _).rdim_stratum_range
    (Function.injective_of_subsingleton (fun _ : Unit => i))
    (show f.hom.ker = _ by simpa using he) (z := y)

lemma TruePair.thomPair_label {f : Y ⟶ X} {g : U ⟶ X}
    (p : TruePair f g) (h : X.π.SNC D) (i : ι) (he : f.hom.ker = D i) :
    ThomPair f g 1 :=
  have := p.closed
  ⟨p, h.smooth, (f.snc_label h i he).smooth, f.rdim_label h i he⟩

lemma snc_closedSub (h : X.π.SNC D) (i : ι) :
    (X.closedSub (D i)).π.SNC
      (fun j : {j // j ≠ i} => (D j).comap (X.closedImm (D i)).hom) :=
  (X.closedImm (D i)).snc_label h i (X.ker_closedImm _)

lemma pureDim_closedSub (h : X.π.SNC D) (i : ι) {d : ℕ}
    (hd : ∀ x, X.π.rdim x = d) (y : (X.closedSub (D i)).X) :
    (X.closedSub (D i)).π.rdim y = d - 1 := by
  have := (X.closedImm (D i)).rdim_label h i (X.ker_closedImm _) y
  rw [hd] at this
  omega

end AlgebraicGeometry.SFT
