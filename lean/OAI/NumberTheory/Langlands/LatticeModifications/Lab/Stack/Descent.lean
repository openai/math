module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stack.Tier
public import OAI.NumberTheory.Langlands.Fractions.DGFractions
import OAI.NumberTheory.Langlands.DG.FullStable

/-! # Descent of the clean splitting -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stack

open DG CategoryTheory Filter Limits

variable {ι : Type} {L : Lab ι}
  {I : Type} {U : UFrame I}
  {J : I → Type} {V : ∀ i, UFrame (J i)}
  {K : Type} {W : UFrame K}
  {s : Stack U V W L} {d : ℕ}

open CategoryTheory.Functor

namespace Tier
variable (t : s.Tier)

/-- Clean comparison. -/
abbrev Compares (p : s.F.cat ⟶ s.N.cat) :=
  (s.incl.h ⋙ s.F.q.h) ⋙ p.h ≅ t.send.h ⋙ s.N.q.h

end Tier

abbrev image (s : Stack U V W L) := s.F.q.comp s.incl.enh

theorem image_h (s : Stack U V W L) :
    s.image.h = s.incl.h ⋙ s.F.q.h := by
  rw [image, DGCat.Obj.comp_h, Strict.enh_h]

theorem incl_full (s : Stack U V W L) : s.incl.h.Full :=
  (s.F.pre.ι_qff _).full

namespace Good

variable [BookLaw] (g : s.Good d)
include g

theorem stable : Stable s.clean :=
  have := g.flat.inPrint.valid.pre_stable
  s.F.pre.stable_full s.stable_clean

theorem fractions : Fractions (fun x => s.F.kernel x.1) s.image.h := by
  have v := g.flat.inPrint.valid
  have := v.pre_stable
  have := g.stable
  have := s.incl_full
  rw [s.image_h]
  refine v.verdier.toFractions.restrict (A := s.F.pre.triCat) (B := s.F.cat.triCat)
    (C := s.clean.triCat) s.incl.h ?_ ?_
  · have e := s.image.exact
    rw [image_h] at e
    exact e
  · intro x
    obtain ⟨m⟩ := g.mop x
    exact ⟨m.y,m.out,(m.flatIso g).isIso_hom⟩

theorem desc [RoofLaw] (t : s.Tier) :
    ∃ p, Nonempty (t.Compares p) := by
  have := g.stable
  obtain ⟨p,⟨i⟩⟩ := g.fractions.desc_iso (s.N.q.comp t.send) (fun x h =>
    g.nested.inPrint.valid.verdier.isZero_iff.mpr
      (g.stack_neg (y := (t.link x).y) (t.link x).piled h))
  have e : s.image.h ⋙ p.h ≅ t.send.h ⋙ s.N.q.h :=
    eqToIso (p.comp_h _).symm ≪≫ isoH i ≪≫ eqToIso (s.N.q.comp_h _)
  rw [image_h] at e
  exact ⟨DMap.mk p, ⟨isoWhiskerLeft _ (DMap.hMk p) ≪≫ e⟩⟩

end Good
end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stack
