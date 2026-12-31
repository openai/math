module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Walk
import OAI.NumberTheory.Langlands.LatticeModifications.Crossing

/-!
Visibility expansion on a sector.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Emission
open Supply Travel _root_.CategoryTheory Filter

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J} {β : TempoBand U} {γ : TempoBand V}
  {A : S.Patch} {B : T.Patch} {c g F : Face} {i j : S.Pad U}

lemma fits_narrow (le : c ⊆ g) (hi : A.Fits β g F i) :
    A.Fits β c F i :=
  Theme.Patch.fits ⟨le.trans hi.pal.1, hi.pal.2⟩ hi.in_time hi.works

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {D : Depot K}
  {x : Years K S} {y : Years K T}
  {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}

namespace Depot

structure Threshold (D : Depot K) (x : Years K S) (β : TempoBand U) (p : x.Buttons)
    (s : ℕ → ℕ) (A : S.Patch) (c g F : Face) : Prop where
  large : x.Ground β p s A g F
  le : c ⊆ g
  ne : c.Nonempty
  licenses {d m} : β.Over d F → d.Covers g → A.OK d m → D.Gate U x p s c g m

namespace Threshold

variable (h : D.Threshold x β p s A c g F)
include h

lemma small : x.Ground β p s A c F where
  toSunrise := h.large.toSunrise
  ne := h.ne
  sub := h.le.trans h.large.sub

lemma gate {d z m} (g0 : ((A.sector U g F).zone β).Station d z m) :
    D.Gate U x p s c g m := by
  apply h.licenses ((h.large.era.under g0.toLayout).mono g0.pal.2) _ g0.works
  intro a ha
  obtain ⟨b, hb, _, e⟩ := g0.small a ha
  rw [← e]
  exact hb.1

lemma gate_fits (hi : A.Fits β g F i) : D.Gate U x p s c g i.data :=
  h.gate hi

end Threshold
end Depot
end Emission
end OAI.NumberTheory.Langlands.LatticeModifications
