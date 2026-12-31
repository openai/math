module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge.Seal

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Polaris
import OAI.NumberTheory.Langlands.AG.SpaceLocal

/-!
Full marked branch over bounded pole space.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R) {m l : ℕ∞} {A : R.Alg}

class DuneLaw : Prop where
  lift (a : ℕ) : ZarSurj (S.target ⊤ S.fits_max (S.coreIncl a))
  relate {A : R.Alg} [PerfectRing A R.p] (b c : Badge S A) (e : b.pole = c.pole) :
    ∃! u : S.Actor ⊤ A, ∃ h : u.Fits 0, b.act u h = c


lemma pole_surjective [S.DuneLaw] [PerfectRing A R.p] [IsLocalRing A] :
    Function.Surjective (Badge.pole (S:=S) (A:=A)) := by
  intro x
  obtain ⟨a,h⟩ := S.exists_poleBound x
  obtain ⟨d,e⟩ := (DuneLaw.lift a h.lift).mem_of_localRing
  obtain ⟨b,hb⟩ := Badge.exists_seal_top d
  exact ⟨b, by rw [hb.pole,e,h.coreIncl_lift]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
