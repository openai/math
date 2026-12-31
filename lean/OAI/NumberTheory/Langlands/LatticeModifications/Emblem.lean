module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrownSeat
public import OAI.NumberTheory.Langlands.LatticeModifications.Rise.Guard
public import OAI.NumberTheory.Langlands.LatticeModifications.Legend.Patch

/-!
The Legend of a Crown; the Emblem patch of any Census.

To uniformly accommodate unary provinces we allow some flexibility: a
Legend is *legitimate* if it looks like our canonical one on poses with
enough slots (and may fill in all other slots arbitrarily).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

variable {l : S.Scope p} {I : Type}
variable {y : ℕ → S.QuakeShape} {Z : Finset ℕ} {σ : Type}

namespace Rise.Guard

variable {g : Rise l I} (G : g.Guard y Z)

def tint : S.Tints Z →ₗ[ℝ] g.Pigments :=
  LinearMap.pi fun i => LinearMap.proj (G.index i)

def mix (w : g.Wheel σ) : S.Tints Z →ₗ[ℝ] σ → ℝ :=
  w.symm.toLinearMap.comp G.tint

theorem tint_apply (u i) : G.tint u i = u (G.index i) := rfl

theorem mix_apply (w : g.Wheel σ) (u) :
    w (G.mix w u) = G.tint u :=
  w.apply_symm_apply _

end Rise.Guard

variable [Fintype I] [DecidableEq I]
variable {g : Rise l I} {D : Diadem g} (k : Crown D)

namespace Crown

variable (G : g.Guard y Z) (w : g.Wheel σ)

/-- Choices of location function (free on too-small poses). -/
structure Scroll where
  site {v : Venue l y} {Z'} : v.Pose Z' → k.B.Site
  eq_loc {v : Venue l y} {Z'} (h : Z ⊆ Z') (x : v.Pose Z') :
    site x = k.loc _ (G.sites h x)

def scroll : k.Scroll G where
  site {_ Z'} x := if h : Z ⊆ Z' then k.loc _ (G.sites h x) else k.anchor
  eq_loc h _ := dite_eq_left h

variable {k G} in
/-- Legend with given choice of locations. -/
abbrev Scroll.legend (b : k.Scroll G) : Legend l y Z σ where
  O := k.O w
  mix := G.mix w
  loc := b.site

abbrev legend : Legend l y Z σ := (k.scroll G).legend w

/-- The legend arises from this crown with these choices of slot index
and pigment wheel. Locations can be arbitrary for incomplete poses. -/
def Legitimate (L : Legend l y Z σ) : Prop :=
  ∃ b : k.Scroll G, b.legend w = L

variable {k G} in
theorem Scroll.legitimate (b : k.Scroll G) : k.Legitimate G w (b.legend w) :=
  ⟨b,rfl⟩

theorem legitimate : k.Legitimate G w (k.legend G w) :=
  (k.scroll G).legitimate w

end Crown

namespace Census

/-- Emblematic Legends are legitimate for a crown approved by the census,
and active at a venue where the diadem fits. -/
def emblem (c : Census) (l : S.Scope p) : Legend.Patch l where
  ok {y Z σ} L v :=
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
      (g : Rise l I) (D : Diadem g) (k : Crown D) (G : g.Guard y Z) (w : g.Wheel σ),
      c.accept k ∧ k.Legitimate G w L ∧ D.Fits (G.tags v)

end Census

theorem Crown.Legitimate.ok {c : Census} {k : Crown D}
    {G : g.Guard y Z} {w : g.Wheel σ} {L : Legend l y Z σ} {v}
    (h : k.Legitimate G w L) (a : c.accept k) (f : D.Fits (G.tags v)) :
    (c.emblem l).ok L v :=
  ⟨I, _, _, g, D, k, G, w, a, h, f⟩

end OAI.NumberTheory.Langlands.LatticeModifications
