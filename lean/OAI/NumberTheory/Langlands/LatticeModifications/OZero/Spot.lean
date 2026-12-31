module

public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Currency

/-!
# Pointwise quotation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open scoped Ac

open Supply ArithmeticIntersections Arith Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}

variable (r : Station I l y) (q : Gears) (L : Micro → ℝ) (A : Badges)

/-- Pointwise unique fastest badge ("spot price"). -/
def First (i : I) (g : ℕ → Badge) : Prop :=
  ∀ z ∈ A.slots, g z ∈ A.atSlot z ∧
    ∀ b ∈ A.atSlot z, b ≠ g z →
      (r.x b).speed (r.micro i b) < (r.x (g z)).speed (r.micro i (g z))

def spot (i : I) : ℝ := by
  classical
  exact if h : ∃ g, First r A i g then r.finiteUnit q L A h.choose i else 0

lemma spot_eq {i g} (h : First r A i g) : spot r q L A i = r.finiteUnit q L A g i := by
  classical
  have ex : ∃ g, First r A i g := ⟨g,h⟩
  rw [spot, dite_eq_left ex]
  refine Finset.prod_congr rfl fun z hz => ?_
  obtain ⟨b,w⟩ := h z hz
  obtain ⟨c,u⟩ := ex.choose_spec z hz
  have eq : ex.choose z = g z := by
    by_contra ne
    exact (u _ b (Ne.symm ne)).not_gt (w _ c ne)
  rw [eq]

/-- Quotations accurate within an open-market tolerance set. -/
def Floats (T : I → Terrain l y) (z : I → Badge → ℕ)
    (A : Badges) (s : Set ℝ) (i : I) : Prop :=
  ∀ t : Terrain l y,
    let r := Terrain.land T t z
    let w := A.withZoom (z i)
    (∃ g, First r A i g) ∧
    r.actualMass A i / w.mass ∈ s ∧
    spot r q L A i / (T i).unit q w ∈ s

variable [HaveSys] {B : Base} {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] {f : Festival B P R} {T : I → Terrain l y}
  {t : Terrain l y} {z : I → Badge → ℕ} {A}

lemma Currency.floats (cash : Currency f l y) (h : (Terrain.land T t z).Valid U A)
    {s} (hs : s ∈ 𝓝 (1 : ℝ)) :
    ∀ᶠ i in U.f, Floats (f.gears S.chassis) f.finiteSpeed T z A s i := by
  obtain ⟨⟨g,fast⟩,hm,hu⟩ := cash h
  have year : ∀ᶠ i in U.f, First (Terrain.land T t z) A i g :=
    (eventually_all_finset _).mpr fun j hj =>
      (fast j hj).2.mono fun _ f => ⟨(fast j hj).1,f⟩
  filter_upwards [year, hm.eventually hs, (hu g fast).eventually hs] with i k m u
  intro v
  have k' : First (Terrain.land T v z) A i g := k
  simp only [Sigils.mass_withZoom, Terrain.unit_withZoom, spot_eq _ _ _ _ k']
  exact ⟨⟨_,k'⟩, m, u⟩

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
