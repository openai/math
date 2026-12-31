module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drop.LatStatement

/-!
# Noetherian induction for the extension property
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Drop

open AG Function

open Ideal TopologicalSpace

variable {p : ℕ} [Fact p.Prime]
variable {n : ℕ}
variable {A : Type} [CommRing A]
variable {B : Type} [CommRing B]
variable [Algebra A B]

local notation "W" => WittVector p
local notation "V" A => Fin n → W A

/-- The vector satisfies the lattice condition at all geometric points of the closed subset. -/
def Good (M : Matrix (Fin n) (Fin n) (W B)) (I : Ideal A) (v : V A) : Prop :=
  ∀ {E : Type} [Field E] [IsAlgClosed E] (g : B →+* E),
    I ≤ RingHom.ker (g.comp (algebraMap A B)) →
    Belongs M g (go (g.comp (algebraMap A B)) v)

def Close (I : Ideal A) (v w : V A) : Prop :=
  go (Ideal.Quotient.mk I) v = go (Ideal.Quotient.mk I) w

variable {I J : Ideal A} {u v w : Fin n → WittVector p A}

lemma close_iff :
    Close I v w ↔ ∀ i j, (v i).coeff j - (w i).coeff j ∈ I := by
  constructor
  · intro h i j
    exact Ideal.Quotient.eq.mp (congrArg (fun x : V (A ⧸ I) ↦ (x i).coeff j) h)
  · intro h
    ext i j
    exact Ideal.Quotient.eq.mpr (h i j)

lemma Close.mono (h : Close I v w) (le : I ≤ J) : Close J v w :=
  close_iff.mpr fun i j ↦ le (close_iff.mp h i j)

lemma Close.go_eq {C : Type} [CommRing C] (h : Close I v w)
    (f : A →+* C) (hf : I ≤ RingHom.ker f) : go f v = go f w := by
  ext i j
  exact sub_eq_zero.mp ((map_sub f _ _).symm.trans (hf (close_iff.mp h i j)))

variable {M : Matrix (Fin n) (Fin n) (WittVector p B)}

lemma Good.mono (h : Good M I v) (le : I ≤ J) : Good M J v :=
  fun g hg ↦ h g (le.trans hg)

lemma Good.replace (h : Good M I v) (e : Close I w v) : Good M I w := by
  intro E _ _ g hg
  rw [e.go_eq _ hg]
  exact h g hg

lemma Good.inf (h : Good M I v) (h' : Good M J v) : Good M (I ⊓ J) v := by
  intro E _ _ g hg
  rcases (RingHom.ker_isPrime (g.comp (algebraMap A B))).inf_le.mp hg with hg | hg
  · exact h g hg
  · exact h' g hg

/-- Extend from any closed set by the closed set cut out by I. -/
def Extends (M : Matrix (Fin n) (Fin n) (W B)) (I : Ideal A) : Prop :=
  ∀ (J : Ideal A), J.IsRadical → ∀ v : V A, Good M J v →
    ∃ w, Good M I w ∧ Close J w v

lemma extends_top : Extends M (⊤ : Ideal A) :=
  fun _ _ v h ↦ ⟨v, h.mono le_top, rfl⟩

lemma Extends.inf (h : Extends M I) (h' : Extends M J) (hI : I.IsRadical) :
    Extends M (I ⊓ J) := by
  intro L hL v hv
  obtain ⟨w, hw, ew⟩ := h _ hL v hv
  obtain ⟨u, hu, eu⟩ := h' _ (hI.inf hL) w (hw.inf (hv.replace ew))
  exact ⟨u, Good.inf (hw.replace (eu.mono inf_le_left)) hu, Eq.trans (eu.mono inf_le_right) ew⟩

open PrimeSpectrum

/-- Reduce extension to a prime, assuming the result on strict subloci.

Noetherian induction in the style of
`TopologicalSpace.NoetherianSpace.exists_finite_set_closeds_irreducible`. -/
lemma extends_induction [NoetherianSpace (PrimeSpectrum A)]
    (step : ∀ (I : Ideal A) [I.IsPrime],
      (∀ J : Ideal A, J.IsRadical → I < J → Extends M J) → Extends M I)
    (I : Ideal A) (hI : I.IsRadical) : Extends M I := by
  suffices ∀ Z : Closeds (PrimeSpectrum A),
      Extends M (vanishingIdeal (Z : Set (PrimeSpectrum A))) by
    simpa [vanishingIdeal_zeroLocus_eq_radical, radical_eq_iff.mpr hI] using
      this ⟨_, isClosed_zeroLocus (I : Set A)⟩
  intro Z
  apply wellFounded_lt.induction Z
  clear Z
  intro Z ih
  obtain rfl | hn := eq_or_ne Z ⊥
  · simpa using (extends_top (A := A) (M := M))
  by_cases hp : IsPreirreducible (Z : Set (PrimeSpectrum A))
  · have := isIrreducible_iff_vanishingIdeal_isPrime.mp ⟨Closeds.coe_nonempty.mpr hn, hp⟩
    apply step
    intro J hr hJ
    have e : vanishingIdeal (zeroLocus (J : Set A)) = J :=
      (vanishingIdeal_zeroLocus_eq_radical J).trans (radical_eq_iff.mpr hr)
    have sub := zeroLocus_anti_mono_ideal hJ.le
    rw [zeroLocus_vanishingIdeal_eq_closure, Z.isClosed.closure_eq] at sub
    rw [← e]
    exact ih ⟨_, isClosed_zeroLocus _⟩ (lt_of_le_of_ne (b := Z) sub (fun e' ↦
      hJ.ne (by rw [← e']; exact e)))
  rw [isPreirreducible_iff_isClosed_union_isClosed] at hp
  push Not at hp
  obtain ⟨U, V', hU, hV, h, hu, hv⟩ := hp
  lift U to Closeds (PrimeSpectrum A) using hU
  lift V' to Closeds (PrimeSpectrum A) using hV
  have e : Z = Z ⊓ U ⊔ Z ⊓ V' := by rw [← inf_sup_left]; exact left_eq_inf.mpr h
  rw [e, Closeds.coe_sup, vanishingIdeal_union]
  change ¬Z ≤ U at hu
  change ¬Z ≤ V' at hv
  exact Extends.inf (ih _ (inf_lt_left.mpr hu)) (ih _ (inf_lt_left.mpr hv))
      (isRadical_vanishingIdeal _)

end OAI.NumberTheory.Langlands.LatticeModifications.Drop
