module

public import OAI.NumberTheory.Transcendence.Deep.Fontaine.PD

/-! Algebra maps of truncated crystalline period rings. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.PD

variable (p : ℕ) [Fact p.Prime]
variable {R S : Type*} [CommRing R] [CommRing S] [FontaineBase p R] [FontaineBase p S]
variable (L N : ℕ∞) (f : R →+* S)

def mapAlg : PD p R L N →ₐ[ℤ_[p]] PD p S L N where
  __ := PD.map p L N f
  commutes' := (whole _ _ _ _).map_zp _

@[simp] lemma mapAlg_apply (x) :
    mapAlg p L N f x = PD.map p L N f x := rfl

variable {p L N} {L' N' : ℕ∞} (hl : L' ≤ L) (hn : N' ≤ N)

def lowerAlg : PD p R L N →ₐ[ℤ_[p]] PD p R L' N' where
  __ := lower hl hn
  commutes' := (whole _ _ _ _).map_zp _

@[simp] lemma lowerAlg_apply (x : PD p R L N) :
    lowerAlg hl hn x = lower hl hn x := rfl

end OAI.NumberTheory.Transcendence.Deep.PD
