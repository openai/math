module

public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Profile

/-!
# Period coefficients over integers of algebraic closure
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Deep

noncomputable section

lemma Inversion.precomp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (hf : Function.Bijective f) (r : R) (g : S →+* T)
    (hg : Inversion (f r) g) : Inversion r (g.comp f) where
  unit := hg.unit
  clear x := by
    obtain ⟨n, b, e⟩ := hg.clear x
    obtain ⟨a, rfl⟩ := hf.surjective b
    exact ⟨n, a, e⟩
  reflect e := by
    obtain ⟨n, h⟩ := hg.reflect e
    exact ⟨n, hf.injective (by rw [map_mul, map_mul, map_pow]; exact h)⟩

namespace RingProfile

open Arith.Local

variable (p : ℕ) [Fact p.Prime]
local notation "R" => (integers (Qpbar p))
local notation "O" => (integers ℂ_[p])
local notation "i" => algebraMap R O

structure Algebraic : Prop where
  base : FontaineBase p R
  inclusion (x : R) : (i x : ℂ_[p]) = (x : Qpbar p)
  ainf : Function.Bijective (Ainf.map p i)
  pd (L N) : Function.Bijective (PD.map p L N i)
  -- In terms of PP.inc of PPTrunc, this is Inversion p (inc p L).toRingHom.
  inversion (L) : Inversion (p : PD p R L ⊤)
    (BT.inc.toRingHom.comp (PD.map p L ⊤ i))

theorem algebraic : Algebraic p := by
  have ha := Ainf.map_bij _ (PA.redQbar p)
  have hp (L N) : Function.Bijective (PD.map p L N i) := (PD.map_iso i ha).1
  exact {
    base := inferInstance
    inclusion := by intros; rfl
    ainf := ha
    pd := hp
    inversion := fun L => Inversion.precomp _ (hp L ⊤) _ _
      (by rw [map_natCast]; exact BT.inversion)
  }

end RingProfile

end

end OAI.NumberTheory.Transcendence.Deep
