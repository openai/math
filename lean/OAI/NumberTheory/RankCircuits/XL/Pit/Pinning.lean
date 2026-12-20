module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Crew

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Rotor
variable {E : Face p} (R : Rotor E)

private lemma hi (E : Face p) (g : G p) (a b c : F p) :
    E.r.motion !![a,b;c,0] g 0 1 =
      a * E.r.rho g 0 1 + b * (E.β g - E.α g) := by
  rw [Resid.motion_apply,Matrix.sub_apply,mm,mm]
  change a*_ + b*E.β g - (E.α g * b + _*0) = _
  ring

private lemma lo (E : Face p) (g : G p) (a b c : F p) :
    E.r.motion !![a,b;c,0] g 1 0 = c * (E.α g - E.β g) := by
  rw [Resid.motion_apply,Matrix.sub_apply,mm,mm,E.upper]
  change c*E.α g + _*0 - (0*_ + E.β g * c) = _
  ring

lemma crew : ∃ b : Gauge E.r, ∃ S : Crew R (Lifting E.r), S.z = b.slice := by
  let K := {i // R.Ice i}
  let s : Bool ⊕ K → Spot (G p)
    | .inl true => ⟨tau p,0,1⟩
    | .inl false => ⟨tau p,1,0⟩
    | .inr i => ⟨R.up i,0,1⟩
  let t : Bool ⊕ K → ℤ_[p]
    | .inl _ => 0
    | .inr i => R.block i * E.βz (R.up i)
  have ht : ∀ j, 𝔯 p (t j) = (s j).atMat E.r.rho := by
    rintro ((_ | _) | i)
    · exact (map_zero _).trans (E.upper _).symm
    · exact (map_zero _).trans E.diagonal.symm
    · dsimp only [t]
      rw [map_mul,red_block,E.redβ,Face.run,mul_assoc,char_cancel',mul_one]
      rfl
  have surj : Surjective fun x j => (s j).atMat (E.r.motion x) := by
    intro v
    let d (g) := E.β g - E.α g
    let b := v (.inl true) / d (tau p)
    let c := v (.inl false) / (E.α (tau p) - E.β (tau p))
    obtain ⟨a,ha⟩ : ∃ a, ∀ i : K, a * E.r.rho (R.up i) 0 1 + b * d (R.up i) = v (.inr i) := by
      rcases isEmpty_or_nonempty K with _|⟨⟨i⟩⟩
      · exact ⟨0,isEmptyElim⟩
      refine ⟨(v (.inr i) - b * d (R.up i)) / E.r.rho (R.up i) 0 1, fun j => ?_⟩
      obtain rfl : i = j := Subtype.ext (R.unique i.property j.property)
      have ne := (E.run_zero _).not.mp i.property
      rw [div_mul_cancel₀ _ ne,sub_add_cancel]
    refine ⟨!![a,b;c,0], funext ?_⟩
    rintro ((_ | _) | i) <;> dsimp only [s,Spot.atMat]
    · rw [lo]
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr E.ne_tau)
    · rw [hi,E.diagonal,mul_zero,zero_add]
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr E.ne_tau.symm)
    · rw [hi]
      exact ha i
  obtain ⟨b,hb⟩ := gauge_selector E.r s t ht surj
  exact ⟨b,⟨b.slice,
    fun k => (hb k (.inl true)).trans (map_zero _),
    fun k => (hb k (.inl false)).trans (map_zero _),
    fun h k => hb k (.inr ⟨_,h⟩)⟩,rfl⟩

end Rotor
end OAI.NumberTheory.RankCircuits.XL.Pit
