/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Ink
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Table

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
set_option synthInstance.maxSize 4096


open Window
namespace Collision

def twang (χ : Color) (p : Nat.Primes) (k : ℕ) : Bool :=
  χ p && k%2 == 1

@[simp] lemma twang_clear (p k) : twang clear p k = false := by simp [twang,clear]

lemma twang_even (χ p) {k} (h : Even k) : twang χ p k = false := by
  simp [twang,Nat.even_iff.mp h]

lemma hue_twang (χ q) :
    hue χ q = if twang χ q.1 (ppow q) then -1 else 1 := by
  cases e : q.2 <;> cases g : χ q.1 <;> norm_num [hue,ppow,twang,e,g]

namespace Sign

variable {E : EC.Env} (J : EC.Job E)
lemma inv (σ) : bit J (σ⁻¹) = bit J σ := by
  have h := mul J σ⁻¹ σ
  simpa [one] using h.symm

lemma retag [PlaceAPI] {p : Nat.Primes} (hp : p ∉ E.bad) (k : ℕ) v σ :
    bit J (Pas.tag (p := p) v k σ) = (twang E.flip p k ^^ bit J σ) := by
  rw [Pas.tag, mul, zpow_neg, inv,zpow_natCast,pow,frob _ hp]; rfl

end Sign


variable [PlaceAPI] {z : Archive}
lemma retag_dye {p : Nat.Primes} (hp : p ∉ z.E.bad) (k : ℕ)
    {P : z.main.mat} (h : P*P = 1) :
    z.main.retag (std (k:ℤ)) (z.main.atPrime (std p) (dye z P)) =
      z.main.atPrime (std p)
        (dye z P * z.main.vert (if twang z.E.flip p k then P else 1)) := by
  have f := z.main.finite
  split <;> rename_i t
  all_goals
    standardize with f h
    let := @Fintype.ofFinite _ f
    let := (fun {I : Type} (_ : Finite I) => Classical.typeDecidableEq I) f
    funext v σ
    simp only [Pi.mul_apply,Sign.retag _ hp]
    simp [t] <;> split <;> simp [*]

end Collision


namespace Assembly.Cab
variable [PlaceAPI]
variable {z : Archive} (F : Cab z)

lemma retag_ink {χ} (hc : Allowed z χ) {p} (hp : p ∉ z.E.bad) (k : ℕ) :
    z.main.retag (std (k:ℤ)) (z.main.atPrime (std p) (F.ink χ)) =
      z.main.atPrime (std p)
        (F.ink χ * z.main.vert (F.batonMat (twang χ p k))) := by
  rw [ink,retag_dye hp k (F.batonMat_sq _)]
  apply congrArg
  congr 2
  by_cases h : χ = clear
  · subst χ; simp [F.batonMat_false]
  rw [show active χ = true by simp [active,h], hc.resolve_left h]
  cases twang z.E.flip p k <;> simp [F.batonMat_false]


lemma unit_ink (χ p) : z.main.UnitLocal (z.main.atPrime p (F.ink χ)) := by
  have a := (F.batonOk (active χ)).branch.okLocal p
  exact ⟨a,z.main.atPrime p (F.ink χ),a,by rw [← z.main.atPrime_mul,F.ink_sq,z.main.atPrime_one]⟩

end Assembly.Cab
end OAI.NumberTheory.RankCircuits
