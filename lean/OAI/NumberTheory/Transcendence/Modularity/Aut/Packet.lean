module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeForms
public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalDefs

/-!
# Global and local automorphic representations of an Entry

The local representation of a twist is defined as twist of the local
representation. It's isomorphic (not definitionally identical) to any factor of
the global twist; see Packets.

Arithmetic normalization throughout.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Filter
open Nat (Primes)

namespace GLAd

/-- Character for Tate twist by a nonnegative exponent. -/
def detNegPow (i : ℕ) : GLAd →* ℂ where
  toFun g := ((detAbs g).val : ℂ)⁻¹ ^ i
  map_one' := by simp
  map_mul' g h := by rw [map_mul, Units.val_mul, Rat.cast_mul, mul_inv, mul_pow]

lemma detNegPow_apply (i : ℕ) (g : GLAd) :
    detNegPow i g = ((detAbs g).val : ℂ)⁻¹ ^ i := rfl

@[simp] lemma detNegPow_zero : detNegPow 0 = 1 := DFunLike.ext _ _ fun _ => pow_zero _

lemma detNegPow_K (i : ℕ) {g : GLAd} (hg : g ∈ K) : detNegPow i g = 1 := by
  simp [detNegPow_apply, detAbs_K hg]

lemma detNegPow_lc (i : ℕ) : IsLocallyConstant (detNegPow i) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [((continuous_const.mul continuous_id).tendsto x)
    (show (K : Set GLAd) ∈ nhds (x⁻¹ * x) by simpa using co_K.nhds)] with y hy
  have h := detNegPow_K i hy
  change detNegPow i (x⁻¹ * y) = 1 at h
  rw [← mul_inv_cancel_left x y, map_mul, h, mul_one]

end GLAd

/-- Weight k with i-th twist. -/
abbrev A.twisted (k i : ℕ) : Rep ℂ GLAd :=
  (A.rep k).twist (GLAd.detNegPow i)

lemma A.twisted_ρ (k i : ℕ) (g) :
    (A.twisted k i).ρ g = GLAd.detNegPow i g • (A.rep k).ρ g := rfl

namespace Entry

variable (e : Entry)

abbrev gl : Rep ℂ GLAd := e.f.gl.twist (GLAd.detNegPow e.i)

abbrev loc (q : Primes) : Rep ℂ (GLq q) :=
  GLq.twist (e.f.loc q) ((GLq.ν q)⁻¹ ^ e.i)

lemma gl_ρ (g) :
    e.gl.ρ g = GLAd.detNegPow e.i g • e.f.gl.ρ g := rfl

lemma loc_ρ (q : Primes) (g) :
    (e.loc q).ρ g = (GLq.ν q g.det)⁻¹ ^ e.i • (e.f.loc q).ρ g := by
  unfold loc
  rw [GLq.twist_ρ, SmChar.pow_apply, SmChar.inv_apply]

def incl : e.gl.Hom' (A.twisted (e.m+2) e.i) where
  toLinearMap := e.f.incl.toLinearMap
  isIntertwining' g := by
    rw [gl_ρ, A.twisted_ρ, LinearMap.comp_smul, LinearMap.smul_comp, e.f.incl.isIntertwining']

lemma incl_apply (x : e.gl) : e.incl x = e.f.incl x := rfl

lemma incl_injective : Function.Injective e.incl := e.f.incl_injective

end Entry
end OAI.NumberTheory.Transcendence.Modularity

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Newform

open Modularity
open Nat (Primes)

variable {m : ℕ} (f : Newform m)

def away (S : Finset Primes) : Rep ℂ (R.away GLq.K S) :=
  f.gl.factor (R.away GLq.K S).subtype

/-- Central character. -/
def central : SmChar Ifd :=
  Classical.epsilon (fun χ : SmChar Ifd =>
    ∀ x v, f.gl.ρ (GLAd.z x) v = χ x • v)

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Newform
