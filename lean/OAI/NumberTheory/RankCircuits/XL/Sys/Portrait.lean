module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Packet
public import OAI.NumberTheory.RankCircuits.XL.Sys.Mirror

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Module Filter
open scoped Topology

open scoped Matrix

variable {p : Primes}

abbrev chi (p : Primes) : GQ →* ℤ_[p] := (Units.coeHom _).comp (cycl p)
abbrev qi (p : Primes) : GQ →* QL p := (ink p).toMonoidHom.comp (chi p)

lemma two_ne_zero_mod (p : Primes) (hp : 3 ≤ (p : ℕ)) : (2 : ZMod p) ≠ 0 := by
  have : ¬(p : ℕ) ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 p).mp this

lemma two_reduces (p : Primes) : Reduces (2 : QL p) 2 := by
  simpa using Reduces.natCast (p := p) 2

namespace Mirror
variable (r : Anchor p)

lemma res_known :
    test conjInf r.h r.bar.tr ∧
    ∀ g, frame conjInf r.h r.bar.tr g = r.bar.rho g :=
  known _ _ _ (two_ne_zero_mod _ r.three_le) r.bar.rho (map_mul _) (fun _ => rfl)
    r.sigma r.upper r.lower

lemma char_known (V : Packet r) :
    test conjInf r.h V.tr ∧ ∀ g, frame conjInf r.h V.tr g = V.rho g :=
  known _ _ _ two_ne_zero V.rho (map_mul _) (fun _ => rfl) V.sigma V.upper V.lower

lemma continuous_frame (t : GQ → QL p) (ht : Continuous t) :
    Continuous (frame conjInf r.h t) := by
  let c := conjInf
  have ha : Continuous (a c t) :=
    (ht.add (ht.comp (continuous_const.mul continuous_id))).div_const 2
  have hd : Continuous (d c t) :=
    (ht.sub (ht.comp (continuous_const.mul continuous_id))).div_const 2
  have hh : Continuous (hi c r.h t) :=
    (ha.comp (continuous_id.mul continuous_const)).sub (ha.mul continuous_const)
  have hl : Continuous (lo c r.h t) :=
    (hd.comp (continuous_id.mul continuous_const)).sub (hd.mul continuous_const)
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hh.div_const _
  · exact hl
  · exact hd

lemma reduction_frame (t : GQ → QL p) (ht : ∀ g, Reduces (t g) (r.bar.tr g)) :
    test conjInf r.h t ∧
    ∀ g, MatRed (frame conjInf r.h t g) (r.bar.rho g) := by
  let c := conjInf
  have ha g : Reduces (a c t g) (a c r.bar.tr g) :=
    ((ht g).add (ht _)).div (two_reduces p) (two_ne_zero_mod _ r.three_le)
  have hd g : Reduces (d c t g) (d c r.bar.tr g) :=
    ((ht g).sub (ht _)).div (two_reduces p) (two_ne_zero_mod _ r.three_le)
  have hh g : Reduces (hi c r.h t g) (hi c r.h r.bar.tr g) :=
    (ha _).sub ((ha _).mul (ha _))
  have hl g : Reduces (lo c r.h t g) (lo c r.h r.bar.tr g) :=
    (hd _).sub ((hd _).mul (hd _))
  obtain ⟨⟨ih,il⟩, e⟩ := res_known r

  refine ⟨⟨(hh _).ne ih,(hl _).ne il⟩, fun g => ?_⟩
  rw [← e]
  intro i j
  fin_cases i <;> fin_cases j
  · exact ha g
  · exact (hh g).div (hh _) ih
  · exact hl g
  · exact hd g

lemma qi_flip (r : Anchor p) (g : GQ) : qi p (conjInf * g) = -qi p g := by
  have es : chi p conjInf * chi p conjInf = 1 := by
    rw [← map_mul, ← sq, conjInf_sq, map_one]
  have h : chi p conjInf = -1 := by
    apply sub_eq_zero.mp
    have hz : (chi p conjInf - 1) * (chi p conjInf - -1) = 0 := by
      linear_combination es
    refine (mul_eq_zero.mp hz).resolve_left (fun hw => ?_)
    have hz : (r.bar.rho conjInf).det = PadicInt.toZMod (chi p conjInf) := r.bar.det _
    rw [sub_eq_zero.mp hw, map_one, r.sigma] at hz
    simp at hz
    apply two_ne_zero_mod p r.three_le
    linear_combination -hz
  rw [map_mul]
  change ink p (chi p conjInf) * _ = _
  rw [h, map_neg, map_one, neg_one_mul]

variable {M : Type} [AddCommGroup M] [Module (QL p) M]
  (U : GQ →* End (QL p) M)

lemma portrait (t : GQ → QL p) (ct : Continuous t)
    (rt : ∀ g, Reduces (t g) (r.bar.tr g))
    (S : Submodule (QL p) M) (m : ∀ g, ∀ x ∈ S, U g x ∈ S)
    (e : ∀ g, ∀ x ∈ S, U g x + qi p g • U g⁻¹ x = t g • x)
    (nz : S ≠ ⊥) :
    ∃ V : Packet r, V.tr = t := by
  obtain ⟨good, red⟩ := reduction_frame r t rt
  have glass : Glass conjInf r.h t U S (qi p) :=
    ⟨two_ne_zero, by rw [← sq, conjInf_sq], qi_flip r, good, m, e⟩
  obtain ⟨one, mul, bar, det⟩ := glass.shapes nz
  exact ⟨{ rho := ⟨⟨_,one⟩,mul⟩
           continuous := continuous_frame r t ct
           det := det
           reduction := red
           sigma := bar
           upper := peg _ _ _ good },
    funext (trace _ _ _ two_ne_zero)⟩

lemma replicate (V : Packet r)
    (S : Submodule (QL p) M) (m : ∀ g, ∀ x ∈ S, U g x ∈ S)
    (e : ∀ g, ∀ x ∈ S, U g x + qi p g • U g⁻¹ x = V.tr g • x)
    (B : Submodule (QL p) M) (b : ∀ g, ∀ x ∈ B, U g x ∈ B)
    (h : ¬S ≤ B) :
    ∃ f : (Fin 2 → QL p) →ₗ[QL p] M, (∀ v, f v ∈ S) ∧
      (∀ v, f v ∈ B → v = 0) ∧ Function.Injective f ∧
      ∀ g v, U g (f v) = f (V.rho g *ᵥ v) := by
  obtain ⟨good, eq⟩ := char_known r V
  have glass : Glass conjInf r.h V.tr U S (qi p) :=
    ⟨two_ne_zero, by rw [← sq, conjInf_sq], qi_flip r, good, m, e⟩
  obtain ⟨f, mem, inj, move, -⟩ := glass.copy b h
  exact ⟨f, mem, inj, (injective_iff_map_eq_zero f).mpr (fun v hv => inj v (hv ▸ B.zero_mem)),
    fun g v => by rw [move, eq]⟩
