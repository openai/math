module

public import OAI.NumberTheory.Transcendence.Groups.Lie.Defs
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # A linear-span criterion for a three-step weight filtration

Suppose that we have an increasing filtration on a complex vector space,
with weights -2, -1, 0. A subgroup H acts on it, trivially on the weight-0
quotient, by scalars on the weight -2 subspace. Think, respectively, of a
(one-)motive, Mumford–Tate group, Artin and Tate pieces. Fix a weight
cocharacter S into H acting on weights by the prescribed powers.

`threeStep`: to show that a filtered automorphism g belongs to H, it suffices
to know:

* Its action on the associated graded comes from H.
* Joint-linear-span: together with its twisted dual action, it belongs to
  the (joint) linear span of the actions of H. See lemma for precise extent.

The trick is that the adjoint action on S can then be computed by linear
expressions. On differentiating, this gives membership in Lie H, and so
g-conjugated S lands in H. That suffices by an elementary filtration argument.

Useful because the span condition can be checked geometrically in the
mixed case using only `H₁`, no higher powers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate

open Matrix Groups
attribute [local instance 100] LieRing.ofAssociativeRing

namespace ThreeStep

variable {n : Type} [Fintype n] [DecidableEq n]

def Lowers (W : ℤ → Submodule ℂ (n → ℂ)) (d : ℤ) (A : Matrix n n ℂ) : Prop :=
  ∀ i, ∀ x ∈ W i, A *ᵥ x ∈ W (i - d)


variable {W : ℤ → Submodule ℂ (n → ℂ)}

namespace Lowers

variable {d e : ℤ} {A B : Matrix n n ℂ}

omit [DecidableEq n] in
lemma mono (h : Lowers W d A) (hW : Monotone W) (he : e ≤ d) : Lowers W e A :=
  fun i x hx => hW (sub_le_sub_left he i) (h i x hx)

omit [DecidableEq n] in
lemma sub (ha : Lowers W d A) (hb : Lowers W d B) : Lowers W d (A - B) := by
  intro i x hx
  rw [sub_mulVec]
  exact Submodule.sub_mem _ (ha i x hx) (hb i x hx)

omit [DecidableEq n] in
lemma mul (ha : Lowers W d A) (hb : Lowers W e B) : Lowers W (d + e) (A * B) := by
  intro i x hx
  rw [← mulVec_mulVec, add_comm d e, ← sub_sub]
  exact ha _ _ (hb i x hx)

omit [DecidableEq n] in
lemma rmul (ha : Lowers W d A) (hb : Lowers W 0 B) : Lowers W d (A * B) := by
  simpa using ha.mul hb

omit [DecidableEq n] in
lemma lmul (hb : Lowers W d B) (ha : Lowers W 0 A) : Lowers W d (A * B) := by
  simpa using ha.mul hb

end Lowers

/-- Weight cocharacter. -/
def OnGr (W : ℤ → Submodule ℂ (n → ℂ)) (S : ℂˣ →* GL n ℂ) : Prop :=
  ∀ (t : ℂˣ) i, ∀ x ∈ W i, (S t).val *ᵥ x - (t : ℂ)^i • x ∈ W (i - 1)

variable {S : ℂˣ →* GL n ℂ}

private lemma ad_step (hS : OnGr W S) {d : ℤ} {A : Matrix n n ℂ} (ha : Lowers W d A)
    (t : ℂˣ) (ht : (t : ℂ) ^ (-d) = 2) :
    Lowers W (d + 1) ((S t).val * A - (A * (S t).val + A * (S t).val)) := by
  intro i x hx
  have left := hS t _ _ (ha i x hx)
  rw [sub_eq_add_neg i d, zpow_add₀ t.ne_zero, ht, mul_comm _ (2 : ℂ), two_mul,
    add_smul, show i + -d - 1 = i - (d+1) by omega] at left
  have right := ha _ _ (hS t i x hx)
  rw [show i - 1 - d = i - (d+1) by omega, mulVec_sub, mulVec_smul] at right
  have rr := Submodule.add_mem _ right right
  rw [← add_sub_add_comm] at rr
  have lmr := Submodule.sub_mem _ left rr
  rw [sub_sub_sub_cancel_right] at lmr
  rw [sub_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact lmr

/-- If u ~ 1 through degree d and t^(-d)=2,
then S(t) u S(t)⁻¹ ~ u² through degree d+1
(equivalently S(t) (u S(t) u⁻¹)⁻¹ ~ u). -/
private lemma amend (hS : OnGr W S) (hW : Monotone W) {d : ℤ} (hd : 0 < d)
    (u : GL n ℂ) (hu : Lowers W d (u.val - 1))
    (hi : Lowers W 0 (u⁻¹).val)
    (t : ℂˣ) (ht : (t : ℂ) ^ (-d) = 2) (hs : Lowers W 0 ((S t)⁻¹).val) :
    Lowers W (d+1) ((S t * (u * S t * u⁻¹)⁻¹).val - u.val) := by
  have hsq := (hu.mul hu).mono hW (show d+1 ≤ d+d by omega)
  have hc := ((((ad_step hS hu t ht).rmul hs).sub hsq).rmul hi)

  convert hc using 1
  simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul]
  simp only [sub_mul, mul_sub, add_mul, mul_one, one_mul,
    mul_assoc, Units.mul_inv]
  noncomm_ring

omit [DecidableEq n] in
lemma Lowers.flip {d : ℤ} {A B : Matrix n n ℂ} (h : Lowers W d (A - B)) :
    Lowers W d (B - A) := by
  intro i x hx
  rw [← neg_sub A B, neg_mulVec]
  exact Submodule.neg_mem _ (h i x hx)

variable {H : Subgroup (GL n ℂ)} {g : GL n ℂ}

/-- If g's action on associated graded comes from H, and the
g-conjugated weight torus is contained in H, then g belongs to H. -/
lemma of_conj_weight_mem (hS : OnGr W S) (hW : Monotone W)
    {a b : ℤ} (ha : W a = ⊤) (hb : W b = ⊥)
    (hf : ∀ h ∈ H, Lowers W 0 h.val)
    (hs : ∀ t, S t ∈ H)
    (hi : Lowers W 0 (g⁻¹).val)
    (approx : ∃ h ∈ H, Lowers W 1 (g.val - h.val))
    (hc : ∀ t, g * S t * g⁻¹ ∈ H) :
    g ∈ H := by
  have late (d : ℕ) : ∃ h ∈ H, Lowers W (d+1 : ℤ) (g.val - h.val) := by
    induction d with
    | zero => simpa using approx
    | succ d ih =>
      obtain ⟨h, hh, dh⟩ := ih
      let u := h⁻¹ * g
      have hu : Lowers W (d+1 : ℤ) (u.val - 1) := by
        have hd := dh.lmul (hf _ (H.inv_mem hh))
        rw [mul_sub, Units.inv_mul] at hd
        exact hd

      have hui : Lowers W 0 (u⁻¹).val := by
        rw [show u⁻¹ = g⁻¹ * h by simp [u]]
        exact hi.rmul (hf _ hh)
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (2 : ℂ) (Nat.succ_pos d)
      have hz0 : z ≠ 0 := by intro he; simp [he] at hz
      let t := (Units.mk0 z hz0)⁻¹
      have ht : (t : ℂ)^(-(d+1 : ℤ)) = 2 := by
        rw [← Int.natCast_succ, zpow_neg, zpow_natCast]
        simpa [t] using hz
      have hcu : u * S t * u⁻¹ ∈ H := by
        simpa [u, mul_assoc] using
          H.mul_mem (H.mul_mem (H.inv_mem hh) (hc t)) hh
      refine ⟨_, H.mul_mem hh (H.mul_mem (hs t) (H.inv_mem hcu)), ?_⟩
      have hd := (amend hS hW (by omega) u hu hui t ht
        (hf _ (H.inv_mem (hs t)))).flip.lmul (hf _ hh)
      rw [mul_sub, ← Units.val_mul, show h * u = g by simp [u]] at hd
      rw [Int.natCast_succ]
      exact hd
  obtain ⟨h, hh, dh⟩ := late (a - b).toNat
  have he : g.val - h.val = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    have z := (dh.mono hW (show a - b ≤ _ by omega)) a (Pi.single i 1) (by rw [ha]; trivial)
    rw [Matrix.zero_mulVec]
    simpa [hb] using z
  rw [Units.ext (sub_eq_zero.mp he)]
  exact hh

private lemma mid_deriv (hS : OnGr W S) (hr : Regular S)
    (D : ZTangent (1 : ℂˣ)) :
    ∃ c : ℂ, ∀ x ∈ W (-1), (D.deriv (fun t => (S t).val) - c • 1) *ᵥ x ∈ W (-2) := by
  refine ⟨D.eval (fun t => (t⁻¹).val), fun x hx => ?_⟩
  let M := (W (-2)).comap ((Matrix.mulVecBilin ℂ ℂ).flip x)
  have h : D.deriv (fun t => (S t).val - (t⁻¹).val • 1) ∈ M := by
    apply D.deriv_mem
    intro t
    change (_ - _ • 1) *ᵥ x ∈ W (-2)
    rw [sub_mulVec, smul_mulVec, one_mulVec]
    simpa using hS t _ x hx
  rw [D.deriv_sub hr.units_val.vMatrix (vRegular_const.smul regular_inv.units_val),
    D.deriv_smul regular_inv.units_val vRegular_const, D.deriv_const, smul_zero, add_zero] at h
  exact h

/-- The action on top is trivial, on bottom is scalar χ. -/
structure ScalarEnds (W : ℤ → Submodule ℂ (n → ℂ)) (u : GL n ℂ) (χ : ℂ) : Prop where
  top (x : n → ℂ) : u.val *ᵥ x - x ∈ W (-1)
  bot (x : n → ℂ) : x ∈ W (-2) → u.val *ᵥ x = χ • x

/-- Joint coordinates: entries and twisted entries of inverse,
in a version subtracting their "constant" terms. -/
def test (u : GL n ℂ) (χ : ℂ) : Matrix n n ℂ × Matrix n n ℂ :=
  (u.val - 1, χ • ((u⁻¹).val - 1))

private def readTest (A : Matrix n n ℂ) :
    Matrix n n ℂ × Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun p := p.1 * A + A * p.2
  map_add' _ _ := by dsimp; rw [add_mul, mul_add]; abel
  map_smul' _ _ := by dsimp; rw [smul_add, smul_mul_assoc, mul_smul_comm]

/-- Read the displacement in the adjoint action via linear coordinates.
The key identity uses the filtration: if A = L − c sends the middle step
into bottom, then g A (g⁻¹ − 1) = χ A (g⁻¹ − 1). -/
private lemma readTest_apply {L : Matrix n n ℂ} {c χ : ℂ} (hg : ScalarEnds W g χ)
    (hL : ∀ x ∈ W (-1), (L - c • 1) *ᵥ x ∈ W (-2)) :
    readTest (L - c • 1) (test g χ) = g.val * L * (g⁻¹).val - L := by
  have top (x : n → ℂ) : ((g⁻¹).val - 1) *ᵥ x ∈ W (-1) := by
    have h := (W (-1)).neg_mem (hg.top ((g⁻¹).val *ᵥ x))
    rw [mulVec_mulVec, Units.mul_inv, neg_sub] at h
    rwa [sub_mulVec]

  have h : χ • ((L - c • 1) * ((g⁻¹).val - 1)) =
      g.val * ((L - c • 1) * ((g⁻¹).val - 1)) := by
    symm
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, smul_mulVec, ← mulVec_mulVec]
    exact hg.bot _ (hL _ (top _))
  change (g.val - 1) * (L - c • 1) + (L - c • 1) * (χ • ((g⁻¹).val - 1)) = _
  rw [mul_smul_comm, h]
  simp only [sub_mul, mul_sub, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, Units.mul_inv,
    mul_assoc, smul_sub]
  abel

/-- Cocharacter criterion (a Lie integration input). -/
def Integrates (H : Subgroup (GL n ℂ)) : Prop :=
  ∀ (f : ℂˣ →* GL n ℂ), Regular f →
    (∀ D : ZTangent (1 : ℂˣ), D.deriv (fun t => (f t).val) ∈ lieOf H) → ∀ t, f t ∈ H

def testSet (H : Subgroup (GL n ℂ)) (W : ℤ → Submodule ℂ (n → ℂ)) :=
  {p | ∃ h ∈ H, ∃ c, ScalarEnds W h c ∧ p = test h c}

theorem threeStep (integrates : Integrates H) (hS : OnGr W S) (reg : Regular S)
    (hW : Monotone W) (w₀ : W 0 = ⊤) (w₃ : W (-3) = ⊥)
    (filt : ∀ h ∈ H, Lowers W 0 h.val) (hs : ∀ t, S t ∈ H)
    (hi : Lowers W 0 (g⁻¹).val) (approx : ∃ h ∈ H, Lowers W 1 (g.val - h.val))
    {χ : ℂ} (hg : ScalarEnds W g χ)
    (span : test g χ ∈ Submodule.span ℂ (testSet H W)) : g ∈ H := by
  apply of_conj_weight_mem hS hW w₀ w₃ filt hs hi approx
  let f := (MulAut.conj g).toMonoidHom.comp S
  have rf : Regular f := (regular_const.mul reg).mul regular_const
  refine integrates f rf ?_
  intro D
  let L := D.deriv (fun t => (S t).val)
  have hL : L ∈ lieOf H := deriv_mem_lieOf reg hs (map_one S) D
  obtain ⟨c, hc⟩ := mid_deriv hS reg D
  have incl : Submodule.span ℂ (testSet H W) ≤
      (lieOf H).toSubmodule.comap (readTest (L - c • 1)) := by
    rw [Submodule.span_le]
    rintro _ ⟨h, hh, d, hd, rfl⟩
    change readTest (L - c • 1) (test h d) ∈ lieOf H
    rw [readTest_apply hd hc]
    exact sub_mem (conj_mem_lieOf hh hL) hL

  have h : readTest (L - c • 1) (test g χ) ∈ lieOf H := incl span
  rw [readTest_apply hg hc] at h
  change D.deriv (fun t => g.val * (S t).val * (g⁻¹).val) ∈ _
  rw [D.deriv_mul_const (vRegular_const.mul reg.units_val.vMatrix),
    D.deriv_const_mul reg.units_val.vMatrix]
  simpa only [L, sub_add_cancel] using add_mem h hL

end ThreeStep
end OAI.NumberTheory.Transcendence.MixedTate
