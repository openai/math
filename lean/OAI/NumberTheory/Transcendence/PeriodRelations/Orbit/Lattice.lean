module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.PolynomialBound
public import Mathlib.Data.Nat.Size
import OAI.NumberTheory.Transcendence.Torsion.Lattice
import OAI.NumberTheory.Transcendence.MumfordTate.E.Orbit

/-!
# Reading the orbit bound: the lattice L(e)

`satOrbit ρ e`: the sublattice, defined unconditionally.
If an orbit certificate is available, it gives the lattice.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Orbit

open MumfordTate.E Matrix

variable {G n : Type*} [Group G]

/-- Saturated: v belongs if a positive integer multiple does. -/
def Sat (L : Submodule ℤ (n → ℤ)) : Prop :=
  ∀ (x) (k : ℕ), 0 < k → k • x ∈ L → x ∈ L

variable [DecidableEq n] [Fintype n]

lemma summand_sat (W : Summand n) : Sat (W.over ℤ) := by
  intro v k hk hx
  rw [W.mem_over_proj, mulVec_smul] at hx
  rw [W.mem_over_proj]
  exact smul_right_injective _ hk.ne' hx

/-- Split coordinates cover all saturated lattices. -/
lemma sat_iff_summand (L : Submodule ℤ (n → ℤ)) :
    Sat L ↔ ∃ W : Summand n, L = W.over ℤ := by
  constructor
  case mpr =>
    rintro ⟨W,rfl⟩
    exact summand_sat W
  intro hs
  obtain ⟨s,h⟩ := IsNoetherian.noetherian L
  let A : Matrix n s ℤ := .of fun i j => j.val i
  obtain ⟨W,d,H,hW⟩ := Summand.exists_fullSpan A
  refine ⟨W, le_antisymm ?_ ?_⟩
  · rw [← h, Submodule.span_le]
    intro x hx
    exact hW.col_mem ⟨x,hx⟩
  · intro x hx
    apply hs _ d hW.d_pos
    rw [← one_smul ℤ (d • x)]
    refine hW.smul_mem _ 1 (fun j => ?_) hx
    rw [one_smul, show Int.cast ∘ A.col j = j.val by ext; simp [A], ← h]
    exact Submodule.subset_span j.prop

variable (ρ : G →* GL n ZHat) (e : n → ℤ)

/-- Integral vectors whose positive multiples belong to the orbit span. -/
def satOrbit : Submodule ℤ (n → ℤ) where
  carrier := {x | ∃ d : ℕ, 0 < d ∧ d • (Int.cast ∘ x) ∈ orbitSpan ρ e}
  zero_mem' := ⟨1, one_pos, by
    rw [one_smul, show Int.cast ∘ (0 : n → ℤ) = (0 : n → ZHat) by ext; simp]
    exact Submodule.zero_mem _⟩
  add_mem' := by
    rintro x y ⟨d,hd,hx⟩ ⟨k,hk,hy⟩
    refine ⟨d*k, by positivity, ?_⟩
    rw [show (Int.cast ∘ (x + y) : n → ZHat) = (Int.cast ∘ x) + (Int.cast ∘ y) by
      ext; simp, mul_smul, smul_add, smul_add, smul_comm d k]
    exact add_mem (nsmul_mem hx _) (nsmul_mem hy _)
  smul_mem' := by
    rintro c x ⟨d,hd,hx⟩
    refine ⟨d,hd, ?_⟩
    rw [show (Int.cast ∘ (c • x) : n → ZHat) = c • (Int.cast ∘ x) by ext; simp, smul_comm]
    exact zsmul_mem hx c

lemma mem_satOrbit (x) : x ∈ satOrbit ρ e ↔
    ∃ d : ℕ, 0 < d ∧ d • (Int.cast ∘ x) ∈ orbitSpan ρ e := Iff.rfl

lemma self_mem_satOrbit : e ∈ satOrbit ρ e :=
  ⟨1, one_pos, by rw [one_smul]; exact int_mem_orbitSpan ρ e⟩

lemma sat_satOrbit : Sat (satOrbit ρ e) := by
  rintro x k hk ⟨d,hd,hx⟩
  refine ⟨d*k, mul_pos hd hk, ?_⟩
  rwa [mul_smul, show k • (Int.cast ∘ x : n → ZHat) =
    Int.cast ∘ (k • x) by ext; simp]

variable {ρ e}

/-- Identification (in particular uniqueness). -/
lemma satOrbit_eq {W : Summand n} {d : ℕ} (h : OrbitCert ρ e W d) :
    satOrbit ρ e = W.over ℤ := by
  apply le_antisymm
  · rintro x ⟨k,hk,hx⟩
    apply summand_sat W x k hk
    rw [← W.map_mem_over_iff (Int.castRingHom ZHat) Int.cast_injective,
      show Int.castRingHom ZHat ∘ (k • x) = k • (Int.cast ∘ x) by ext; simp]
    exact h.upper hx
  · intro x hx
    exact ⟨d,h.d_pos,h.lower (W.map_mem_over (Int.castRingHom ZHat) hx)⟩

-- Local spans: see `OrbitCert.local_eq` and `Summand.over_eq_span_map`.

/-- Bit length of an integral vector (maximum coordinate length;
absolute value bits; signs cost a further O(1)). -/
def bitLength {n : Type*} [Fintype n] (x : n → ℤ) : ℕ :=
  Finset.univ.sup fun i => (x i).natAbs.bits.length

/-- Reading the bound as a bit-size bound (on each coordinate),
with a basis. -/
lemma Bound.realizes {X C} (h : Bound ρ X C) (x : n → ℤ) :
    ∃ (W : Summand n) (d : ℕ),
      OrbitCert ρ x W d ∧
      d.bits.length ≤ (X + bitLength x)^C + 1 ∧
      ∃ b : Module.Basis W.s ℤ (W.over ℤ),
        ∀ i, bitLength (b i).val ≤ (X + bitLength x)^C + 1 := by
  have hx (i : n) : (x i).natAbs ≤ 2 ^ bitLength x := by
    apply le_of_lt
    rw [← Nat.size_le, ← Nat.size_eq_bits_len]
    exact Finset.le_sup (f := fun i => (x i).natAbs.bits.length) (Finset.mem_univ i)
  obtain ⟨W,d,hcert,hd,hb⟩ := h (bitLength x) x hx
  refine ⟨W,d,hcert,?_,?_⟩
  · simpa only [Nat.size_eq_bits_len, Nat.size_pow] using Nat.size_le_size hd
  refine ⟨(Pi.basisFun ℤ _).map (W.coordEquiv ℤ ℤ).symm, fun i => ?_⟩
  erw [Module.Basis.map_apply, Pi.basisFun_apply]
  change bitLength (mv W.incl (Pi.single i 1)) ≤ _
  apply Finset.sup_le
  intro j _
  rw [Nat.size_eq_bits_len]
  simpa [mv_apply, Pi.single_apply, Summand.incl, Nat.size_pow] using Nat.size_le_size (hb.fwd j i)

end OAI.NumberTheory.Transcendence.PeriodRelations.Orbit
