module

public import OAI.NumberTheory.Vojta.Geometry.InvariantTheory.OptimalWeight
public import OAI.NumberTheory.Vojta.Geometry.InvariantTheory.Separation
import Mathlib.Algebra.Group.Pi.Units

/-!
# Separating invariant at optimal weight

Apply the separation criterion to a twist of the action of the Levi.
To test the valuative condition, use Cartan decomposition; the obstruction
to tending to zero under diagonal matrices will be convex hull membership
of the scaled twisting character in the residue field tensor's state
polytope, as ensured by optimality.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open OAI.LinearAlgebra.GeneralLinear Matrix
open OAI.NumberTheory.Transcendence.TPower hiding slot

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {d : ℕ} {p : Cell n → ℕ}

section Valuation

variable {L : Type} [Field L] (O : ValuationSubring L)

omit [Fintype ι] in
lemma lift_integral (g : GLs n L) (hg : g ∈ Levi L p)
    (hi : ∀ i, g i ∈ glInt _ O) :
    ∃ a ∈ Levi O p, mapG O.subtype a = g := by
  choose a ha using hi
  have h : mapG O.subtype a = g := funext ha
  exact ⟨a, mem_Levi_of_mapG O.subtype Subtype.val_injective (h.symm ▸ hg), h⟩

omit [Fintype ι] in
lemma cartan_Levi (g : GLs n L) (hg : g ∈ Levi L p) :
    ∃ a ∈ Levi O p, ∃ b ∈ Levi O p, ∃ u,
      g = mapG O.subtype a * diagG u * mapG O.subtype b := by
  choose h hh k hk u e using fun i => cartan O (hg i)
  obtain ⟨a, ha, ea⟩ := lift_integral O (p := p) h (fun i => (hh i).1) (fun i => (hh i).2)
  obtain ⟨b, hb, eb⟩ := lift_integral O (p := p) k (fun i => (hk i).1) (fun i => (hk i).2)
  exact ⟨a, ha, b, hb, fun z => u z.1 z.2, by rw [ea, eb]; exact funext e⟩

lemma val_char {a : GLs n O} (ha : a ∈ Levi O p) :
    O.valuation (character p (mapG O.subtype a)) = 1 := by
  rw [← map_character]
  exact (O.valuation_eq_one_iff _).mp (character_isUnit ha)

variable {w : Weight n}

lemma weighted_word {m : ℕ} (hp : Scale w d p)
    {z : Word n m} (hz : Scale w m (counts z)) (c : L) (u : Cell n → Lˣ) :
    (∏ l, (c * wtProd (fun a => (u a).val) (z l))) ^ d =
      (c ^ d * character p (diagG u)) ^ m := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← monos_apply, monos_wtProd, character_diagG, mul_pow, mul_pow,
    ← pow_mul, ← pow_mul, mul_comm m d, ← Finset.prod_pow, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← pow_mul', ← pow_mul', hz.mul_swap hp]

variable [DecidableEq ι]

lemma act_integral_small (x : Tup n → L) (hx : ∀ j, O.valuation (x j) < 1)
    (a : GLs n O) (k : Tup n) :
    O.valuation (act x (mapG O.subtype a) k) < 1 := by
  rw [act_apply]
  refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
  rw [map_mul, kron_mapG, Matrix.map_apply]
  have : O.valuation (O.subtype (kron a j k)) ≤ 1 := (O.valuation_le_one_iff _).mpr (kron a j k).2
  exact lt_of_le_of_lt (mul_le_of_le_one_right' this) (hx j)

lemma diag_nonsmall (hp : Scale w d p)
    (x : Tup n → O) (hx : Centered (Function.support (IsLocalRing.residue O ∘ x)) w)
    (u : Cell n → Lˣ) (c : L)
    (hc : O.valuation (c ^ d * character p (diagG u)) = 1) :
    ¬ ∀ j, O.valuation (c * act (O.subtype ∘ x) (diagG u) j) < 1 := by
  intro hn
  obtain ⟨m, z, hs, hz⟩ := hx
  have lt (l : Fin m) : O.valuation (c * wtProd (fun a => (u a).val) (z l)) < 1 := by
    have e : O.valuation (O.subtype (x (z l))) = 1 :=
      (O.valuation_eq_one_iff _).mp ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp (hs l))
    have := hn (z l)
    rwa [act_diagG, Function.comp_apply, mul_left_comm, map_mul, e, one_mul] at this
  have hlt : O.valuation ((c ^ d * character p (diagG u)) ^ m) < 1 := by
    rw [← weighted_word hp hz, map_pow, map_prod]
    refine pow_lt_one₀ zero_le ?_ hp.pos.ne'
    let l : Fin m := ⟨0, hz.pos⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right'
      (Finset.prod_le_one (fun i _ => (lt i).le))) (lt l)
  rw [map_pow, hc, one_pow] at hlt
  exact lt_irrefl _ hlt

lemma levi_nonsmall (hp : Scale w d p)
    (x : Tup n → O) (hx : Optimal (IsLocalRing.residue O ∘ x) w)
    {g : GLs n L} (hg : g ∈ Levi L p) (c : L)
    (hc : c ^ d * character p g = 1) :
    ¬ ∀ j, O.valuation (c * act (O.subtype ∘ x) g j) < 1 := by
  intro hn
  obtain ⟨a, ha, b, hb, u, rfl⟩ := cartan_Levi O g hg
  have hc' : O.valuation (c ^ d * character p (diagG u)) = 1 := by
    have := congrArg O.valuation hc
    rwa [mul_assoc (mapG _ a), character_mul (mapG_mem_Levi ha O.subtype),
      character_mul (diagG_mem_Levi u), map_mul, map_mul, map_mul,
      val_char O ha, val_char O hb, one_mul, mul_one, map_one, ← map_mul] at this
  have hxa : Optimal (IsLocalRing.residue O ∘ act x a) w := by
    rw [comp_act]
    exact hx.act_Par (mapG_mem_Par (Levi_le_Par (hp.levi_to_weight ha)) _)
  apply diag_nonsmall O hp (act x a) hxa.centered u c hc'
  intro j
  rw [comp_act]
  have ht := act_integral_small O (c • act (O.subtype ∘ x)
    (mapG O.subtype a * diagG u * mapG O.subtype b)) hn b⁻¹ j
  rw [act_smul, ← act_mul, map_inv, mul_inv_cancel_right, act_mul] at ht
  exact ht

end Valuation

variable {K : Type} [Field K] {w : Weight n}

lemma noZeroLimit_twist [DecidableEq ι] {R : Type} [CommRing R] [Algebra K R]
    (hp : Scale w d p) {x : Tup n → K} (hx : Optimal x w)
    {g : GLs n R} (hg : g ∈ Levi R p) (c : R) (hc : c ^ d * character p g = 1) :
    NoZeroLimit K (c • act (algebraMap K R ∘ x) g) := by
  intro L _ φ O mem lt
  let f : K →+* O := (φ.comp (algebraMap K R)).codRestrict O mem
  apply levi_nonsmall O hp (f ∘ x) (hx.comp ((IsLocalRing.residue O).comp f))
    (mapG_mem_Levi hg φ) (φ c)
    (by rw [← map_character, ← map_pow, ← map_mul, hc, map_one])
  intro j
  have := lt j
  rw [Pi.smul_apply, smul_eq_mul, map_mul, ← Function.comp_apply (f := φ) (g := act _ _),
    comp_act] at this
  exact this

lemma noZeroLimit_family [DecidableEq ι] (hp : Scale w d p) {x : Tup n → K}
    (hx : Optimal x w)
    {I : Type} (g : I → GLs n K) (hg : ∀ i, g i ∈ Levi K p)
    (c : I → K) (hc : ∀ i, (c i) ^ d * character p (g i) = 1) :
    NoZeroLimit K (Function.swap (fun i => c i • act x (g i))) := by
  let e (i : I) := Pi.evalRingHom (fun _ => K) i
  let unpack (k : ℕ) : Gn k (I → K) ≃* (I → Gn k K) :=
    (Units.mapEquiv Matrix.piRingEquiv.toMulEquiv).trans MulEquiv.piUnits
  let G : GLs n (I → K) := fun j => (unpack _).symm (fun i => g i j)
  have hG : G ∈ Levi (I → K) p := fun j => mem_levi.mpr fun _ _ h =>
    funext fun i => mem_levi.mp (hg i j) h
  have hchar : c ^ d * character p G = 1 := by
    funext i
    change e i (_ * _) = 1
    rw [map_mul, map_pow, map_character]
    exact hc i
  have he : Function.swap (fun i => c i • act x (g i)) =
      c • act (algebraMap K (I → K) ∘ x) G := by
    funext j i
    change c i * _ = c i * _
    exact congrArg (c i * ·) (congrFun (comp_act (e i) (algebraMap K (I → K) ∘ x) G).symm j)
  rw [he]
  exact noZeroLimit_twist hp hx hG c hchar

/-! ## Rational points of twisted Levi -/

def twists (d : ℕ) (p : Cell n → ℕ) : Submonoid (ℚ × GLs n ℚ) where
  carrier := {z | z.2 ∈ Levi ℚ p ∧ z.1 ^ d * character p z.2 = 1}
  one_mem' := ⟨(Levi ℚ p).one_mem, by simp [character_one]⟩
  mul_mem' := by
    rintro ⟨c, g⟩ ⟨b, h⟩ ⟨hg, eg⟩ ⟨hh, eh⟩
    refine ⟨(Levi ℚ p).mul_mem hg hh, ?_⟩
    change (c * b) ^ d * character p (g * h) = 1
    change g ∈ Levi ℚ p at hg
    rw [mul_pow, character_mul hg, mul_mul_mul_comm]
    exact (congrArg₂ (· * ·) eg eh).trans (one_mul _)

variable [DecidableEq ι]

/-- The coefficient tensor is invariant under the twisted Levi over ℚ. -/
@[expose] public def Fixed (d : ℕ) (p : Cell n → ℕ) {m : ℕ} (a : Word n m → ℚ) : Prop :=
  ∀ (c : ℚ) (g : GLs n ℚ), g ∈ Levi ℚ p → c ^ d * character p g = 1 →
    tmat (Fin m) (c • kron g) *ᵥ a = a

lemma exists_fixed [CharZero K] (hp : Scale w d p) {x : Tup n → K} (hx : Optimal x w) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : Word n m → ℚ,
      Fixed d p a ∧ monos m x ⬝ᵥ (Rat.castHom K ∘ a) ≠ 0 := by
  let A (z : twists d p) := z.val.1 • kron z.val.2
  let f := Rat.castHom K
  let c (z : twists d p) := f z.val.1
  let g (z : twists d p) := mapG f z.val.2
  let y (z : twists d p) := c z • act x (g z)
  have trans (z : twists d p) : ∃ u, A u = (A z)ᵀ := by
    have ht : (z.val.1, trG z.val.2) ∈ twists d p :=
      ⟨trG_mem_Levi z.prop.1, by simpa only [character_trG] using z.prop.2⟩
    exact ⟨⟨_, ht⟩, rfl⟩
  have equiv (z u : twists d p) : y (z * u) = y z ᵥ* (A u).map f := by
    have e : (A u).map f = c u • kron (g u) := by
      unfold g
      rw [kron_mapG]
      ext
      exact map_mul f _ _
    rw [e, vecMul_smul]
    change f (_ * _) • act x (mapG f (_ * _)) = c u • act (c z • act x (g z)) (g u)
    rw [map_mul, map_mul, act_mul, act_smul, mul_comm, mul_smul]
  have hlim : NoZeroLimit K (Function.swap y) := by
    apply noZeroLimit_family hp hx g (fun z => mapG_mem_Levi z.prop.1 f) c
    intro z
    unfold c g
    rw [← map_character, ← map_pow, ← map_mul, z.prop.2, map_one]
  have ey : y 1 = x := by
    change f 1 • act x (mapG f 1) = x
    rw [map_one, map_one, act_one, one_smul]
  obtain ⟨m, hm, a, ha, hne⟩ := exists_invariant A trans y equiv hlim
  rw [ey] at hne
  exact ⟨m, hm, a, fun c g h k => ha ⟨(c, g), h, k⟩, hne⟩

@[expose] public def ivec (R : Type) [CommRing R] {J : Type} (a : J → ℤ) (j : J) : R :=
  a j

public theorem exists_fixed_int [CharZero K] (hp : Scale w d p)
    {x : Tup n → K} (hx : Optimal x w) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : Word n m → ℤ,
      Fixed d p (ivec ℚ a) ∧ monos m x ⬝ᵥ ivec K a ≠ 0 := by
  obtain ⟨m, hm, b, hb, hne⟩ := exists_fixed hp hx
  obtain ⟨D, hD, a, e⟩ := integer_multiple b
  have eK : ivec K a = (D : K) • (Rat.castHom K ∘ b) := by
    funext i
    simpa [ivec] using congrArg (Rat.castHom K) (e i)
  refine ⟨m, hm, a, ?_, ?_⟩
  · rw [show ivec ℚ a = (D : ℚ) • b from funext e]
    intro c g hg hc
    rw [mulVec_smul, hb c g hg hc]
  · rw [eK, dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hD.ne') hne

/-- Test invariance on diagonal matrices to constrain the counts
of each word in the support. -/
public lemma Fixed.scale_counts (hp : Scale w d p)
    {m : ℕ} (hm : 0 < m) {a : Word n m → ℚ} (ha : Fixed d p a)
    {z : Word n m} (hz : a z ≠ 0) :
    Scale w m (counts z) := by
  refine ⟨hm, fun i => ?_⟩
  let c : ℚ := 2 ^ p i
  let u (j : Cell n) : ℚˣ := if j = i then Units.mk0 (2 ^ d) (by positivity) else 1
  have eu (f : Cell n → ℕ) : ∏ j, (u j).val ^ f j = ((2 : ℚ) ^ d) ^ f i := by
    simp [u, apply_ite Units.val, ite_pow]
  have hu : (c⁻¹) ^ d * character p (diagG u) = 1 := by
    rw [character_diagG, eu]
    unfold c
    rw [inv_pow, pow_right_comm, inv_mul_cancel₀ (by positivity)]
  have eq := congrFun (ha c⁻¹ (diagG u) (diagG_mem_Levi u) hu) z
  rw [tmat_smul, Fintype.card_fin, tmat_kron_diagG, smul_mulVec, Pi.smul_apply, smul_eq_mul,
    mulVec_diagonal, eu, inv_pow, inv_mul_eq_iff_eq_mul₀ (by unfold c; positivity)] at eq
  unfold c at eq
  rw [← pow_mul, ← pow_mul] at eq
  have h := (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective (mul_right_cancel₀ hz eq)
  have := congrArg (Nat.cast (R := ℚ)) h
  rw [Nat.cast_mul, Nat.cast_mul, hp.cast, mul_assoc, mul_comm (w i)] at this
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.pos.ne') this

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
