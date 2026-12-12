module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.Orbit
public import OAI.NumberTheory.Transcendence.Torsion.Lattice
import OAI.NumberTheory.Transcendence.Torsion.Integralizable

/-!
# Transporting and refining orbit certificates

Mathematics of the algorithms in `OracleToolkit` (§E).

* A `Sandwich` (matrix formula up to unknown scalar) transports
  orbit certificates. The operation on the saturated lattice is
  simply the saturated image under a fixed linear map.
* An `Extract` (no scalar) transports finite Galois images.
* To identify (E-span) given finite candidates, we find a level
  reflecting equality of all candidate spaces and avoiding the
  candidate multipliers simultaneously. One orbit computation at
  this level suffices.

No computability theory here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.E
open Matrix

/-! ## Clearing denominators -/

variable {m n G : Type*}

/-- Clearing a matrix into integral coefficients. -/
def Clears (A : Matrix n m ℚ) (a : ℕ) (A' : Matrix n m ℤ) : Prop :=
  0 < a ∧ A'.map (Int.castRingHom ℚ) = a • A

lemma Clears.pos {A : Matrix n m ℚ} {a : ℕ} {A' : Matrix n m ℤ}
    (h : Clears A a A') : 0 < a := h.1

lemma exists_clears [Finite n] [Finite m] (A : Matrix n m ℚ) : ∃ a A', Clears A a A' := by
  obtain ⟨a, ha, A', h⟩ := rat_matrix_multiple A
  exact ⟨a, A', ha, h⟩

variable {A : Matrix n m ℚ} {B : Matrix m n ℚ}
variable {a b c : ℕ} {A' : Matrix n m ℤ} {B' : Matrix m n ℤ}

local notation "Q" => algebraMap ℚ ℂ
local notation "I" => Int.castRingHom ℂ
local notation "Z" => Int.castRingHom ZHat

lemma Clears.map_complex (h : Clears A a A') :
    A'.map I = a • A.map Q := by
  rw [← matrix_map_map_int _ Q, h.2, Matrix.map_smul _ _ (map_nsmul Q a)]

variable [Group G] [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
variable {ρ : G →* GL n ZHat} {τ : G →* GL m ZHat}

private lemma clear_aux (ha : Clears A a A') (hb : Clears B b B')
    (g : G) (u : ZHat)
    (h : ∀ p, (realize ρ p g).val =
      ZHat.std p u • (A.map Q * (realize τ p g).val * B.map Q)) :
    (a*b) • (ρ g).val = u • (A'.map Z * (τ g).val * B'.map Z) := by
  refine ZHat.matrix_eq_of_std fun p => ?_
  let f := ZHat.std p
  have he (M : Matrix n n ZHat) : (u • M).map f = f u • M.map f :=
    Matrix.ext (fun i j => map_mul f u (M i j))
  rw [Matrix.map_smul _ _ (map_nsmul f (a*b)), he,
    Matrix.map_mul, Matrix.map_mul, matrix_map_map_int, matrix_map_map_int,
    ← realize_val, ← realize_val, h, ha.map_complex, hb.map_complex,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_comm (a*b), mul_smul]

lemma Extract.cleared (h : Extract ρ τ A B)
    (ha : Clears A a A') (hb : Clears B b B') (g : G) :
    (a*b) • (ρ g).val = A'.map Z * (τ g).val * B'.map Z := by
  rw [clear_aux ha hb g 1 (by intro p; rw [map_one, one_smul]; exact h g p), one_smul]

/-! ## Sandwich transfer -/

variable {e : n → ℤ}

lemma Sandwich.cleared (h : Sandwich ρ τ A B)
    (ha : Clears A a A') (hb : Clears B b B') (e : n → ℤ) (g : G) :
    ∃ u : ZHatˣ, (a*b) • ((ρ g).val *ᵥ (Int.cast ∘ e)) =
      u.val • mv A' ((τ g).val *ᵥ (Int.cast ∘ (B' *ᵥ e))) := by
  obtain ⟨u, hu⟩ := h g
  refine ⟨u, ?_⟩
  have he : (Int.cast ∘ (B' *ᵥ e)) = B'.map Z *ᵥ (Int.cast ∘ e) :=
    funext (RingHom.map_mulVec Z B' e)
  rw [← Matrix.smul_mulVec, clear_aux ha hb g u hu, Matrix.smul_mulVec,
    he, ← mulVec_mulVec, ← mulVec_mulVec, ← mv_intCast (R := ZHat), mv_eq_mulVec]

lemma Sandwich.image_mem (h : Sandwich ρ τ A B)
    (ha : Clears A a A') (hb : Clears B b B')
    {x : m → ZHat} (hx : x ∈ orbitSpan τ (B' *ᵥ e)) :
    mv A' x ∈ orbitSpan ρ e := by
  rw [← mv_intCast (R := ZHat), mv_eq_mulVec]
  suffices orbitSpan τ (B' *ᵥ e) ≤ (orbitSpan ρ e).comap (A'.map Z).mulVecLin from this hx
  refine orbitSpan_le ((isClosed_orbitSpan ρ e).preimage
    (continuous_const.matrix_mulVec continuous_id)) (fun g => ?_)
  rw [Submodule.mem_comap, mulVecLin_apply, ← mv_eq_mulVec, mv_intCast]
  obtain ⟨u, hu⟩ := h.cleared ha hb e g
  rw [← one_smul ZHat (mv A' _), ← u.inv_mul, mul_smul, ← hu]
  exact Submodule.smul_mem _ _ (nsmul_mem (mem_orbitSpan ρ e g) _)

lemma Sandwich.orbitCert (h : Sandwich ρ τ A B)
    (ha : Clears A a A') (hb : Clears B b B')
    {W : Summand m} {d : ℕ} (ht : OrbitCert τ (B' *ᵥ e) W d)
    {V : Summand n} {k : ℕ} {L : Matrix m n ℤ}
    (hV : Summand.FullSpan (A' * W.proj) V k L) :
    OrbitCert ρ e V (d*k) where
  d_pos := mul_pos ht.d_pos hV.d_pos
  lower x hx := by
    rw [mul_smul, ← hV.mv_eq hx, mul_mv, ← mv_nsmul]
    exact h.image_mem ha hb (ht.lower (W.mem_proj _))
  upper := by
    refine orbitSpan_le V.isClosed_over fun g => ?_
    obtain ⟨u, hu⟩ := h.cleared ha hb e g
    suffices (a*b) • ((ρ g).val *ᵥ (Int.cast ∘ e)) ∈ V.over ZHat by
      rw [V.mem_over, Summand.Mem, mv_nsmul] at this
      exact nsmul_right_injective (mul_pos ha.pos hb.pos).ne' this
    rw [hu]
    apply Submodule.smul_mem
    have hm := ht.upper (mem_orbitSpan τ _ g)
    rw [W.mem_over, Summand.Mem] at hm
    rw [← hm, ← mul_mv]
    exact hV.mv_mem _

theorem Sandwich.orbitIso (h : Sandwich ρ τ A B) (hτ : OrbitIso τ) : OrbitIso ρ := by
  intro e
  obtain ⟨a, A', ha⟩ := exists_clears A
  obtain ⟨b, B', hb⟩ := exists_clears B
  obtain ⟨W, d, hW⟩ := hτ (B' *ᵥ e)
  obtain ⟨V, k, L, hV⟩ := Summand.exists_fullSpan (A' * W.proj)
  exact ⟨_, _, h.orbitCert ha hb hW hV⟩

/-! ## Extract: transfer finite images -/

lemma Extract.cleared_mod (h : Extract ρ τ A B)
    (ha : Clears A a A') (hb : Clears B b B')
    (k : ℕ) [NeZero k] (g : G) :
    (a*b) • (ρ g).val.map (ZHat.mod k) =
      A'.map (Int.castRingHom (ZMod k)) * (τ g).val.map (ZHat.mod k) *
        B'.map (Int.castRingHom (ZMod k)) := by
  rw [← Matrix.map_smul _ _ (map_nsmul (ZHat.mod k) (a*b)),
    h.cleared ha hb g, Matrix.map_mul, Matrix.map_mul, matrix_map_map_int,
    matrix_map_map_int]

lemma cast_eq_val_div (c k : ℕ) [NeZero (c*k)] (hc : 0 < c) (x : ZMod (c*k)) :
    (x.cast : ZMod k) = ↑((c • x).val / c) := by
  have e : c • x = ↑(c * x.val) := by rw [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [e, ZMod.val_natCast, Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ hc,
    ZMod.cast_eq_val]
  simp

/-- Read level k of ρ at g from level c*k of τ at g by dividing
the cleared expression. -/
def readLevel (A' : Matrix n m ℤ) (B' : Matrix m n ℤ) (c k : ℕ)
    (M : Matrix m m (ZMod (c*k))) : Matrix n n (ZMod k) :=
  (A'.map (Int.castRingHom _) * M * B'.map (Int.castRingHom _)).map
    (fun x => ↑(x.val / c))

lemma Extract.readLevel (h : Extract ρ τ A B)
    (ha : Clears A a A') (hb : Clears B b B')
    (k : ℕ) [NeZero k] [NeZero (a*b*k)] (g : G) :
    readLevel A' B' (a*b) k ((τ g).val.map (ZHat.mod _)) =
      (ρ g).val.map (ZHat.mod k) := by
  unfold E.readLevel
  rw [← h.cleared_mod ha hb]
  ext i j
  rw [Matrix.map_apply, Matrix.smul_apply, ← cast_eq_val_div _ _ (mul_pos ha.pos hb.pos)]
  exact ZHat.cast_mod (dvd_mul_left ..) _

/-! ## Refinement by a separating level -/

/-- k avoids all candidate positive multipliers and is large enough
to detect candidate space inclusions by reduction. -/
def Separates (k : ℕ) (l : List (Summand n × ℕ)) : Prop :=
  (∀ r ∈ l, 0 < r.2 → IsUnit (r.2 : ZMod k)) ∧
  ∀ r ∈ l, ∀ s ∈ l, ∀ i j, ((s.1.proj * r.1.proj - r.1.proj) i j).natAbs < k

open Filter in
lemma exists_separates (l : List (Summand n × ℕ)) :
    ∃ k, 0 < k ∧ Separates k l := by
  have hd : ∀ᶠ k in atTop, ∀ r ∈ l, r.2 < k :=
    (eventually_all_finite l.finite_toSet).mpr fun _ _ => eventually_gt_atTop _
  have hc : ∀ᶠ k in atTop, ∀ r ∈ l, ∀ s ∈ l,
      ∀ i j, ((s.1.proj * r.1.proj - r.1.proj) i j).natAbs < k :=
    (eventually_all_finite l.finite_toSet).mpr fun _ _ =>
      (eventually_all_finite l.finite_toSet).mpr fun _ _ =>
        eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_gt_atTop _
  obtain ⟨a, ha⟩ := eventually_atTop.mp (hd.and hc)
  obtain ⟨k, hak, hp⟩ := Nat.exists_infinite_primes a
  refine ⟨k, hp.pos, ?_, (ha k hak).2⟩
  intro r hr hd
  let : Fact k.Prime := ⟨hp⟩
  rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hd ((ha k hak).1 r hr)

lemma Separates.reflect {k : ℕ} {l : List (Summand n × ℕ)} (h : Separates k l)
    {r s} (hr : r ∈ l) (hs : s ∈ l) (hmod : r.1.over (ZMod k) ≤ s.1.over (ZMod k)) :
    r.1.over ℤ ≤ s.1.over ℤ := by
  let f := Int.castRingHom (ZMod k)
  have he : (s.1.proj * r.1.proj).map f = r.1.proj.map f := by
    rw [Matrix.map_mul]
    ext i j
    have hm := hmod (r.1.map_mem_over f (r.1.proj_col_mem j))
    exact congrFun ((s.1.mem_over_proj _).mp hm) i
  have he' : s.1.proj * r.1.proj = r.1.proj := by
    ext i j
    by_contra ne
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ k).mp
      (congrArg (fun M => M i j) he.symm)
    have hb := Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr ne)
    rw [Int.natAbs_natCast] at hb
    exact not_lt.mpr hb (h.2 r hr s hs i j)
  intro x hx
  rw [Summand.mem_over, Summand.Mem] at hx ⊢
  rw [← hx, ← mul_mv, he']

def IsMultiplier (l : List (Summand n × ℕ)) (c : ℕ) : Prop :=
  0 < c ∧ ∀ r ∈ l, 0 < r.2 → r.2 ∣ c

lemma exists_multiplier (l : List (Summand n × ℕ)) : ∃ c, IsMultiplier l c := by
  induction l with
  | nil => exact ⟨1, Nat.zero_lt_one, by simp⟩
  | cons r l ih =>
    obtain ⟨c, hc, hd⟩ := ih
    refine ⟨max r.2 1 * c, mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_right ..)) hc,
      fun s hs hp => ?_⟩
    rcases List.mem_cons.mp hs with rfl|hs
    · rw [max_eq_left hp]; exact dvd_mul_right ..
    · exact dvd_mul_of_dvd_right (hd s hs hp) _

lemma Separates.correct {k : ℕ} [NeZero k] {l : List (Summand n × ℕ)} (h : Separates k l)
    (hl : ∃ r ∈ l, OrbitCert ρ e r.1 r.2) :
    (∃ r ∈ l, orbitAt ρ e (ZHat.mod k) = r.1.over (ZMod k)) ∧
    ∀ r ∈ l, orbitAt ρ e (ZHat.mod k) = r.1.over (ZMod k) →
      ∀ c, IsMultiplier l c → OrbitCert ρ e r.1 c := by
  obtain ⟨s, hs, ho⟩ := hl
  have hm := ho.mod_eq k (h.1 s hs ho.d_pos)
  refine ⟨⟨s, hs, hm⟩, fun r hr he c hc => ?_⟩
  have eq := hm.symm.trans he
  exact (ho.multiple hc.1 (hc.2 s hs ho.d_pos)).congr
    (le_antisymm (h.reflect hs hr eq.le) (h.reflect hr hs eq.ge))

/-- Test reduced-orbit membership with the finite Galois image. -/
lemma orbitAt_mem_iff_sum (k : ℕ) [NeZero k] (l : List (GL n (ZMod k)))
    (hl : ∀ A, A ∈ l ↔ ∃ g, GeneralLinearGroup.map (ZHat.mod k) (ρ g) = A)
    (x : n → ZMod k) :
    x ∈ orbitAt ρ e (ZHat.mod k) ↔ ∃ c : Fin l.length → ZMod k,
      ∑ i, c i • ((l.get i).val *ᵥ (Int.cast ∘ e)) = x := by
  have he : orbitAt ρ e (ZHat.mod k) = Submodule.span (ZMod k)
      (Set.range (fun i => (l.get i).val *ᵥ (Int.cast ∘ e))) := by
    unfold orbitAt
    congr 1
    ext y
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((hl _).mpr ⟨g, rfl⟩)
      exact ⟨i, by dsimp only; rw [hi]; rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨g, hg⟩ := (hl _).mp (List.mem_iff_get.mpr ⟨i, rfl⟩)
      exact ⟨g, by dsimp only; rw [← hg]; rfl⟩
  rw [he, Submodule.mem_span_range_iff_exists_fun]

end OAI.NumberTheory.Transcendence.MumfordTate.E
