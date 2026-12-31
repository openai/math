module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.Blade
public import OAI.NumberTheory.Langlands.LatticeModifications.Dictionary
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Tier
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Escape.Risk

/-!
# Reef construction
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft

open ArithmeticGeometry.Langlands

open MGL Escape Bands Matrix

section norm
variable {n : ℕ} {K : Type} [NormedField K] [IsUltrametricDist K]

private lemma primitive [NeZero n] {v : Fin n → K} (hv : v ≠ 0) :
    ∃ ℓ : Fin n → unitBall K, unitBall.residue K ∘ ℓ ≠ 0 ∧
      ∃ t : K, (fun i => (ℓ i : K)) = t • v := by
  obtain ⟨j, -, h⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) Finset.univ_nonempty
  have hj : v j ≠ 0 := by
    intro e
    refine hv (funext fun i => ?_)
    simpa [e] using h i (Finset.mem_univ i)
  have hm (i) : (v j)⁻¹ * v i ∈ unitBall K := by
    change ‖_‖ ≤ 1
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hj), mul_one]
    exact h i (Finset.mem_univ i)
  let ℓ (i) : unitBall K := ⟨_, hm i⟩
  refine ⟨ℓ, fun e => ?_, (v j)⁻¹, rfl⟩
  have : ℓ j = 1 := Subtype.ext (inv_mul_cancel₀ hj)
  simpa [this] using congrFun e j

private lemma expands (g : MGL n K) (d : Fin n → K) (j : Fin n)
    (hg : ∀ i k, ‖g.val i k‖ ≤ 1) (hd : ∀ i, i ≠ j → 1 ≤ ‖d i‖)
    (ℓ : Fin n → K) (hℓ : ∀ i, ‖(g.val *ᵥ ℓ) i‖ ≤ 1)
    (hne : 1 ≤ ‖(g.val *ᵥ ℓ) j‖)
    (y : Fin n → K) (hy : y ⬝ᵥ ℓ = 0) :
    ‖y‖ ≤ ‖y ᵥ* ((g⁻¹).val * diagonal d)‖ := by
  let z := y ᵥ* (g⁻¹).val
  let w := g.val *ᵥ ℓ
  let b := ‖z ᵥ* diagonal d‖
  have bn : 0 ≤ b := norm_nonneg _
  have zy : z ᵥ* g.val = y := by simp [z]
  have zw : z ⬝ᵥ w = 0 := by rw [dotProduct_mulVec, zy, hy]
  have hz (i) (hi : i ≠ j) : ‖z i‖ ≤ b := by
    have := norm_le_pi_norm (z ᵥ* diagonal d) i
    rw [vecMul_diagonal, norm_mul] at this
    exact (le_mul_of_one_le_right (norm_nonneg _) (hd i hi)).trans this
  have hz' (i) : ‖z i‖ ≤ b := by
    by_cases h : i = j
    swap; · exact hz i h
    rw [h]
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_eq_zero_iff_eq_neg] at zw
    refine (le_mul_of_one_le_right (norm_nonneg _) hne).trans ?_
    change ‖z j‖ * ‖w j‖ ≤ b
    rw [← norm_mul, zw, norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg bn (fun k hk => ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hℓ k)).trans
      (hz k (Finset.mem_erase.mp hk).1)
  rw [← vecMul_vecMul]
  change ‖y‖ ≤ b
  rw [← zy, pi_norm_le_iff_of_nonneg bn]
  intro k
  change ‖∑ i, z i * g.val i k‖ ≤ b
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg bn (fun i _ => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hg i k)).trans (hz' i)

end norm

open _root_.OAI.NumberTheory.Langlands.Witt Tori
open scoped Laurent.PAdic

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} (a : l.Raft)

private def integral (p : Nat.Primes) : WK p →+* unitBall (CpUnram p) :=
  Laurent.of.codRestrict _ (fun x => by
    have h := Laurent.fil_iff_norm_le.mp (Laurent.fil_of x)
    rw [Laurent.radius_coe] at h
    change ‖_‖ ≤ 1
    simpa using h)

private lemma psmall (p : Nat.Primes) : ‖(p.val : CpUnram p)‖ < 1 := by
  rw [Laurent.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)

variable (w : l.Helm) {k : l.Tack}

private def roll (x : Stroke k) : l.J :=
  x.bank⁻¹ * ((a.axle w)⁻¹ * a.axle (w.push k))

local notation "view" => J.gauge
local notation "λp" => Laurent.pu p (KR p)

private lemma away (x : Stroke k) {e} (ne : l.above e ≠ k.quay) :
    view (a.roll w x) e = 1 := by
  suffices Gauge.portion e (view (a.roll w x)) = 1 from congrFun this ()
  simp only [roll, map_mul, map_inv, x.away ne]
  rw [a.axle_view, a.axle_view, w.push_other ne]
  simp

private lemma roll_here (here : w.Here k) (x : Stroke k) :
    Gauge.portion k.e (view (a.roll w x)) =
      (Gauge.map Laurent.of x.head.u)⁻¹ * ballast λp (a.seat k.fore - a.seat k) := by
  simp only [roll, map_mul, map_inv, x.here, ballast_sub]
  rw [a.axle_view, a.axle_view, here, w.push_here k]

private lemma through (here : w.Here k)
    (ℓ : Fin S.n → unitBall (CpUnram p)) (x : Stroke k)
    (h : x.test ((unitBall.residue _).comp (integral p)) (unitBall.residue _ ∘ ℓ) ≠ 0)
    (y : Fin S.n → CpUnram p) (hy : y ⬝ᵥ (fun t => (ℓ t : CpUnram p)) = 0) :
    ‖y‖ ≤ ‖y ᵥ* (view (a.roll w x) k.e).val‖ := by
  let g := Gauge.map Laurent.of x.head.u ()
  let M := Gauge.map (integral p) x.head.u ()
  let v := M.val *ᵥ ℓ
  have vm (j) : (g.val *ᵥ (fun t => (ℓ t : CpUnram p))) j = v j :=
    (RingHom.map_mulVec (unitBall _).subtype M.val ℓ j).symm
  have vn : unitBall.residue _ (v k.high) ≠ 0 := by
    unfold v
    rw [RingHom.map_mulVec]
    exact h
  change ‖y‖ ≤ ‖y ᵥ* (Gauge.portion k.e (view (a.roll w x)) ()).val‖
  rw [roll_here _ _ here]
  apply expands g _ k.high _ _ _ _ _ y hy
  · exact fun i j => (M.val i j).2
  · intro i hi
    change 1 ≤ ‖(λp ^ (a.seat k.fore i - a.seat k i)).val‖
    rw [seat_aft, k.fore_aft, Units.val_zpow_eq_zpow_val, norm_zpow]
    exact one_le_zpow_of_nonpos₀ (norm_pos_iff.mpr (Units.ne_zero _))
      (psmall p).le (sub_nonpos.mpr (a.hi_le k hi))
  · intro j; rw [vm]; exact (v j).2
  · rw [vm]; exact not_lt.mp (fun hz => vn (unitBall.residue_eq_zero.mpr hz))

private lemma pass_norm (D : l.Dictionary) (e) (j : l.J)
    (y : Fin S.n → (l.above e).1.Comp) :
    ‖(D.emb e).toRingHom ∘ y‖ ≤
      ‖((D.emb e).toRingHom ∘ y) ᵥ* (view j e).val‖ →
    ‖y‖ ≤ ‖y ᵥ* (l.localize j (l.above e)).val‖ := by
  let f (e) := (D.emb e).toRingHom
  intro h
  have nrm (z : Fin S.n → (l.above e).1.Comp) : ‖f e ∘ z‖ = ‖z‖ := by
    have he (j) : ‖(f e ∘ z) j‖ = ‖z j‖ :=
      (D.isometry_emb e).norm_map_of_map_zero (map_zero _) _
    exact le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
        (fun j => (he j).trans_le (norm_le_pi_norm _ _)))
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
        (fun j => (he j).symm.trans_le (norm_le_pi_norm _ _)))
  rw [← nrm, ← nrm (y ᵥ* _)]
  have fm (j : l.J) :
      f e ∘ (y ᵥ* (l.localize j (l.above e)).val) = (f e ∘ y) ᵥ* (J.gauge j e).val := by
    rw [← D.map_localize]; exact funext (RingHom.map_vecMul (f e) _ y)
  rw [fm]
  exact h

open Rig (mark mark_one mark_mul compact_mark Ledger)

private lemma safe_strokes (D : l.Dictionary) (many : 4 ≤ k.fieldSize)
    (b : Risk.Wire S.n F p) (hb : ∀ v, b v ≠ 0) (here : w.Here k) :
    ∃ G : Set (Stroke k),
      Ledger (k.fieldSize / 2) S.digits (fun _ => Stroke.code '' G) ∧
      ∀ x ∈ G, Risk.Safe b (l.localize (a.roll w x)) := by
  let f := (D.emb k.e).toRingHom
  obtain ⟨ℓ, hℓ, t, ht⟩ := primitive (v := f ∘ b k.quay) (by
    intro eq
    exact hb _ (funext fun j => (map_eq_zero f).mp (congrFun eq j)))
  refine ⟨_, Stroke.ledger k ((unitBall.residue _).comp (integral p)) _ hℓ many, ?_⟩
  intro x hx v y hy
  by_cases same : v = k.quay
  · subst v
    refine pass_norm D k.e _ _ (a.through w here ℓ x hx _ ?_)
    rw [ht, dotProduct_smul, ← RingHom.map_dotProduct, hy, map_zero, smul_zero]
  obtain ⟨e, rfl⟩ := l.above_surjective v
  apply pass_norm D e
  rw [a.away w x same, Units.val_one, vecMul_one]

open Set
open scoped Pointwise

variable [HaveLocale]

private lemma mark_eq (d) (j : l.J) :
    mark d j = (insertPrime (l.localize j))⁻¹ • d := by
  let := l.action
  exact l.geometry_OK.as_smul ..

private def jac (l : S.Scope p) : l.J →* Multiplicative ℝ :=
  logDet.comp (insertPrime.comp l.localize)

private lemma unitJac (x : l.J) (hx : x ∈ J.unit _ _ _ _) :
    jac l x = 1 := by
  let U : Subgroup l.J := J.unit _ _ _ _
  have hU : IsCompact (U : Set l.J) := J.Valid.co.isCompact
  have cont : Continuous (jac l) :=
    continuous_logDet.comp (continuous_insertPrime.comp l.localize_homeo.continuous)
  let : ClosedIciTopology (Multiplicative ℝ) := inferInstanceAs (ClosedIciTopology ℝ)
  let : ClosedIicTopology (Multiplicative ℝ) := inferInstanceAs (ClosedIicTopology ℝ)
  obtain ⟨b, hb⟩ := hU.bddAbove_image cont.continuousOn
  have le (x : l.J) (hx : x ∈ U) : jac l x ≤ 1 := by
    by_contra! ht
    obtain ⟨n, hn⟩ := exists_lt_pow ht b
    exact hn.not_ge (hb ⟨x^n, U.pow_mem hx n, map_pow ..⟩)
  exact (le x hx).antisymm (by simpa using le x⁻¹ (U.inv_mem hx))

public theorem reefs [HaveDictionary] (hs : S.Strong p) : a.Reefs := by
  intro D hD w₀
  let U : Subgroup l.J := J.unit _ _ _ _
  have hU : IsCompact (U : Set l.J) := J.Valid.co.isCompact
  let delta (t : l.Helm × l.Helm) := (a.axle t.1)⁻¹ * a.axle t.2
  obtain ⟨A, K, hA, hK, sub, avoid⟩ := Risk.avoid
    (compact_mark hD (isCompact_singleton (x := a.axle w₀)))
    ((hU.mul (finite_range delta).isCompact).image l.localize_homeo.continuous)
    (fun w => (jac l (a.axle w₀))⁻¹ * jac l (a.axle w)) w₀ (inv_mul_cancel _)
  let B w := {d | mark d (a.axle w) ∈ A w}
  have mem (w d) : d ∈ B w ↔ mark d (a.axle w) ∈ A w := Iff.rfl
  refine ⟨B, _, ?_, ?_, compact_mark hK (finite_range (fun w => (a.axle w)⁻¹)).isCompact, ?_⟩
  · intro w k here d hd
    obtain ⟨b, hb, h⟩ := avoid w (mark d (a.axle w)) hd
    have many : 4 ≤ k.fieldSize := by
      have : (4:ℝ) ≤ k.fieldSize := by linarith [hs.swing_lin, S.swing_ge, k.prime_size]
      exact_mod_cast this
    obtain ⟨G, hG, g⟩ := a.safe_strokes w l.dict many b hb here
    refine ⟨G, hG, fun x hx => ?_⟩
    have eq : a.rowlock w x * a.axle (w.push k) = a.axle w * a.roll w x := by
      simp only [rowlock, roll, mul_assoc]
    rw [mem, ← mark_mul, eq, mark_mul, mark_eq (mark d (a.axle w)) (a.roll w x)]
    refine h (w.push k) (l.localize (a.roll w x)) ?_ ?_ (g x hx)
    · exact mem_image_of_mem _ (mul_mem_mul (U.inv_mem x.unit)
        (mem_range_self (w, w.push k) (f := delta)))
    · change jac l (a.roll w x) = _
      rw [roll, map_mul, map_inv, unitJac _ x.unit, inv_one, one_mul, map_mul, map_inv,
        _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  · exact fun d hd => (mem ..).mpr (hA ⟨d, hd, _, rfl, rfl⟩)
  · intro w d hd
    exact ⟨mark d (a.axle w), sub w ((mem ..).mp hd), _, mem_range_self w,
      by rw [← mark_mul, mul_inv_cancel, mark_one]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft
