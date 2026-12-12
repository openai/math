module

public import OAI.NumberTheory.Transcendence.Arith.Local.Action
import OAI.NumberTheory.Transcendence.Arith.Local.SenBootstrap

/-!
# A relative approximation criterion

If a germ of a function on the local Galois group, valued in finitely
many copies of Qp, is approximable by Cp-coboundaries to arbitrary
precision **relative to the size of the value**, it vanishes as a germ
on inertia.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local.Sen

open Filter Topology IsUltrametricDist

variable {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]

local notation "K" => ℂ_[p]
local notation "F" => ℚ_[p]

local notation "q" => ‖(p : K)‖

private theorem qpos : 0 < q := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (NeZero.ne _))

private def δ (g : GQp p) (x : K) : K := g • x - x

private theorem δ_mul (g h : GQp p) (x : K) :
    δ (g*h) x = δ g x + g • δ h x := by
  unfold δ
  rw [mul_smul, smul_sub]
  abel

private theorem δ_div (g : GQp p) (x : K) (n : ℕ) :
    δ g (x / p ^ n) = δ g x / p ^ n := by
  let j := MulSemiringAction.toRingHom _ K g
  change j _ - _ = (j x - x) / _
  rw [map_div₀, map_pow, map_natCast, sub_div]

private theorem δ_bound (g : GQp p) (x : K) (n : ℕ) (r : ℝ) :
    ‖δ g (x / p ^ n)‖ ≤ r ↔ ‖δ g x‖ ≤ r * q ^ n := by
  rw [δ_div, norm_div, norm_pow, div_le_iff₀ (pow_pos qpos _)]

private def level (H : OpenSubgroup (GQp p)) (x : I → K) (n : ℕ) :
    OpenSubgroup (GQp p) where
  carrier := {g | g ∈ H ∧ ∀ i, ‖δ g (x i)‖ ≤ q ^ n}
  one_mem' := ⟨H.one_mem, fun i => by simp [δ]⟩
  mul_mem' := by
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    refine ⟨H.mul_mem hg hh, fun i => ?_⟩
    rw [δ_mul]
    exact (norm_add_le_max ..).trans (max_le (hg' _) ((norm_smul_cp ..).trans_le (hh' _)))
  inv_mem' := by
    rintro g ⟨hg, hg'⟩
    refine ⟨H.inv_mem hg, fun i => ?_⟩
    rw [← norm_smul_cp g, δ, smul_sub, smul_inv_smul, norm_sub_rev]
    exact hg' i
  isOpen' := by
    change IsOpen ((H : Set _) ∩ {g | ∀ i, ‖δ g (x i)‖ ≤ q ^ n})
    rw [Set.ofPred_forall]
    simp only [δ, ← dist_eq_norm]
    exact H.isOpen.inter (isOpen_iInter_of_finite fun i =>
      (isOpen_closedBall (x i) (pow_pos (qpos (p := p)) n).ne').preimage
        (show Continuous (fun g : GQp p => g • x i) from continuous_id.smul continuous_const))

private theorem cast_iff {N k : ℕ} (hN : N = p^k) {x : K} {a : ℤ}
    (ha : ‖x - a‖ ≤ q ^ k) (z : ℤ) :
    (z : ZMod N) = a ↔ ‖x - z‖ ≤ q ^ k := by
  subst N
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_pow,
    ← Padic.norm_int_le_pow_iff_dvd, ← norm_algebraMap' K, map_intCast,
    Int.cast_sub, zpow_neg, zpow_natCast, ← inv_pow, ← norm_p p K]
  rw [← dist_eq_norm, ← dist_eq_norm]
  rw [← dist_eq_norm] at ha
  constructor
  · intro h; exact (_root_.dist_triangle_max _ _ _).trans (max_le ha h)
  · intro h; exact (_root_.dist_triangle_max _ _ _).trans (max_le ((dist_comm ..).trans_le ha) h)

private theorem cast_additive {G : OpenSubgroup (GQp p)}
    {x : K} {k : ℕ} (a : G → ℤ) (ha : ∀ g, ‖δ g.val x - a g‖ ≤ q ^ k) :
    AdditiveOn (fun g => (a g : ZMod (p ^ k))) := by
  intro g h
  rw [← Int.cast_add]
  symm
  apply (cast_iff rfl (ha (g*h)) _).mpr
  rw [Int.cast_add, show (g*h).val = g.val * h.val from rfl, δ_mul, add_sub_add_comm,
    ← show g.val • (a h : K) = _ from
      map_intCast (MulSemiringAction.toRingHom _ K g.val) (a h), ← smul_sub]
  exact (norm_add_le_max ..).trans (max_le (ha g) ((norm_smul_cp ..).trans_le (ha h)))

private theorem realize (H : OpenSubgroup (GQp p)) (x : I → K) (L : ℕ)
    (h : ∀ n i (g : level H x n), ∃ a : ℤ, ‖δ g.val (x i / p ^ n) - a‖ ≤ q^(L+1)) :
    ∃ f : Filtration p I L, f.G = level H x := by
  choose a ha using h
  have hb n i k (hk : k ≤ L) (g : level H x n) :
      ‖δ g.val (x i / p ^ n) - a n i g‖ ≤ q^(k+1) :=
    (ha ..).trans (pow_le_pow_of_le_one qpos.le (norm_p_lt_one p K).le (by omega))
  have hker (N n k : ℕ) (hN : N = p^(k+1)) (hk : k ≤ L) (g : level H x n) :
      (∀ i, (a n i g : ZMod N) = 0) ↔ g.val ∈ level H x (n+(k+1)) := by
    change _ ↔ g.val ∈ H ∧ ∀ i, ‖δ g.val (x i)‖ ≤ _
    rw [and_iff_right g.prop.1]
    refine forall_congr' fun i => ?_
    have hh := cast_iff hN (hb n i k hk g) 0
    rw [Int.cast_zero, eq_comm, Int.cast_zero, sub_zero, δ_bound, mul_comm, ← pow_add] at hh
    exact hh
  refine ⟨⟨level H x, ?_, fun n i g => a n i g,
    fun n => hker p n 0 (by simp) (Nat.zero_le _), ?_⟩, rfl⟩
  · exact fun n _ hg => ⟨hg.1, fun i => (hg.2 i).trans
      (pow_le_pow_of_le_one qpos.le (norm_p_lt_one p K).le (Nat.le_succ _))⟩
  · intro n i k hk
    refine ⟨_, cast_additive (a n i) (hb n i k hk), ?_,
      fun g hg => (hker _ n k rfl hk g).mpr hg i, x i / p ^ n, fun g z hz => ?_⟩
    · intro g
      exact map_intCast (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)) _
    · rw [norm_pow]
      exact (cast_iff rfl (hb n i k hk g) z).mp hz


/-- Relative approximation criterion on the germ at the identity.
The function is `f`, valued in finitely many copies of Qp. -/
public theorem relative (f : GQp p → I → F)
    (h : ∀ i, ∀ ε : ℝ, 0 < ε → ∃ x : K, ∀ᶠ g : GQp p in 𝓝 1,
      ‖g • x - x - algebraMap F K (f g i)‖ ≤ ε * ‖f g‖) :
    ∃ G : OpenSubgroup (GQp p), ∀ g ∈ G, g ∈ inertia p → f g = 0 := by
  obtain ⟨L, hL⟩ := Filtration.inertia_persists p I
  let ε := q ^ (L+1)
  have he : 0 < ε := pow_pos qpos _
  have he' : ε < 1 := pow_lt_one₀ qpos.le (norm_p_lt_one p K) (by omega)
  choose x hx using fun i => h i ε he
  obtain ⟨T, hT, hsub⟩ := (krullTopology_mem_nhds_one_iff _ _ _).mp
    (eventually_all.mpr hx)
  let H : OpenSubgroup (GQp p) := ⟨T.fixingSubgroup, (InfiniteGalois.isOpen_iff_finite _).mpr hT⟩
  have happ (g) (hg : g ∈ H) i :
      ‖δ g (x i) - algebraMap F K (f g i)‖ ≤ ε * ‖f g‖ :=
    hsub hg i
  have hbound n g (hg : g ∈ level H x n) : ‖f g‖ ≤ q ^ n := by
    have hb : ‖f g‖ ≤ max (ε * ‖f g‖) (q ^ n) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      rw [← norm_algebraMap' K, ← sub_add_cancel (algebraMap F K _) (δ g (x i))]
      exact (norm_add_le_max ..).trans
        (max_le_max ((norm_sub_rev ..).trans_le (happ g hg.1 i)) (hg.2 i))
    by_contra! hlt
    exact hb.not_gt (max_lt
      (mul_lt_of_lt_one_left ((pow_pos qpos _).trans hlt) he') hlt)
  have lift n i (g) (hg : g ∈ level H x n) :
      ∃ a : ℤ, ‖δ g (x i / p ^ n) - a‖ ≤ ε := by
    have hb := hbound n g hg
    have hq : ‖(p : F)‖ = q := by rw [norm_p p F, norm_p p K]
    let z : ℤ_[p] := ⟨f g i / p ^ n, by
      rw [norm_div, norm_pow, hq]
      exact div_le_one_of_le₀ ((norm_le_pi_norm _ _).trans hb) (pow_pos qpos _).le⟩
    obtain ⟨a, ha⟩ := PadicInt.denseRange_intCast.exists_dist_lt z he
    refine ⟨a, ?_⟩
    rw [δ_div, ← sub_add_sub_cancel _ (algebraMap F K z)]
    apply (norm_add_le_max ..).trans
    apply max_le
    · change ‖_ - algebraMap F K (f g i / p ^ n)‖ ≤ ε
      rw [map_div₀, map_pow, map_natCast, ← sub_div, norm_div, norm_pow,
        div_le_iff₀ (pow_pos qpos _)]
      exact (happ g hg.1 i).trans (mul_le_mul_of_nonneg_left hb he.le)
    · rw [← map_intCast (algebraMap F K), ← map_sub, norm_algebraMap',
        ← PadicInt.coe_intCast, ← dist_eq_norm]
      exact ha.le
  obtain ⟨fil, hfil⟩ := realize H x L fun n i g => lift n i _ g.prop
  refine ⟨fil.G 0, fun g hg hi => ?_⟩
  by_contra hne
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hne) (norm_p_lt_one p K)
  exact hn.not_ge (hbound n g (hfil ▸ hL fil g hg hi n))

end OAI.NumberTheory.Transcendence.Arith.Local.Sen
