module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Model
public import OAI.NumberTheory.RankCircuits.XL.Auto.Spherical
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

namespace Model
open Auto.GL2

variable {q : Primes} {M : Type} [AddCommGroup M] [DistribMulAction GA M]
  [DistribMulAction GQ M]
variable (a : Model q M)
variable {x : M}

/-! Spherical case of residue detection; Frobenius identities; Eichler–Shimura. -/

omit [DistribMulAction GQ M] in
lemma stable_k {U : Subgroup (Kq q)} [hU : U.Normal]
    (hx : Stable q U x) (k) :
    Stable q U (hereK q k • x) := by
  intro g hg
  rw [← inv_smul_eq_iff, ← mul_smul, ← mul_smul, ← map_inv, ← map_mul, ← map_mul]
  exact hx _ (by simpa [mul_assoc] using hU.conj_mem _ hg k⁻¹)

lemma d_sl (hx : Stable q det.ker x) (hj : x ∈ a.J) :
    a.d x = 0 := by
  have z := a.d_manin x hj 1 1 (by simp)
  rw [← PadicInt.coe_one, ← kin_upper, ← kin_lower, hereG_kin, hereG_kin,
      hx _ (by simp), hx _ (by simp)] at z
  exact add_eq_left.mp z

lemma zero_sl (hx : Stable q det.ker x) (hj : x ∈ a.J) :
    x = 0 :=
  a.d_detect _ hj fun k => a.d_sl (stable_k hx k) (a.j_shift hj _)

lemma lift_sl (hx : Stable q det.ker x)
    (e : ∀ k, a.r (hereK q k • x) = 0) :
    a.b • x = 0 :=
  a.zero_sl (hx.smul _) (a.r_detect _ (a.spherical x hx)
    (fun _ => by rw [smul_comm, map_nsmul, e, smul_zero]))

lemma lift_sph (hx : Sph q x) (e : a.r x = 0) :
    a.b • x = 0 :=
  a.lift_sl (hx.stable _) fun _ => by rw [hx.eq, e]

variable [SMulCommClass GA GQ M]

/-- Inertial unramifiedness with diagonal correction at determinant-one level. -/
lemma unram {t} (ht : t ∈ inertia q) (hx : Stable q det.ker x) :
    a.b • (double q t x - x) = 0 := by
  have hy := hx.smul (loc q t)
  refine a.lift_sl ((stable_k hy _).sub hx) ?_
  intro k
  rw [smul_sub, map_sub, sub_eq_zero, ← a.r_double (hereK q k • x) t ht]
  congr 1
  rw [double, double, ← smul_comm (hereK q k) (loc q t), ← mul_smul, ← mul_smul,
      ← inv_smul_eq_iff, ← mul_smul, ← map_mul, ← map_mul, ← map_inv, ← map_mul]
  exact hy _ (by rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul,
    mul_comm (det k) (det (mirror q t)), inv_mul_cancel])

variable {n : ℕ}

lemma r_inertia (hx : Stable q (flag q n) x) {t} (ht : t ∈ inertia q) :
    a.r (loc q t • x) = a.r x := by
  rw [← a.r_double x t ht, double, smul_comm, mirror, hx _ (diagA_mem_flag ..)]

lemma r_f (hx : Stable q (flag q n) x) :
    a.r (loc q (frob q) • x) = q.val • a.r (arm q • x) := by
  rw [← a.r_inertia (hx.smul _) a.isFr, ← mul_smul, ← map_mul, inv_mul_cancel_right,
      ← a.r_fr, ← smul_comm (arm q), inv_smul_smul]

lemma r_up (hx : Stable q (flag q n) x) :
    a.r (Up q x) = a.r (loc q (frob q) • x) := by
  rw [Up_eq, map_sum, a.r_f hx, arm]
  simp only [Hecke.alpha, map_mul, mul_smul, a.r_upper, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]

lemma r_beta (hx : Sph q x) :
    a.r (hereG q (Hecke.beta q) • x) =
    q.val • a.r (Zq q • (loc q (frob q))⁻¹ • x) := by
  have mul : arm q * hereG q (Hecke.beta q) = Zq q := by
    rw [arm, ← map_mul, Zq]
    congr 1
    ext <;> simp [Hecke.beta]
  have z := a.r_f ((hx.stable (flag q 1)).W.smul (loc q (frob q))⁻¹)
  rwa [smul_inv_smul, hx.W_one, ← smul_comm (hereG q _), ← mul_smul, mul] at z

omit [DistribMulAction GQ M] [SMulCommClass GA GQ M] in
lemma sph_z (hx : Sph q x) :
    Sph q (Zq q • x) := by
  intro k _
  rw [← mul_smul, (Subgroup.mem_center_iff.mp (Zq_mem_center q)), mul_smul, hx.eq]

lemma es (hx : Sph q x) :
    a.b • (Hec q x -
      (loc q (frob q) • x + q.val • Zq q • (loc q (frob q))⁻¹ • x)) = 0 := by
  apply a.lift_sph (hx.hec.sub ((hx.smul _).add ((sph_z (hx.smul _)).smul _)))
  rw [map_sub, map_add, Hec_eq, map_add, a.r_up (hx.stable (flag q 1)),
      a.r_beta hx, map_nsmul, sub_self]

lemma d_inertia (hx : Stable q (flag q n) x) (hj : x ∈ a.J)
    {t} (ht : t ∈ inertia q) :
    a.d (loc q t • x) = a.d x := by
  rw [← a.d_double x hj t ht, double, smul_comm, mirror, hx _ (diagA_mem_flag ..)]

lemma d_f (hx : Stable q (flag q n) x) (hj : x ∈ a.J) :
    a.d (loc q (frob q) • x) = -(q.val • a.d (Wq q 1 • x)) := by
  have z : arm q • x = hereG q turn • Wq q 1 • x := by
    rw [← mul_smul, Wq, ← map_mul, Hecke.w, pow_one, mul_inv_cancel_left, arm]
  have e : a.d (loc q a.φ • x) = q.val • a.d (arm q • x) := by
    rw [← a.d_fr _ (a.j_shift hj _), ← smul_comm (arm q), inv_smul_smul]
  rw [← a.d_inertia (hx.smul _) (a.j_loc hj _) a.isFr, ← mul_smul, ← map_mul,
      inv_mul_cancel_right, e, z, a.d_turn _ (a.j_shift hj _), smul_neg]
