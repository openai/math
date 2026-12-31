module

public import OAI.NumberTheory.Langlands.PeriodRealization
public import OAI.NumberTheory.Langlands.Near.Dawn
public import OAI.NumberTheory.Langlands.Near.Lull
import OAI.NumberTheory.Langlands.Near.Toll
import OAI.NumberTheory.Langlands.Near.Scope.White

/-!
# Period transport
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open ArithmeticGeometry.Langlands


open FF FF.B NearDisc Scope

variable {p n : ℕ} [Fact p.Prime] {G : Subgroup (Gp p)}
  {H : Type} [Group H] [TopologicalSpace H]

namespace Scope
variable [Theory] (S : Scope p)

def twin : Face p S.I S.J where
  map := S.view
  le _ := norm_res_le ..

def win : Face p S.I S.J where
  map := S.turn
  le _ := norm_phi_le ..

private lemma peer_inj {K} :
    Function.Injective (fun X : Mat n _ => (peer p K).mapMatrix X) :=
  fun _ _ h => Matrix.ext fun i j => res_injective K.le_allPlus
    (congrArg (fun v => v i j) h)

variable [Theta] [TLaws] [Divisors] [Estimates] [ScalarTheory]

lemma rainbow {d : ℕ} {X : Mat n _} (h : Chromatic S.twin S.win d X) :
    ∃ X', (peer p S.I).mapMatrix X' = X ∧
      (frob p _).toAlgHom.mapMatrix X' = ((p : Glass p .allPlus)^d) • X' := by
  have eq (i j) : S.turn (X i j) = p^d * S.view (X i j) := congrArg (fun v => v i j) h
  choose x hx using fun i j => S.extend (eq i j)
  refine ⟨Matrix.of x, Matrix.ext hx, Matrix.ext fun i j => ?_⟩
  change frob p _ (x i j) = p^d * x i j
  apply res_injective S.J.le_allPlus
  change peer p _ _ = peer p _ _
  rw [map_mul, map_pow, map_natCast, ← S.turn_peer, ← S.view_peer, hx, eq]

lemma sky {W : Twist G p n H} {s} (a : Arrived (ray p _) S.twin S.win S.song W s) :
    ∃ d : ℕ, ∃ X Y : Mat n (Glass p .allPlus),
      Y*X = (ray p .allPlus^d * ray p .allPlus^d) • 1 ∧
      (frob p _).toAlgHom.mapMatrix X = (p : Glass p .allPlus)^d • X ∧
      ∀ g : G, g • s = s →
        pour _ (W.c g s).val * (galois _ g.val).mapMatrix X =
          pitch (Glass p .allPlus) g.val^d • X * pour _ (W.c g 0).val := by
  obtain ⟨d, X, Y, hx, hy, inv, hg⟩ := a
  obtain ⟨X, rfl, hf⟩ := S.rainbow hx
  obtain ⟨Y, rfl, -⟩ := S.rainbow hy
  refine ⟨d, X, Y, peer_inj (K := S.I) ?_, hf, fun g e => peer_inj (K := S.I) ?_⟩
  all_goals beta_reduce
  · rw [map_mul, map_smulAlg, map_one, map_mul, map_pow, peer_ray, inv]
  · have comm : (peer p S.I).mapMatrix ((galois _ g.val).mapMatrix X) =
        (galois _ g.val).mapMatrix ((peer p S.I).mapMatrix X) :=
      Matrix.ext fun _ _ => res_smul ..
    rw [map_mul, pour_map, map_mul, pour_map, map_smulAlg, map_pow, pitch_map, comm]
    exact hg g e

end Scope

section
variable {A B : Type} [CommRing A] [Algebra ℚ_[p] A] [CommRing B] [Algebra ℚ_[p] B]
  (f : A →ₐ[ℚ_[p]] B) {t : A} {X : Mat n A}

private lemma descend {M} (u : IsUnit (f t)) (hx : f.mapMatrix X = f t • M)
    (g : A →ₐ[ℚ_[p]] A) (h : B →ₐ[ℚ_[p]] B) (comm : ∀ a, h (f a) = f (g a))
    (c : A) (ht : g t = c*t)
    {P Q : Mat n ℚ_[p]}
    (e : pour A P * g.mapMatrix X = c • X * pour A Q) :
    pour B P * h.mapMatrix M = M * pour B Q := by
  have cross : h.mapMatrix (f.mapMatrix X) = f.mapMatrix (g.mapMatrix X) :=
    Matrix.ext fun _ _ => comm _
  apply (u.map h).smul_left_cancel.mp
  have k := congrArg f.mapMatrix e
  rw [map_mul, map_mul, pour_map, pour_map, map_smulAlg, ← cross, hx, map_smulAlg] at k
  rw [← mul_smul_comm, k, ← smul_mul_assoc (h (f t)), comm, ht, map_mul, mul_smul]

private lemma divisible (u : IsUnit (f t)) {Y} (inv : Y * X = (t*t) • 1) :
    ∃ M, IsUnit M ∧ f.mapMatrix X = f t • M := by
  have div (a : Mat n A) : ∃ b, f.mapMatrix a = f t • b :=
    ⟨u.unit⁻¹ • _, (smul_inv_smul u.unit (f.mapMatrix a)).symm⟩
  obtain ⟨M, hm⟩ := div X
  obtain ⟨N, hn⟩ := div Y
  refine ⟨_, IsUnit.of_mul_eq_one_right N ((u.mul u).smul_left_cancel.mp ?_), hm⟩
  have k := congrArg f.mapMatrix inv
  rw [map_mul, hm, hn, map_smulAlg, map_mul, map_one, smul_mul_assoc, mul_smul_comm,
    ← mul_smul] at k
  exact k

end

variable [Theory] [Theta] [TLaws] [Divisors] [Estimates] [ScalarTheory] [WittData]
  [PeriodRings] [PeriodRingModel] [PeriodRealization] [Sen.TateH0] [DiskLaw] [PulseLaw]
open PeriodRealization

theorem here : Here := by
  intro p n hp G ho H _ _ _ _ W
  obtain ⟨S⟩ := (inferInstance : Nonempty (Scope p))
  obtain ⟨L, cost⟩ := toll p S.I isCompact_Icc
  have gaps := S.gaps cost
  have hr : S.twin.Rays := ⟨1, Nat.one_pos, fun x => by rw [pow_one]; exact S.view_ice x⟩
  have hp' : S.win.Rays :=
    ⟨p, hp.out.pos, fun x => (S.turn_ice x).trans (map_pow ..)⟩
  apply (daybreak S.song not_false not_false hr hp'
    (S.turn_ray.trans (congrArg _ S.view_ray.symm))
    gaps (S.gaps_view gaps) cost (fun _ _ _ _ _ U => S.lull ho U) W).mono
  intro s a
  obtain ⟨d, X, Y, inv, hf, hg⟩ := S.sky a
  have u : IsUnit (ofPlus p (ray p _ ^ d)) := by
    rw [map_pow, ray, ofPlus_t]
    exact (BCris.isUnit_t p).pow d
  obtain ⟨M, m, hm⟩ := divisible _ u inv
  refine ⟨M, m, ?_, fun g e => ?_⟩
  · have h := descend _ u hm (frob p _).toAlgHom (BCris.phi p).toAlgHom
      phi_ofPlus (p^d)
      (by rw [map_pow, ray, AlgEquiv.coe_toAlgHom, frob_t, mul_pow])
      (P := 1) (Q := 1) (by rw [map_one, one_mul, mul_one, hf])
    rw [map_one, one_mul, mul_one] at h
    exact h
  · refine descend _ u hm (galois _ g.val)
      (MulSemiringAction.toAlgHom ℚ_[p] (BCris p) g.val)
      (smul_ofPlus g.val) _ ?_ (hg g e)
    rw [map_pow, galois_apply, ray, smul_t, Algebra.smul_def, mul_pow, pitch]

end OAI.NumberTheory.Langlands.Near
