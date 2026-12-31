module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.Stow
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Haze

/-!
# Recenter on a rational fit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft

open Tori Escape Bands Tags.String
open Rig (K₀ WI WR iDep dep)
open Gauge (Congr)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} (a : l.Raft)
variable {z : S.Timbre p} (b : l.Turn)

open _root_.OAI.NumberTheory.Langlands.Witt
open Rig (Haze dust mem_dust)

lemma frob_dust (m : ℕ) {s t : ℝ} (n) (le : t ≤ (p.val : ℝ)^m * s) :
    dust p s n ≤ Ideal.comap (Witt.frob ^ (m : ℤ)).toRingHom (dust p t n) := by
  intro x hx
  obtain ⟨y, hy⟩ := mem_dust.mp hx
  rw [Ideal.mem_comap, mem_dust]
  refine ⟨(Witt.frob ^ (m : ℤ)) y, Tags.integralDepth_antitone le ?_⟩
  have e := (Tags.frob_zpow_mem_integralDepth (m : ℤ)).mpr hy
  rwa [map_sub, map_mul, map_pow, map_natCast, zpow_natCast] at e

local notation "λp" => Laurent.pu p (unitBall (K₀ p))

lemma ballast_bdd (d : Fin S.n → ℤ) (m : ℤ) (hd : ∀ i, |d i| ≤ m) :
    (ballast λp d).Bounded m := by
  unfold ballast
  have f (c : Cochar S.n Unit) (hc : ∀ i, -m ≤ c () i) :
      (dg (powv λp c)).matrix.Fil (-m) := by
    intro e i j
    rw [Gauge.matrix_apply, dg_apply]
    by_cases h : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
      exact (Laurent.pz_fil (c e i)).weaken (hc i)
    · rw [Matrix.diagonal_apply_ne _ h]
      exact Laurent.zero_fil _
  refine ⟨f _ (fun i => (abs_le.mp (hd i)).1), ?_⟩
  rw [← map_inv, ← powv_neg]
  exact f _ (fun i => neg_le_neg (abs_le.mp (hd i)).2)

lemma close_flag (g h : Dial b.k)
    (fit : Congr (dust p b.reach S.digits) g.u h.u) (r v) :
    Coset.Close (dep p (b.goal r))
      (Coset.mk (WI p) (a.flag g r * ballast pu (a.spot v r.e)))
      (Coset.mk (WI p) (a.flag h r * ballast pu (a.spot v r.e))) := by
  rw [flag, flag]
  split
  case isFalse => exact .refl _ _
  rename_i q
  let m := 4 * (Fintype.card S.Leg : ℤ)
  have d : 2*m < (S.digits : ℤ) := by
    unfold digits spanCost m
    omega
  have n : 0 < S.digits := by unfold m at d; omega
  have bdd : (ballast λp (a.spot v r.e - a.seat b.k)).Bounded m := by
    refine ballast_bdd _ _ (fun i => ?_)
    exact (abs_sub _ _).trans (by
      unfold seat m
      linarith [a.abs_spot v r.e i, a.abs_spot (a.lo b.k) b.k.e i])
  have c := fit.map _ (frob_dust (b.k.hops r) _ (b.goal_amp q))
  have e := Haze.integral c.inv n
  simp only [mul_assoc, ← ballast_sub]
  refine Haze.close (b := S.digits-2*m) ?_ (sub_pos.mpr d)
  refine Haze.left ?_ (.refl _ _)
  refine e.right bdd ?_
  have fr : Units.map Frame.of.toMonoidHom λp = pu := by
    apply Units.ext
    rw [pu_val]
    exact map_natCast Frame.of _
  rw [map_ballast, fr]

variable {a b}

lemma Stowed.disembark {g h : Dial b.k} {x : a.String z}
    (stowed : a.Stowed b b.k.taps g x)
    (clear : Clear z (S.swing * b.d))
    (fit : Congr (dust p b.reach S.digits) g.u h.u)
    (j : l.J) (port : ∀ r, Gauge.portion r.e (l.field.gauge j) = a.flag h r) :
    a.Box ((a.cue z).shift j⁻¹ x) b.goal (b.aux (tick b.more)) := by
  obtain ⟨lines, aux⟩ := stowed.land clear
  refine ⟨?_, aux⟩
  intro r v on
  rw [Quake.shift_lat, Coset.portion_smul, map_inv, map_inv, port r]
  have close := (a.close_flag b g h fit r v).symm.trans (lines r v on)
  have e := close.smul (.refl _ (a.flag h r)⁻¹)
  rw [Coset.smul_mk, inv_mul_cancel_left] at e
  exact (Coset.close_mk_of_congr (a.beam_congr z (clear.mono (b.report_le ..)) r v)).trans e

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft
