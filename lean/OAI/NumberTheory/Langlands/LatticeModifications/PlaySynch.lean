module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Site.SeeSynch
public import OAI.NumberTheory.Langlands.LatticeModifications.SoftWarpAPI.SoftWarp
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ordered
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
Qualitative played-distance estimate under string and window control.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Tags.String MGL Filter _root_.Topology EN ArithmeticIntersections.Meters Compression FieldSetup Real

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

/-- Ask for very high synchronized depth (multiple of H) and a very small arch move.
We can meet any finite set of such requests. -/
noncomputable abbrev requests : Filter (ℝ × Offset S.n F) := atTop ×ˢ 𝓝 1

variable {S} {p : Nat.Primes} [HaveTrajectory] [HaveLocale] [SoftWarpAPI]

lemma play_synch (l : S.Scope p) (k : Option S.clock.Aux) (v : S.clock.Variant)
    (B j : ℝ) {C : ℝ} (hc : 0 < C)
    {G : Geo finiteKit} {P : PhysicalModel p G} (hP : Player P 1)
    {M : Lab finiteKit} {z : Msg (S.Idx k) Unit M} (hz : z.Valid)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in requests S,
      ∀ {q : l.Quake} {s} {x y : q.Site s} {a b : Offset S.n F} {w : l.Window},
        y.label = l.view x.label w → a⁻¹ * w.1 * b = r.2 →
        ∀ {H t}, 0 < H → t = C * H →
          Synch (r.1 * H) x.string (q.shift w.2.1 y.string) →
          ∀ {d}, Ordered p q.shape s d → ‖d‖ ≤ B →
            let X := (x.offset a).path (S.dial d v) k j
            let Y := (y.offset b).path (S.dial d v) k j
            dist (played P z X.Λ X.M t) (played P z Y.Λ Y.M t) ≤ ε * t := by
  let speeds := fun d => S.clock.speed (S.dial d v).color
  have hcont : Continuous speeds :=
    S.clock.continuous_speed.comp (S.continuous_color v)
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : S.clock.Color) B).exists_bound_of_continuousOn
    hcont.continuousOn
  have cm : Continuous (S.move k) := by
    cases k
    · exact S.okLie.embedding.continuous
    · exact continuous_const
  have ht : Tendsto (fun r => (S.move k r.2)⁻¹) (requests S) (𝓝 1) := by
    simpa using ((cm.tendsto 1).comp
      (show Tendsto Prod.snd (requests S) (𝓝 1) from tendsto_snd)).inv
  have tf : Tendsto Prod.fst (requests S) atTop := tendsto_fst
  filter_upwards [ht.eventually (SoftWarpAPI.warp hP hz he),
    tf.eventually (eventually_gt_atTop 0), tf.eventually (eventually_ge_atTop (C * exp j * K))]
    with r warp h0 h1
  intro q s x y a b w hl hr H t hH hT hs d hd hb
  have ht : 0 < t := hT.symm ▸ mul_pos hc hH
  have hw (i) : t * exp j * speeds d i ≤ r.1 * H := calc
    _ ≤ t * exp j * K := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (le_abs_self _).trans (((norm_le_pi_norm (speeds d) i)).trans
        (hK d (by simpa using hb)))
    _ = (C * exp j * K) * H := by rw [hT]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 hH.le
  have h := x.see_synch hl hs (mul_pos h0 hH) (l.kinematics.sorted (subset_closure hd) v) ht hw a b k
  rw [hr] at h
  simpa using! warp (l.kinematics.step ..) (l.kinematics.step ..) ht.le h

end OAI.NumberTheory.Langlands.LatticeModifications
