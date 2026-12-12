module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.Axes
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.UniformDiskBounds

/-!
# Disk approximation on Whole

Transfer of `JetCost.Breeze` (approximation of interpolating disks)
from AuxiliaryCompletion to Whole/amplified completion. Given a single-tray
approximation to the boundary data, one obtains the `Vane`
at a possibly larger radius-permitted register, which one can
place on a fresh tray; triangle and isometry complete the proof.

Uses and adapts JetCost.Spray (clipping, reassociation).
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Whole
open Supply OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation SurfaceEnergy JetCost ThermalPrice CAT ShiftedLattice Filter Topology

private lemma seek_ge {κ : Type*} [Preorder κ] [IsDirectedOrder κ]
    {X : κ → Type*} {Y : Type*} [∀ i, MetricSpace (X i)] [MetricSpace Y]
    {F : Flight X} (P : F.Port Y) (j : κ) (y : Y) {ε} (e : 0 < ε) :
    ∃ i x, j ≤ i ∧ dist (P i x) y ≤ ε := by
  obtain ⟨i,x,d⟩ := P.approx y e
  obtain ⟨k,h,h'⟩ := exists_ge_ge i j
  exact ⟨k, F.hop h x, h', by rw [P.compat, dist_comm]; exact d.le⟩

variable [InterpolationSystem] {ι : Type} {b : ChargeScale ι} {s : ι → Side} {p : ∀ i, Thermal (b.t i)}
  {S : Mask (Safe b.arch)} [Mask.Full S] {L : Nook (.arch b s p) S}
  {I : L.D → Type 1} {A : Safe b.arch}

local notation "F" => PriceSystem.arch b s p

omit [Mask.Full S] in
private lemma dist_place_pair {t q : Tray L.reg I} (a : t.Apart q)
    (d : Hall F ((A ◇ t.reg) ◇ q.reg)) (x : AuxiliaryCompletion F S (A ◇ t.reg)) :
    dist (place F L (t.pair q a) (run assocG d)) ((table F L).put t x) =
      dist (AuxiliaryCompletion.put S d) (x ⊠ AuxiliaryCompletion.o F S q.reg) := by
  rw [← (table F L).put_pad (Tray.left_le_pair a), Tray.pad_pair, place,
    fill, AuxiliaryCompletion.put_run, ((table F L).put_iso _).dist_eq, dist_run]

private abbrev up (t : Tray L.reg I) (u : C(Circle, AuxiliaryCompletion F S (A ◇ t.reg))) :
    C(Circle, Whole F L I A) :=
  (((table F L).port I A).maps Circle) t u

private lemma shines {ε : ℝ} {t q : Tray L.reg I} (a : t.Apart q)
    {v : Vane s p ((A ◇ t.reg) ◇ q.reg)} {u : C(Circle, AuxiliaryCompletion F S (A ◇ t.reg))}
    {g : C(Circle, Whole F L I A)} {f : ℂ → Whole F L I A}
    (eq : Set.EqOn f (CAT.fill g) (Metric.closedBall 0 1))
    (du : dist (up t u) g ≤ ε / 2)
    (dv : Shadows v u (ε / 2)) :
    Approximates (t := t.pair q a) v.assoc f ε := by
  intro z hz
  obtain ⟨ζ,lim⟩ := hz.converges b
  rw [lim.limUnder_eq]
  constructor
  · exact lim
  have hζ := hz.lim lim
  rw [eq hζ]
  apply (dist_triangle _ (CAT.fill (up t u) ζ) _).trans
  refine (add_le_add ?_ ((dist_fill_le hζ ..).trans du)).trans_eq (add_halves ε)
  rw [← ((table F L).w_put t).fill_map u _ (fun _ => rfl) hζ, Vane.assoc_out,
    dist_place_pair]
  exact dv hz lim

omit [Mask.Full S] in
private lemma sketch (t₀ : Tray L.reg I)
    (g : C(Circle, Whole F L I A)) (x : Whole F L I A)
    {R : ℝ} (h : ∀ z, Strip (g z) x R) {ε : ℝ} (e : 0 < ε) :
    ∃ t u y, t₀ ≤ t ∧ dist (up t u) g ≤ ε ∧
      dist ((table F L).put t y) x ≤ ε ∧ ∀ z, Strip (u z) y R := by
  let P := (table F L).port I A
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨t,⟨u,y⟩,l,d⟩ := seek_ge ((P.maps Circle).prod P) t₀ (g,x) h3
  rw [Prod.dist_eq, max_le_iff] at d
  change dist (up t u) g ≤ _ ∧ dist ((table F L).put t y) x ≤ _ at d
  let w : C(Circle, AuxiliaryCompletion F S (A ◇ t.reg)) := ⟨fun z => clip (u z) y R, by fun_prop⟩
  refine ⟨t,w,y,l,?_,d.2.trans (by linarith only [e]), fun _ => clip_strip _ _ (h 1).nonneg⟩
  refine (ContinuousMap.dist_le e.le).mpr fun z => ?_
  change dist ((table F L).put t (clip (u z) y R)) _ ≤ _
  rw [((table F L).bills_put t).lift_clip, ← (h z).clip_eq]
  apply (dist_clip_le ..).trans
  rw [dist_self, add_zero]
  exact (add_le_add ((ContinuousMap.dist_apply_le_dist z).trans d.1)
    (mul_le_mul_of_nonneg_left d.2 (by norm_num))).trans_eq (by ring)

private theorem driver [Breeze] [∀ d, Infinite (I d)] (axes : HasAxes L.Radius)
    (t₀ : Tray L.reg I) {f : ℂ → Whole F L I A}
    (h : WHolo f (Metric.closedBall 0 1)) {ε} (e : 0 < ε) :
    SidecarLaw t₀ f ε := by
  have cont : Continuous (fun z : Circle => f z) :=
    h.continuousOn.comp_continuous (by fun_prop) (fun z => by simp [Metric.mem_closedBall])
  let g := ContinuousMap.mk _ cont
  have eq := h.eq_fill g (fun _ => rfl)
  constructor
  · obtain ⟨t,u,l,du⟩ := seek_ge (((table F L).port I A).maps Circle) t₀ g (half_pos e)
    obtain ⟨Y,v,hY,dv⟩ := (Breeze.law (L.funnel axes) u (half_pos e)).disk
    obtain ⟨q,a,rfl⟩ := L.fresh t hY
    exact ⟨t.pair q a,v.assoc,l.trans (Tray.left_le_pair a), shines a eq du dv⟩
  · intro x R hx
    obtain ⟨t,u,y,l,du,dy,k⟩ := sketch t₀ g x hx (half_pos e)
    obtain ⟨Y,v,d,hY,dv,good,⟨c,hc⟩,dd,safe⟩ :=
      (Breeze.law (L.funnel axes) u (half_pos e)).strip y k
    obtain ⟨q,a,rfl⟩ := L.fresh t hY
    refine ⟨t.pair q a,v.assoc,run assocG d,l.trans (Tray.left_le_pair a),
      shines a eq du dv, ?_, ⟨c,?_⟩, ?_, fun z hz => ?_⟩
    · rw [Hall.val_run]
      exact AmbientLattice.Valid.move (σ := .good) good _
    · have o : hallO F (A ◇ (t.pair q a).reg) =
          run assocG (hallO F ((A ◇ t.reg) ◇ q.reg)) := by
        change hallO F (A ◇ t.reg ◇ q.reg) = _
        simp only [Hall.hallO_pair]
        exact (run_assoc ..).symm
      rw [o]
      exact (LatticeAction.strip_run ..).mpr hc
    · apply (dist_triangle _ ((table F L).put t y) _).trans
      rw [dist_place_pair]
      exact (add_le_add dd dy).trans_eq (add_halves ε)
    · rw [Vane.assoc_out]
      exact (LatticeAction.strip_run ..).mpr ((safe hz).mono (by linarith only [e]))

omit [InterpolationSystem] in
public theorem Sidecar.of_prerequisites [Breeze] : Sidecar where
  sky := Breeze.sky
  law axes _ _ _ t₀ _ h _ e := driver axes t₀ h e

end OAI.NumberTheory.Transcendence.PeriodBounds.Whole
