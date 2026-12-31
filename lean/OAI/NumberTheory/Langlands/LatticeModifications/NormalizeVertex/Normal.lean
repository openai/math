module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Atoll
public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralLang
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittDepth
import OAI.NumberTheory.Langlands.LatticeModifications.CompleteDepth.Complete
import OAI.NumberTheory.Langlands.LatticeModifications.CompleteDepth.Reindex
import OAI.NumberTheory.Langlands.Witt.BracketTheory

/-!
# Normalizing a marked stable vertex

Supports the convention of specifying plaques in standard markings.
Any stable lattice in the given coordinates really is taken from standard by J.

Proof: residual case by integral Lang. Reduce the full case to that: residual agreement
gives agreement through a positive depth, then apply Frobenius.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace NormalizeVertex

open _root_.OAI.NumberTheory.Langlands.Witt Wall Coset Filter _root_.Topology

-- An agreement of stable lattices even at one (positive) depth implies equality,
-- by applying Frobenius repeatedly and using separation.
private theorem escalate {n : ℕ} {E A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    {I : ℝ → Ideal R} (h : CompleteDepth I)
    (base : CompleteDepth (fun t => (I t).comap (algebraMap A R)))
    {p d : ℝ} (hp : 1 < p) (hd : 0 < d) (X Y : Coset n E A R)
    (start : Close (I d) X Y)
    (step : ∀ t, Close (I t) X Y → Close (I (p*t)) X Y) : X = Y := by
  obtain ⟨x, rfl⟩ := mk_surjective X
  obtain ⟨y, rfl⟩ := mk_surjective Y
  let s (m : ℕ) := p^m*d
  have pos : 0 < s 0 := by simpa [s] using hd
  have mono : Monotone s := fun _ _ le =>
    mul_le_mul_of_nonneg_right (pow_right_mono₀ hp.le le) hd.le
  have top (t) : ∃ m, t ≤ s m :=
    (pow_unbounded_of_one_lt (t/d) hp).imp fun _ h => (div_le_iff₀ hd).mp h.le
  have close (m) : Close (I (s m)) (mk A x) (mk A y) := by
    induction m with
    | zero => simpa [s] using start
    | succ m ih =>
      rw [show s (m+1) = p * s m by simp [s, pow_succ', mul_assoc]]
      exact step _ ih
  -- Now use completeness to choose one integral change matching x to y.
  choose b hb using fun m => close_mk.mp (close m)
  obtain ⟨a, ha⟩ := base.complete_gauge s mono pos top b fun m => by
    have j := ((hb (m+1)).mono (h.anti (mono (Nat.le_succ m)))).trans (hb m).symm
    apply (Gauge.congr_map _).mp
    rw [Gauge.Congr, map_mul, map_mul] at j
    exact mul_left_cancel j
  refine mk_eq_mk.mpr ⟨a, h.sep_gauge (fun t _ => ?_)⟩
  obtain ⟨m, hm⟩ := top t
  exact ((Gauge.Congr.mul (.refl ..) ((Gauge.congr_map _).mpr (ha m))).trans
    (hb m)).mono (h.anti hm)

variable {G : Ground}

local notation "W" => WittVector G.p G.k
local notation "L" => Laurent G.p G.k

variable (G) in
/-- When the residual lattice, represented by x, is stable, there is a marking
change taking standard to that lattice. -/
theorem residual [IntegralLang G.p G.n G.E] (x : Gauge G.n G.E L)
    (stable : mk W (Gauge.F G.σ x) = mk W x) :
    ∃ j : G.J, mk W x = mk W (J.gauge j) := by
  obtain ⟨b, hb⟩ := mk_eq_mk.mp stable
  change _ * Gauge.laurent b = _ at hb
  obtain ⟨u, hu⟩ := IntegralLang.gauge G.σ b
  let v := Gauge.laurent u
  have hv : Gauge.F G.σ v * Gauge.laurent b = v := by
    rw [← Gauge.laurent_shiftMap_pfrob, ← map_mul, ← hu]
  have fixed : Gauge.F G.σ (x * v⁻¹) = x * v⁻¹ :=
    calc
      _ = Gauge.F G.σ x * (Gauge.F G.σ v)⁻¹ := by rw [map_mul, map_inv]
      _ = (Gauge.F G.σ x * Gauge.laurent b) * (Gauge.F G.σ v * Gauge.laurent b)⁻¹ := by
        rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
      _ = _ := by rw [hb, hv]
  refine ⟨J.mk _ fixed, mk_eq_mk.mpr ⟨u⁻¹, ?_⟩⟩
  rw [map_inv]
  rfl

variable (F : FieldOver G)

private theorem base :
    CompleteDepth (fun t => (Tags.depth G.p F.K t).comap
      (algebraMap (WittVector G.p (unitBall F.K)) _)) := by
  have h : CompleteDepth (bracket G.p F.K) :=
    .of_real (fun _ _ => bracket_anti) (fun _ => bracket_sep)
      (fun x h => bracket_complete x (fun le => h _ _ le))
  simp only [Tags.comap_depth]
  exact h.scale (Real.log_pos (Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out)))

local notation "φ" => Gauge.shiftMap G.σ Frame.frob.toRingHom

open AG in
private theorem descends (x : Gauge G.n G.E F.Frame)
    (stable : mk F.W (φ x) = mk F.W x) :
    mk W (Gauge.F G.σ (Gauge.map F.residueFrame x)) =
      mk W (Gauge.map F.residueFrame x) := by
  have square (a : F.W) : F.residueFrame (algebraMap _ _ a) =
      algebraMap W L (WittVector.map F.residue.toRingHom a) := by
    rw [Frame.algebraMap_eq, F.residueFrame_of, Laurent.map_of]
  have eq := congrArg (Coset.map (WittVector.map _) _ square) stable
  rw [Coset.map_mk, Coset.map_mk] at eq
  have fr (v) : F.residueFrame (Frame.frob v) = Laurent.frob (F.residueFrame v) := by
    simp only [FieldOver.residueFrame, RingHom.comp_apply, Frame.red_frob]
    let r := F.resEquiv.symm.toRingHom
    have e : r.comp (pfrob _ G.p) = (pfrob _ G.p).comp r :=
      RingHom.ext fun _ => map_pow r _ _
    exact DFunLike.congr_fun ((Laurent.map_comp ..).symm.trans
      ((congrArg Laurent.map e).trans (Laurent.map_comp ..))) _
  have ef : Gauge.map F.residueFrame (φ x) = Gauge.F G.σ (Gauge.map F.residueFrame x) := by
    funext
    exact Units.ext (Matrix.ext fun _ _ => fr _)
  rwa [← ef]

private theorem descends_mark (j) :
    Gauge.map F.residueFrame (F.gauge j) = J.gauge j := by
  rw [F.residueFrame_gauge]
  change G.ratMap (CategoryTheory.CategoryStruct.id G.home) _ = _
  rw [Ground.ratMap_id]

set_option backward.isDefEq.respectTransparency.types false in
/-- When the lattice represented by x is stable, there is a marking
change taking standard to that lattice. -/
theorem full [IntegralLang G.p G.n G.E] (x : Gauge G.n G.E F.Frame)
    (stable : mk F.W (φ x) = mk F.W x) :
    ∃ j : G.J, mk F.W x = mk F.W (F.gauge j) := by
  obtain ⟨j, hj⟩ := residual G _ (descends F x stable)
  refine ⟨j, ?_⟩
  obtain ⟨b, hb⟩ := mk_eq_mk.mp hj.symm
  have close := (F.beached ((F.gauge j)⁻¹ * x)).mpr (by
    rw [map_mul, map_inv, descends_mark, ← hb, inv_mul_cancel_left]
    exact ⟨b, rfl⟩)
  have pos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := eventually_mem_nhdsWithin
  obtain ⟨d, hd, start⟩ := (pos.and close).exists
  have hp : 1 < (G.p : ℝ) := Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out)
  apply escalate Tags.completeDepth_depth (base F) hp hd
  · simpa only [smul_mk, mul_inv_cancel_left, mul_one] using
      start.smul (.refl _ (F.gauge j))
  intro t through
  have step := through.shiftMap G.σ Witt.frob.toRingHom Frame.frob.toRingHom
    Frame.frob_algebraMap
    (K := Tags.depth _ _ (G.p*t)) (fun _ h => Tags.frob_mem_depth.mpr h)
  rwa [shiftMap_mk, shiftMap_mk, F.gauge_fixed, stable] at step

end NormalizeVertex
end OAI.NumberTheory.Langlands.LatticeModifications
