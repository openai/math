module

public import OAI.NumberTheory.Langlands.LatticeModifications.Synch
import OAI.NumberTheory.Langlands.Witt.Frame.FrameLocal
import OAI.NumberTheory.Langlands.WittVector.LocalRing

/-!
# Detecting reduction by any positive agreement time

For framed lattices, equal reductions are equivalent to agreement
through some positive depth. We need not have positive agreement of
the chosen frames themselves, as the integral change of basis can
involve infinitely many Witt digits.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt Matrix Filter Topology

variable {n p : ℕ} {E : Type} [Fact p.Prime]
  {K : Type} [NormedField K] [IsUltrametricDist K] [CharP K p] [PerfectRing K p]

local notation "W" => WittVector p (unitBall K)
local notation "L" => Frame p K
local notation "R" => WittVector p (resField K)
local notation "φ" => WittVector.map (p := p) (unitBall.residue K)

private lemma small {z : L} (a : R) (h : Laurent.of a = Frame.red p K z) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ b : W, z - algebraMap _ _ b ∈ Tags.depth p K d ∧ φ b = a := by
  obtain ⟨s,hs,b,hb⟩ := (Frame.integral_small_iff z).mpr ⟨_,h⟩
  have e := Frame.red_eq_zero hs hb
  rw [map_sub, sub_eq_zero, red_algebraMap_witt, ← h] at e
  have hp : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr
    (Nat.Prime.one_lt Fact.out))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (mul_pos hs hp))] with d hd
  exact ⟨_,Frame.ideal_anti ((div_le_iff₀ hp).mpr hd) hb,Laurent.of_injective e.symm⟩


omit [PerfectRing K p] in
private lemma localHom : IsLocalHom φ := by
  constructor
  intro z h
  rw [WittVector.isUnit_iff_coeff_zero] at h ⊢
  simp at h
  rw [unitBall.isUnit_iff]
  refine le_antisymm (z.coeff 0).2 (le_of_not_gt fun e => ?_)
  exact h ((unitBall.residue_eq_zero ..).mpr e)

private lemma lift [Finite E] (x : Gauge n E L) (a : Gauge n E R)
    (h : Gauge.map Laurent.of a = Gauge.map (Frame.red p K) x) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ b : Gauge n E W,
      Gauge.Congr (Tags.depth p K d) x (Gauge.map (algebraMap W L) b) := by
  have : IsLocalHom φ := localHom
  filter_upwards [eventually_all.2 fun e => eventually_all.2 fun i => eventually_all.2 fun j =>
    small (z := (x e).val i j) ((a e).val i j) (congrArg (fun g => (g e).val i j) h)] with d hd
  choose b hb he using hd
  let m (e) := Matrix.of (b e)
  have unit (e) : IsUnit (m e) := by
    apply Matrix.isUnit_iff_isUnit_det _ |>.mpr
    apply isUnit_of_map_unit φ
    rw [RingHom.map_det, show (φ).mapMatrix (m e) = (a e).val from Matrix.ext (he e),
        ← Matrix.isUnit_iff_isUnit_det]
    exact (a e).isUnit
  exact ⟨fun e => (unit e).unit, Gauge.congr_iff.mpr hb⟩


namespace Coset

variable [Finite E]

lemma eventually_close_of_red {x y : Coset n E W L} (h : x.red = y.red) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, Close (A := W) (Tags.depth p K d) x y := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  obtain ⟨a,e⟩ := mk_eq_mk.mp h
  have he : Gauge.map Laurent.of a = Gauge.map (Frame.red p K) (x⁻¹ * y) := by
    rw [map_mul, map_inv, ← e, inv_mul_cancel_left]
  filter_upwards [_root_.OAI.NumberTheory.Langlands.LatticeModifications.lift _ _ he] with d hd
  obtain ⟨b,hb⟩ := hd
  refine close_mk.mpr ⟨b, ?_⟩
  exact (mul_inv_cancel_left x y) ▸ (Gauge.Congr.refl ..).mul hb.symm

lemma close_depth_iff {x y : Coset n E W L} :
    (∃ d > (0 : ℝ), Close (A := W) (Tags.depth p K d) x y) ↔ x.red = y.red :=
  ⟨fun ⟨_,e,h⟩ => h.red e, fun h =>
    (eventually_mem_nhdsWithin.and (eventually_close_of_red h)).exists⟩

end Coset

end OAI.NumberTheory.Langlands.LatticeModifications

