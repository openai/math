module

public import OAI.NumberTheory.Langlands.Probe.PricingAPI
public import OAI.NumberTheory.Langlands.DG.DMap.DMapDiag
public import OAI.NumberTheory.Langlands.Price.MapBounded
import OAI.NumberTheory.Langlands.Probe.Funding
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.PriceSector
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.Price.Complete

/-!
# Recovering boundedness of an incoming functor

It's enough to ascertain boundedness after evaluation on any neighborhood
of corners of the probe. No uniformity in that neighborhood is required.
The finite recovering set of a gauge allows us to work directly with a fixed
finite family, hence also a fixed phase band and mass factor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory DG Topology

variable {ι : Type} [Fintype ι] {d : ι → ℕ}

lemma Funded.bounded_near
    {C D A : TriCat.{0}} {P : Price C} {V : Price D} {Q : Price A}
    {Γ : (ι → ℚ) → D ⥤ A} {B : Gauge ι}
    {z : ι → ℂ} (h : Funded d B Γ Q V z)
    {F : C ⥤ D} (y : ι → ℚ)
    (near : ∀ᶠ x in 𝓝 y, P.MapBounded Q (F ⋙ Γ x)) :
    P.MapBounded V F := by
  obtain ⟨r, hr, t⟩ := Metric.eventually_nhds_iff.mp near
  let s := B.tests z (real y) r 1
  have bound (x : s) := t (h.dist_tests y hr one_pos x.property)
  constructor
  · choose loss sends using fun x => (bound x).phase
    obtain ⟨L, top⟩ := (Set.finite_range loss).bddAbove
    have small (x : s) : loss x ≤ L := top (Set.mem_range_self x)
    have send (x) := (sends x).mono (small x)
    let l := left d z (real y) + 1
    let u := right d z (real y) + 1
    let e := L + max l u
    refine ⟨e, ⟨?_, ?_⟩⟩
    · intro p X ge q lt
      have lt' : q + l < p - L := by
        change q < p - (L + max l u) at lt
        linarith [le_max_left l u]
      have tail := h.recover_lower (real y) hr one_pos (F.obj X) (q + l) le_rfl
        fun x hx => (Q.mass_of_isZero (Q.lower_zero ((send ⟨x, hx⟩).ge ge lt'))).le
      rw [show q + l - (left d z (real y) + 1) = q from add_sub_cancel_right _ _, mul_zero] at tail
      exact (V.cut q _).high_iff.mpr (V.mass_eq_zero_iff.mp
        (le_antisymm tail (V.mass_nonneg _)))
    · intro p X low
      have tail := h.recover_upper (real y) hr one_pos (F.obj X) (p + L) le_rfl
        fun x hx => (Q.mass_of_isZero (Q.upper_zero ((send ⟨x, hx⟩).low low))).le
      rw [mul_zero] at tail
      refine V.low_mono ((V.cut (p + L + u) _).low_iff.mpr (V.mass_eq_zero_iff.mp
        (le_antisymm tail (V.mass_nonneg _)))) ?_
      exact (add_assoc p L u).le.trans (by dsimp [e]; gcongr; exact le_max_right ..)
  · choose cost m using fun x => (bound x).mass
    obtain ⟨L, top⟩ := (Set.finite_range cost).bddAbove
    let g := B.recover z (real y) r 1
    refine ⟨g * max L 0, fun X => ?_⟩
    rw [mul_assoc]
    refine h.recover _ hr one_pos _ (mul_nonneg (le_max_right L 0) (P.mass_nonneg _))
      fun x hx => (m ⟨x, hx⟩ X).trans (mul_le_mul_of_nonneg_right
        ((top (Set.mem_range_self _)).trans (le_max_left L 0)) (P.mass_nonneg _))

variable [PricingAPI] [FundingAPI]
    {C A : DGCat.{0}} [Stable C] [Stable A]
    {P : Price C.triCat} (Q : {p : Price A.triCat // p.Complete})

lemma bounded_of_vert {z : ι → ℂ} (hz : z ∈ upper)
    {f : C ⟶ cat ℚ d A} (y : ι → ℚ)
    (near : ∀ᶠ x in 𝓝 y,
      P.MapBounded Q.val (f ≫ (vert A (corner d x)).arr).h) :
    P.MapBounded (price d Q z) f.h := by
  refine (funded d Q hz).bounded_near y (near.mono fun x hx => ?_)
  let e := vert A (corner d x)
  exact hx.of_iso (DMap.hComp f e.arr ≪≫ Functor.isoWhiskerLeft f.h e.hArr)

omit [FundingAPI] in
lemma bounded_vert {z : ι → ℂ} (hz : z ∈ upper) (x : ι → ℚ) :
    (price d Q z).MapBounded Q.val (vert A (corner d x)).arr.h := by
  have h := model d Q
  suffices (price d Q z).MapBounded Q.val (tests ℚ d A x) from
    this.of_iso (vert A (corner d x)).hArr.symm
  refine ⟨⟨max (right d z (real x)) (left d z (real x)), ?_, ?_⟩,
    (h.eval_mass hz x).imp (fun _ => And.right)⟩
  · intro p X hp q lt
    exact h.eval_ge hz x hp (lt.trans_le (sub_le_sub_left (le_max_left ..) p))
  · intro p X hp
    exact Q.val.low_mono (h.eval_low hz x hp) (by gcongr; exact le_max_right ..)

end OAI.NumberTheory.Langlands.Probe
