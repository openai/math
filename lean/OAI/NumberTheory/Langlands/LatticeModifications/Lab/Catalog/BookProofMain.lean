module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
public import OAI.NumberTheory.Langlands.Price.InitialAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.Bid
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.Prices
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.Continuous
import OAI.NumberTheory.Langlands.Euler.Limit
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.Price.Regular
import Mathlib.Algebra.Polynomial.Roots

/-!
# Book Euler estimate

For a fare field on the tube, we need polynomiality of bounded degree
and the initial derivative inequality. This is a closed condition,
preserved under routes and scaling.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog

open Langlands
open _root_.Filter Topology

variable {ι κ : Type} {L : Lab ι} {M : Lab κ} {d : ℕ}

private structure Stamp (L : Lab ι) (d : ℕ) (f : (ι → ℂ) → Fare)
    (p : MvPolynomial ι ℂ) : Prop where
  deg : p.totalDegree ≤ d
  charge (z) : z ∈ L.tube → (f z).Z = MvPolynomial.eval (-z) p
  initial {z} : z ∈ L.tube → ∀ {y}, L.NN y → L.Le y (im z) →
    ‖2 * (Euler.line (-z) (-rc y) p).coeff 1 + Complex.I * d * (f z).Z‖ ≤ d * (f z).m

private def Stamped (L : Lab ι) (d : ℕ) (f : (ι → ℂ) → Fare) : Prop :=
  ∃ p, Stamp L d f p

private theorem determining (L : Lab ι) : Euler.Determining {z | -z ∈ L.tube} :=
  Euler.determining_nhds ((L.open_tube.preimage continuous_neg).mem_nhds
    (show - -L.base ∈ L.tube by rw [neg_neg]; exact L.base_mem))

variable {f : (ι → ℂ) → Fare}

private theorem Stamped.choice (h : Stamped L d f) :
    Stamp L d f (Classical.epsilon fun p =>
      ∀ z ∈ L.tube, (f z).Z = MvPolynomial.eval (-z) p) := by
  obtain ⟨p, hp⟩ := h
  let pred (p : MvPolynomial ι ℂ) := ∀ z ∈ L.tube, (f z).Z = MvPolynomial.eval (-z) p
  have k := Classical.epsilon_spec (show ∃ p, pred p from ⟨p,hp.charge⟩)
  have e : Classical.epsilon pred = p :=
    (determining L).ext fun z hz => by simpa using (k (-z) hz).symm.trans (hp.charge _ hz)
  exact e.symm ▸ hp

open scoped Langlands.Euler.CoeffNorm in
private theorem stamped_lim [Finite ι] {I : Type} {l : Filter I} [l.NeBot]
    {g : I → (ι → ℂ) → Fare} (t : ∀ z ∈ L.tube, Tendsto (fun i => g i z) l (𝓝 (f z)))
    (h : ∀ᶠ i in l, Stamped L d (g i)) : Stamped L d f := by
  let P i := Classical.epsilon (Stamp L d (g i))
  have hp : ∀ᶠ i in l, Stamp L d (g i) (P i) := h.mono fun _ => Classical.epsilon_spec
  have deg := hp.mono fun _ e => e.deg
  have ch (z) (hz : z ∈ L.tube) :
      Tendsto (fun i => MvPolynomial.eval (-z) (P i)) l (𝓝 (f z).Z) :=
    (t z hz).fare_Z.congr' (hp.mono fun _ e => e.charge z hz)
  obtain ⟨p, lim⟩ := (determining L).has_limit deg (fun z hz =>
    ⟨(f (-z)).Z, by simpa using ch (-z) hz⟩)
  refine ⟨p, Euler.totalDegree_limit deg lim, fun z hz => tendsto_nhds_unique (ch z hz)
    (Euler.tendsto_eval deg lim tendsto_const_nhds), ?_⟩
  intro z hz y hy b
  let S := (Polynomial.lcoeff ℂ 1).comp (Euler.line (-z) (-rc y)).toLinearMap
  have ts : Tendsto (fun i => S (P i)) l (𝓝 (S p)) :=
    Euler.tendsto_linear_degree deg lim (fun _ => tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto
    ((ts.const_mul _).add ((t z hz).fare_Z.const_mul _)).norm
    ((t z hz).fare_m.const_mul _) (hp.mono fun _ e => e.initial hz hy b)

private theorem Stamped.scale (h : Stamped L d f) {r : ℝ} (hr : 0 ≤ r) :
    Stamped L d (fun z => r • f z) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨(r : ℂ) • p, (MvPolynomial.totalDegree_smul_le ..).trans hp.deg, ?_, ?_⟩
  · intro z hz
    rw [Fare.smul_Z, hp.charge z hz, ← MvPolynomial.aeval_eq_eval, map_smul]
    rfl
  · intro z hz y hy b
    rw [Fare.smul_Z, Fare.smul_m, map_smul, Polynomial.coeff_smul, smul_eq_mul,
      Complex.real_smul, mul_left_comm (2:ℂ), mul_left_comm (_ * (d:ℂ)),
      ← mul_add, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr, mul_left_comm (d:ℝ)]
    exact mul_le_mul_of_nonneg_left (hp.initial hz hy b) hr

private theorem Stamped.pull [Finite κ] (h : Stamped L d f) {r : Route κ ι}
    (hr : r.Enters M L) :
    Stamped M d (fun z => f (r z)) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨Euler.pull (-r 0) r.lin p, (Euler.totalDegree_pull_le ..).trans hp.deg, ?_, ?_⟩
  · intro z hz
    rw [hp.charge _ (hr.maps hz), Euler.eval_pull, map_neg, r.formula z, neg_add]
  · intro z hz y hy b
    have le := (hr.toSafe.le b).trans (hr.toSafe.le_im z)
    have e : Euler.line (-z) (-rc y) (Euler.pull (-r 0) r.lin p) =
        Euler.line (-r z) (-rc (r.vec y)) p := by
      apply Polynomial.funext
      intro x
      rw [Euler.eval_line, Euler.eval_line, Euler.eval_pull, map_add, map_smul,
        map_neg, map_neg, r.real, r.formula z, neg_add, add_assoc]
    rw [e]
    exact hp.initial (hr.maps hz) (hr.nn hy) le

private theorem stamp_safe [Finite ι] {C : TriCat.{0}} {A : M.Chart C}
    (h : A.Bench d) {r : Route ι κ} (hr : r.Safe L M) (X : C) :
    Stamped L d (fun z => A.fare (r z) X) := by
  let f w := (A.price w).fare X
  have hf : Stamped M d f :=
    ⟨A.χ X, h.degree X, fun _ hz => h.charge hz X, fun hz _ hy b => h.initial hz hy b X⟩
  let p (t : ℝ) := (Route.shift (t • M.base)).comp r
  refine stamped_lim (l := 𝓝[>] (0:ℝ)) (g := fun t z => f (p t z)) (fun z hz => ?_) ?_
  · have k := hr.maps_closed (L.tube_subset_ctube hz)
    exact (h.tendsto_fare k X).comp (tendsto_lift k M.base_mem)
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    refine hf.pull (Route.Enters.of_maps fun z hz => ?_)
    rw [show p t z = r z + t • M.base from rfl, add_comm]
    apply add_mem_tube _ (hr.maps_closed (L.tube_subset_ctube hz))
    rw [mem_tube, map_smul]
    exact (mem_tube.mp M.base_mem).smul ht

variable [Price.InitialAPI]

private theorem Issued.bench {I : Type} {U : UFrame I} {B : Catalog U L} {P : Press B.C}
    (h : B.Issued d P) : (B.print P).P.Bench d := by
  have := h.printed.stock.finite
  have s (X) : Stamp L d (fun z => (B.bookPrice P z).fare X) ((B.print P).P.χ X) := by
    apply Stamped.choice
    obtain ⟨x, ⟨e⟩⟩ := h.valid.exists_rep X
    apply stamped_lim (l := U.f) (g := fun i z => B.bid z i (x.1 i))
    · intro z hz
      rw [← Price.fare_iso _ e]
      exact h.tendsto_bid_price hz x
    · filter_upwards [h.printed.stock.lot] with i l
      exact (stamp_safe l.bench l.safe (x.1 i)).scale l.pos.le
  exact {
    regular := fun hz => (h.complete hz).regular
    cont := h.continuousOn
    degree := fun X => (s X).deg
    charge := fun hz X => (s X).charge _ hz
    initial := fun hz _ hy b X => (s X).initial hz hy b
    rise := fun hz _ hy X => h.rise hz hy X
    delta := fun hz _ hy _ ht X => h.delta hz hy ht X }

public theorem bookLawProof [BUP.Law] : BookLaw where
  success h := h.issued.success h.issued.bench

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog
