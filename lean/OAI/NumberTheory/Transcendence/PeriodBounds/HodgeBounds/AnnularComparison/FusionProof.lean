module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Fusion
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.ConeRobustnessProof
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Stacking
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Representatives
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.WireEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.LatticeSpectra

/-!
# Two sectors, proofs

Closely uses/adapts CentroidCosts.Stack (including its strategy for recovering
the sector identity by slot arrows), Supply.SplitProof (call/metric
analog of gaps proof);
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Fusion
open OAI.NumberTheory.Transcendence.Schanuel ShiftedLattice CAT Presentation Circuit
open Supply Matrix

variable {ι : Type}

section
variable [OperatorBounds] (C : PriceSystem ι)
open scoped Kronecker

lemma emulsion : Emulsion C := by
  intro d X p S D e
  have hs : C.Fits D.bulk S.bulk := Pace.fits_of_le fun i => by
    change (Fintype.card (D i) : ℝ) ≤ Fintype.card (S i)
    rw [Fintype.card_congr (e i), Fintype.card_sum, Nat.cast_add]
    exact le_add_of_nonneg_right (by positivity)
  have h : C.Fits (d * D.bulk) (d * S.bulk) := Pace.Fits.mul (Pace.fits_of_eq rfl) hs
  refine ⟨h, ?_⟩
  let r := Scroll.origin C.mood S
  let q := (Scroll.origin C.mood D).rescale hs
  let wd : C.Width S.bulk D := Cap.fits_iff.mpr hs
  let ws : C.Width S.bulk S := cap_dim C.U S
  have ed : C.wireLat wd C.site_zero = q.lat C := by
    rw [show q.lat C = (zeroPt C D).rescale hs from Scroll.lat_rescale C _ hs,
      ← AtomicWire.origin, PriceSystem.originLat, AtomicWire.wireLat_rescale C _ wd]
  have es : C.wireLat ws C.site_zero = r.lat C := AtomicWire.origin C S
  have hd : p.Accurate C q := Scroll.accurate_gen_right _ _
    ((BoundedGenerator.wire C.mood D (fun _ => 0) C.site_zero).rescale hs)
  have hr : p.Accurate C r := Scroll.accurate_gen_right _ _ _
  intro j
  have small : ((p.prod (Scroll.origin _ D)).lat C).rescale h = (p.prod q).lat C :=
    (Scroll.lat_rescale C _ h).symm
  rw [small]
  have m := AmbientLattice.arrow_push ((p.prod r).lat C) ((X.prod D).sum (X.prod D))
    (fun i => (j i).pmat ℂ) (fun i => .pmat (j i))
  have arrow (f : ∀ i, D i → S i) (hf : ∀ i, Function.Injective (f i)) :
      (r.lat C).Arrow (q.lat C) (fun i => probe (f i)) ∧
      (q.lat C).Arrow (r.lat C) (fun i => (probe (f i))ᵀ) := by
    rw [← ed, ← es]
    constructor
    · rw [← shift_zero (C.wireLat wd C.site_zero)]
      refine AtomicWire.arrow _ _ _ _ (.of_on (.of_forall fun i => ?_))
      rw [zero_div, Real.exp_zero]
      exact C.fire.probeOn (hf i)
    · rw [← shift_zero (C.wireLat ws C.site_zero)]
      refine AtomicWire.arrow _ _ _ _ (.of_on (.of_forall fun i => ?_))
      rw [zero_div, Real.exp_zero]
      exact (C.fire.probeOn (hf i)).transpose
  obtain ⟨l, l'⟩ := arrow (fun i x => (e i).symm (.inl x))
    (fun i => (e i).symm.injective.comp Sum.inl_injective)
  obtain ⟨k, k'⟩ := arrow (fun i x => (e i).symm (.inr x))
    (fun i => (e i).symm.injective.comp Sum.inr_injective)
  have a := AmbientLattice.arrow_one (p.lat C)
  apply le_antisymm
  · apply AmbientLattice.le_sum.mpr
    refine ⟨AmbientLattice.push_arrow.mpr ((hr.arrow a l).congr (.of_forall fun i => ?_)),
      AmbientLattice.push_arrow.mpr ((hr.arrow a k).congr (.of_forall fun i => ?_))⟩
    all_goals
      rw [Equiv.mul_pmat]
      ext ⟨x,a⟩ ⟨y,b⟩
      obtain ⟨c | c, rfl⟩ := (e i).symm.surjective b <;>
        simp [kroneckerMap_apply, probe_apply, j, Equiv.prodSumDistrib, Matrix.one_apply,
          ← ite_and, and_comm]
  · apply AmbientLattice.sum_le.mpr
    refine ⟨(m.comp (hd.arrow a l')).congr (.of_forall fun i => ?_),
      (m.comp (hd.arrow a k')).congr (.of_forall fun i => ?_)⟩
    all_goals
      rw [Equiv.pmat_mul]
      ext (⟨x,a⟩|⟨x,a⟩) ⟨y,b⟩ <;>
        simp [kroneckerMap_apply, probe_apply, j, Equiv.prodSumDistrib, Matrix.one_apply,
          ← ite_and, and_comm, eq_comm]

end

open Filter _root_.Topology
open scoped unitInterval

lemma twin {X Y : Type*} [Lattice X] [Book X] [MetricSpace X]
    [Lattice Y] [Book Y] [MetricSpace Y] [Space X] [Space Y] {g : X → X → Y}
    (h : ∀ a a' b b',
      (∀ s, call (g a b) (g a' b') s = (call a a' s + call b b' s) / 2) ∧
      dist (g a b) (g a' b') ^ 2 = (dist a a' ^ 2 + dist b b' ^ 2) / 2) :
    TwinLaw g := by
  refine ⟨fun _ _ _ _ => (h ..).1, fun _ _ _ _ => (h ..).2, ?_⟩
  intro o p a b a' b'
  have step (a b : X) (t : I) :
      chord (g o p) (g a b) t = g (chord o a t) (chord p b t) := by
    have := t.2.1
    have hp := sub_nonneg.mpr t.2.2
    symm
    apply eq_chord <;> apply le_of_sq_le_sq _ (by positivity)
    all_goals
      rw [mul_pow, (h ..).2, (h ..).2]
      simp
      exact le_of_eq (by ring)
  have := time_neBot
  refine tendsto_nhds_unique ((limit_tangent ..).pow 2)
    ((((limit_tangent o a a').pow 2).add ((limit_tangent p b b').pow 2)).div_const 2
      |>.congr (fun t => ?_))
  rw [step, step, div_pow, div_pow, div_pow, (h ..).2]
  ring

lemma localPair [OperatorBounds] (C : PriceSystem ι) (k : Kind) (X : Safe C.mood)
    (a a' b b' : Zone k C X) :
    (∀ s, call (a.plus b) (a'.plus b') s = (call a a' s + call b b' s) / 2) ∧
    dist (a.plus b) (a'.plus b') ^ 2 = (dist a a' ^ 2 + dist b b' ^ 2) / 2 := by
  constructor
  · intro s; rw [Zone.call_plus, Zone.ratio_half]; ring
  · rw [Zone.dist_sq_plus, Zone.ratio_half]; ring

open Whole

public theorem solve : Claim := by
  intro ι hk C
  refine ⟨emulsion C, fun k X => ⟨_, Zone.val_plus, twin (localPair C k X)⟩, ?_⟩
  intro _ S L c J _ X
  let P := Whole C L J X
  let m : P × P → Whole C L J (X.sum X) := fun z => c.sum z.1 z.2
  have hc : Continuous m := c.continuous
  have both (s : ℝ) := ((port C L J X).prod (port C L J X)).induction₂
    (p := fun a b =>
      call (m a) (m b) s = (call a.1 b.1 s + call a.2 b.2 s) / 2 ∧
      dist (m a) (m b) ^ 2 = (dist a.1 b.1 ^ 2 + dist a.2 b.2 ^ 2) / 2)
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_eq (by fun_prop) (by fun_prop)))
    (by
      rintro t ⟨a,b⟩ ⟨a',b'⟩
      obtain ⟨z,hz,h⟩ := c.place t a b
      obtain ⟨z',hz',h'⟩ := c.place t a' b'
      simp only [Flight.Port.prod, Prod.map_apply, land, m, h, h',
        (bills_place C L t).call_eq, (bills_run _).call_eq,
        (iso_place C L t).dist_eq, dist_run]
      rw [← Zone.val_plus] at hz hz'
      rw [show z = a.plus b from Zone.ext hz, show z' = a'.plus b' from Zone.ext hz']
      have h₀ := localPair C _ _ a a' b b'
      exact ⟨h₀.1 s,h₀.2⟩)
  exact twin fun a a' b b' =>
    ⟨fun s => (both s (a,b) (a',b')).1, (both 0 (a,b) (a',b')).2⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Fusion
