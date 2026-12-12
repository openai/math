module

import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.GeneratorLimits
import OAI.NumberTheory.Transcendence.Shared.Rank
public import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.Edge
public import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.PriceRealization
public import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.ColumnTransfer
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.RationalMatching
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.FieldUpperBound
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.VolumeLimit
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.VolumeBounds

/-!
## Template heat: convergence and bounds

Cf. OAI.NumberTheory.Transcendence.PeriodRelations.Score.ColdLimit and Gram (arch case); also Cold-volume arguments
in Freeze. Here `heat` includes nonarchimedean, and we use the `Matches`
interface: invariance follows from sector realization by `award`.
Likewise upper transfer from any rational upper bound, using FlagTests.ArchSector
and a finite-place variant of its argument.
Proof side.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.PeriodRelations.Score OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open scoped Classical

open ExactCosts EmbeddingLaw Arith MeasureTheory Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel.Presentation
open scoped ProbabilityTheory
attribute [local instance] Arith.primes_fact

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
variable {S : Set RPlace}

open FlagTests OAI.NumberTheory.Transcendence.PadicSchanuel

variable {X : Type} [Fintype X] [Nonempty X]
variable {v : RPlace} {t : ℝ}
variable {g : Gen X} {s : g.portLayout.port → ℝ}
variable (ext : LocalWeights.NonarchimedeanPriceExtension) (hg : InMat ⊥ g.mat)
  (hs : IsScore g.portLayout.net s)

private lemma ostep (o : Wheel) (m : Here o.fire v) (h) :
    o.offset h = h + halfstep v o.t := by
  unfold halfstep
  cases o using Wheel.split with
  | arch => rw [ite_eq_left (m.arch_iff.mp rfl)]; rfl
  | frost =>
    have e := mt m.arch_iff.mpr
    rw [ite_eq_right (e (by simp)), add_zero]
    rfl

include hg

omit [Nonempty X] [Fintype X] in
lemma deposited : Rat.castHom ℂ ∘ rationalTensor g = vec g.mat := by
  funext ⟨i,j⟩
  obtain ⟨r,e⟩ := RingHom.mem_fieldRange.mp
    ((bot_le (a := (Rat.castHom ℂ).fieldRange)) (hg i j))
  change (silver (g.mat i j) : ℂ) = g.mat i j
  rw [← e, Rat.coe_castHom, silver_rat]

omit [Fintype X] in
lemma deposited_ne : rationalTensor g ≠ 0 :=
  (cast_ne (Rat.castHom ℂ)).mp (by rw [deposited hg]; exact g.vec_ne)

include hs

private lemma quote_eq (o : Wheel) (P : Warm v o.t)
    (m : Matches o.fire o.price P) {d : g.portLayout.port → ℂ}
    (hd : Laced o.fire o.t g.portLayout.net s d) :
    heatAt g s o.side P = o.fee (tray g d hd.ne) := by
  funext h
  let L := g.portLayout.scene (o.side.hub h) X
  have lace : Laced o.fire o.t L (fun i => s i.2) (fun i => d i.2) :=
    ⟨(hd.pure.map _).pull (Layout.local_snd _ _), fun i => hd.values _⟩
  have a := award P o (Rat.castHom _) (Rat.castHom _) (fun M y => m M y)
    (deposited_ne hg) (g.portLayout.score_scene hs _ _) lace
  rw [Wheel.fee, Wheel.face, dite_eq_left ‹Nonempty X›, ostep o m.here]
  rw [deposited hg, mul_comm (vec g.mat)] at a
  exact congrArg (· - _) a.symm

include ext

lemma heat_launch (side) (P : Warm v t) :
    Antitone (heatAt g s side P) ∧
    Tendsto (heatAt g s side P) atTop (𝓝 (heat g s side P)) := by
  obtain ⟨f,-,w⟩ := exists_Matches ext v
  obtain ⟨Q,m⟩ := w P
  let o : Wheel := ⟨f,t,Q,side⟩
  obtain ⟨d,hd⟩ := lace f t hs
  change Antitone (heatAt g s o.side P) ∧ Tendsto (heatAt g s o.side P) _ (𝓝 (heat g s o.side P))
  rw [heat, quote_eq hg hs o P m hd]
  exact ⟨o.fee_anti _,o.tends_fee _⟩

lemma measurable_heatAt (side) (h) :
    Measurable fun P : Warm v t => heatAt g s side P h :=
  by
    unfold heatAt
    apply Measurable.sub_const
    refine measurable_bid ext ?_ (g.portLayout.score_scene hs _ _)
    exact (cast_ne (Rat.castHom (completedAt v))).mpr (deposited_ne hg)

open OAI.NumberTheory.Transcendence.Schanuel.Spectrum in
omit ext hg hs [Nonempty X] in
private lemma volBound (x : Gen X) (f : ValuationType) (t : ℝ) (side : Side) :
    ∃ C, ∀ p : f.Price t, |Wheel.vol ⟨f,t,p,side⟩ x| ≤ C := by
  have aux (a b : ℝ) (h : |a-b| ≤ x.portLayout.foldCost) : |a| ≤ x.portLayout.foldCost + |b| :=
    (by simpa using (abs_add_le (a-b) b).trans (add_le_add h (le_refl _)))
  cases f with
  | arch =>
    let y := t * depth x.mat / Fintype.card X
    exact ⟨_, fun p => aux _ y (x.vol_near_depth ⟨t,p,side⟩)⟩
  | frost =>
    let y := t * depthₚ x.mat / Fintype.card X
    exact ⟨_, fun p => aux _ y (x.vol_near_depthₚ ⟨t,p,side⟩)⟩

theorem lantern : LocalEdge g s where
  measurable side v t :=
    measurable_of_tendsto_metrizable (f := fun (n : ℕ) P => heatAt g s side P n)
      (fun n => measurable_heatAt ext hg hs side _)
      (tendsto_pi_nhds.mpr fun P => (heat_launch ext hg hs side P).2.comp tendsto_natCast_atTop_atTop)
  bounded side v t := by
    obtain ⟨f,-,w⟩ := exists_Matches ext v
    obtain ⟨d,h⟩ := lace f t hs
    obtain ⟨C,u⟩ := volBound (tray g d h.ne) f t side
    refine ⟨C,fun P => ?_⟩
    obtain ⟨Q,m⟩ := w P
    let o : Wheel := ⟨f,t,Q,side⟩
    change |heat g s o.side P| ≤ _
    rw [heat,quote_eq hg hs o P m h]
    exact u Q
  realize o _ _ m d hp hn hd := by
    have l : Laced o.fire o.t _ s d := ⟨hp,fun j => by
      rw [← hd j, mul_div_cancel_left₀ _ o.t_pos.ne']
      exact (Real.exp_log (o.v.pos (hn j))).symm⟩
    rw [heat, quote_eq hg hs o _ m l]; rfl
  gap side _ hs' b hb v _ P := by
    apply le_of_tendsto' ((heat_launch ext hg hs side P).2.sub (heat_launch ext hg hs' side P).2)
    intro h
    rw [heatAt,heatAt, sub_sub_sub_cancel_right]
    exact bid_gap ext P ((cast_ne (Rat.castHom (completedAt v))).mpr (deposited_ne hg))
      (g.portLayout.score_scene hs _ _) (g.portLayout.score_scene hs' _ _) b (fun i => hb i.2)

omit hs hg ext in
private lemma bidArch {L : Layout Plane X} (P : Warm none t) {x : X → ℂ} {r : X → ℝ}
    (hx : x ≠ 0) (hr : IsScore L r) :
    bid P L x r = Thermal.log P L (weigh t x r) :=
  (show IsLeast {b | SectorPriceBound P L x r b} _ from
    ⟨(thermal_log_le_iff P hr hx).mp le_rfl, fun _ h => (thermal_log_le_iff P hr hx).mpr h⟩).csInf_eq

variable (D : Roof K S)

omit ext in
lemma focusing (ic : SectorLimitLaws) {e : EvaluationWindow K} (d : Scope D e) (side : Side) :
    Tendsto (fun i => heat g s side (d.sample i).2) d.U
      (𝓝 (g.coldVolume D.bench.z side s)) := by
  let T : Matrix X g.portLayout.port K := Matrix.of fun i j => rationalTensor g (i,j)
  have im (σ : K →+* ℂ) : σ ∘ vec T = vec g.mat := by
    refine Eq.trans ?_ (deposited hg)
    funext i; exact map_ratCast σ _
  have hT := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    ((Matrix.surjective_mulVec_map_iff T D.bench.incl).mp (by
      rw [show T.map D.bench.incl = g.mat from Matrix.ext
        (fun i j => congrFun (im D.bench.incl) (i,j))]
      exact g.surj))
  have k := ((ic.panorama D).volumes g.portLayout T hT (fun z => s z.2)
    ⟨0,s,hs,fun i j => (zero_add _).symm⟩ side).tracks.simultaneous d
  simp_rw [coldVol,coldHeight,price,im] at k
  rw [Gen.coldVolume, ite_eq_left ‹Nonempty X›]
  refine k.congr' (.of_forall fun i => ?_)
  unfold heat hotVol
  refine iInf_congr fun h => ?_
  have eq : (fun j => (rationalTensor g j : completedAt none)) = vec g.mat := deposited hg
  rw [hotHeight,ask,heatAt,eq, bidArch _ g.vec_ne (g.portLayout.score_scene hs _ _),
    show (d.sample i).1 ∘ vec T = vec g.mat from im _]
  rfl

omit ext hg hs in
private lemma cool {P : Warm v t} (hp : Cool D P)
    (L : Layout Plane X) (x : X → ℚ) :
    P.ρ L (Rat.castHom _ ∘ x) ≤ D.bench.z.ρ L (Rat.castHom _ ∘ x) *
      size v (Rat.castHom _ ∘ x) ^ t := by
  rw [show Rat.castHom ℂ ∘ x = D.bench.incl ∘ (fun i => (x i : K)) from
    funext fun i => (map_ratCast _ _).symm]
  exact hp _ _

omit hg hs in
private lemma bid_flat (hv : v ≠ none)
    {P : Warm v t} (hp : Cool D P)
    (L : Layout Plane X) (x : X → ℚ) (hx : x ≠ 0)
    (hn : ∀ i, ‖(x i : completedAt v)‖ ≤ 1)
    {r : X → ℝ} (hr : IsScore L r) :
    bid P L (Rat.castHom _ ∘ x) r ≤ fee D.bench.z L (Rat.castHom _ ∘ x) r := by
  have ht : 0 < t := by
    cases v
    · exact Thermal.tpos P
    · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.tpos P
  rw [bid_test ext _ ((cast_ne _).mpr hx) hr]
  intro n np q hq
  have one : size v (piece q (Rat.castHom _ ∘ x)) ≤ 1 := by
    refine (size_piece _ _ _).trans ?_
    rw [size_norm hv]
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr fun i => ?_
    rw [tpow,tpi,norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hn _)
  have ne : piece q (Rat.castHom ℂ ∘ x) ≠ 0 := by
    rwa [← piece_map, cast_ne] at hq ⊢
  refine le_trans ?_ ((fee_le_iff_sector hr ((cast_ne _).mpr hx)).mp le_rfl n np q ne)
  refine add_le_add (Real.log_le_log (P.pos _ hq) ?_) le_rfl
  have h := cool D hp (L.pow n) (piece q x)
  rw [piece_map,piece_map] at h
  exact h.trans (mul_le_of_le_one_right (D.bench.z.nonneg _ _)
    (Real.rpow_le_one (size_pos _ hq).le one ht.le))

lemma cap_flat (side) (hv : v ≠ none)
    (hn : ∀ q : ℚ, ∀ i j, g.mat i j = q → ‖(q : completedAt v)‖ ≤ 1)
    {P : Warm v t} (hp : Cool D P) (h : ℝ) :
    heatAt g s side P h ≤
      fee D.bench.z (g.portLayout.scene (side.hub h) X) (vec g.mat) (fun i => s i.2)
        - h * Real.log (Fintype.card X) := by
  rw [heatAt, halfstep, ite_eq_right hv, add_zero, ← deposited hg]
  exact sub_le_sub (bid_flat ext D hv hp _ _ (deposited_ne hg)
    (fun i => hn _ _ _ (congrFun (deposited hg) i).symm)
    (g.portLayout.score_scene hs _ _)) le_rfl

omit ext hg hs in
lemma half_room {x : ℝ} (hx : 0 < x) {d : ℝ} (hd : 0 < d) (h : x ^ 2 ≤ 2 * d) :
    Real.log x ≤ 1/2 * Real.log d + 1/2 * Real.log 2 := by
  have h' := Real.log_le_log (sq_pos_of_pos hx) h
  rw [Real.log_pow, Real.log_mul (by norm_num) hd.ne'] at h'
  push_cast at h'
  linarith only [h']

omit ext in
lemma cap_arch (side)
    (hn : eu (vec g.mat) ^ 2 ≤ 2 * Fintype.card X)
    {P : Warm none t} (hp : Cool D P) (h : ℝ) :
    heatAt g s side P h ≤
      fee D.bench.z (g.portLayout.scene (side.hub h) X) (vec g.mat) (fun i => s i.2)
        - h * Real.log (Fintype.card X) + t/2 * Real.log 2 := by
  let σ := Rat.castHom ℂ
  have cap := thermal_upper_field P D.bench.z σ σ (fun L x => cool D hp L x)
    (g.portLayout.score_scene hs (side.hub h) X) (rationalTensor g)
  rw [show σ ∘ rationalTensor g = vec g.mat from deposited hg] at cap
  rw [heatAt, show (fun j => (rationalTensor g j : completedAt none)) = vec g.mat from deposited hg,
    bidArch _ g.vec_ne (g.portLayout.score_scene hs _ _), halfstep, ite_eq_left rfl]
  linarith only [cap,mul_le_mul_of_nonneg_left (half_room (eu_pos g.vec_ne) (by positivity) hn)
    (Thermal.tpos P).le]

end OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits
