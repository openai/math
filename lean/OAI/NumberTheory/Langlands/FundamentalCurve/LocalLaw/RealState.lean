module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RealField
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RealField.RealFieldBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RealExperiment.OrbitKernel.OrbitLaw
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RealGeometry

/-!
# The unit-price state model gives all real prices
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology _root_.MeasureTheory
open scoped ENNReal Pointwise

section
variable {D : Type} [Group D] [MetricSpace D] [MeasurableSpace D] [Setup D]
  [BallGeometry D] [AtInfinity D]

namespace RealExperiment.OrbitKernel

variable {E : RealExperiment D} {G : Type} [Group G] [TopologicalSpace G]
variable (O : E.OrbitKernel G)
variable {I J K : Type} [Finite I] [Finite J] [Finite K]

lemma joint : Continuous (fun p : G × G × D => O.k p.1 p.2.1 p.2.2) := by
  have trial (x y) : ∃ u : (E.trial (Fin 2)).space, O.k x y = E.fare u 0 1 := by
    obtain ⟨u,h⟩ := O.exact_kernel.to_trial ![x,y]
    exact ⟨u,h 0 1⟩
  choose u h using trial
  let v (p : G × G × D) := u p.1 p.2.1
  refine continuous_iff_continuousAt.mpr (fun (x,y,z) =>
    (tendsto_iff_ultrafilter ..).mpr (fun L s => ?_))
  obtain ⟨w,t⟩ := ultra_exists L v
  have e : O.k x y z = E.fare w 0 1 z :=
    tendsto_nhds_unique_of_eventuallyEq
      (((continuous_pi_iff.mp O.continuous z).tendsto (x,y)).comp
        (((continuous_fst.prodMk continuous_snd.fst).tendsto (x,y,z)).mono_left s))
      (((E.fare_at 0 1 z).tendsto _).comp t)
      (.of_forall (fun p => congrFun (h ..) z))
  have l := (((E.fare_cont 0 1).tendsto (w,z)).comp
    (t.prodMk_nhds ((continuous_snd.snd.tendsto (x,y,z)).mono_left s)))
  rw [← e] at l
  exact l.congr (fun p => (congrFun (h ..) _).symm)

lemma lower (x y t) : |1 - radial t| ≤ O.k x y t := by
  obtain ⟨u,h⟩ := O.exact_kernel.to_trial ![x,y]
  rw [show O.k x y = _ from h 0 1]
  have c : Continuous (E.fare u 0 1) :=
    (E.fare_cont 0 1).comp (continuous_const.prodMk continuous_id)
  refine closure_minimal (s:=off) ?_
    (isClosed_le (continuous_const.sub continuous_radial).abs c) (dense_off t)
  intro a ha
  change |1 - radial a| ≤ E.fare u 0 1 a
  apply abs_sub_le_iff.mpr
  have b := E.fare_nonneg u 0 1 a
  have p := (radial_pos a).le
  constructor
  · rw [sub_le_iff_le_add, ← ENNReal.ofReal_le_ofReal_iff (add_nonneg b p),
      ENNReal.ofReal_add b p, E.ofReal_fare,fee, (E.rt u).eq_raw _ _ ha,
      ENNReal.ofReal_one]
    exact (E.rt u).lower 0 1 ha
  · rw [sub_le_iff_le_add, ← ENNReal.ofReal_le_ofReal_iff (add_nonneg b zero_le_one),
      ENNReal.ofReal_add b zero_le_one, E.ofReal_fare,fee, (E.rt u).eq_raw _ _ ha,
      ENNReal.ofReal_one]
    exact (E.rt u).lower' 0 1 ha

def field : RealField D G where
  n := ballDim D
  pos := BallGeometry.pos
  cost := O.k
  continuous := O.joint
  upper x y t := (O.exact_kernel.bound x y t).2
  lower := O.lower
  reversal x y t := by
    obtain ⟨u,h⟩ := O.exact_kernel.to_trial ![x,y]
    rw [show O.k x y = _ from h 0 1,show O.k y x = _ from h 1 0]
    exact E.fare_rev ..
  triangle x y z t s := by
    obtain ⟨u,h⟩ := O.exact_kernel.to_trial ![x,y,z]
    rw [show O.k x y = _ from h 0 1,show O.k y z = _ from h 1 2,
      show O.k x z = _ from h 0 2]
    exact E.fare_tri ..
  zero := O.k_self
  gauge := O.gauge
  recover := O.recover
  faithful := O.faithful

lemma measure {x y} (v : (E.trial I).space) {i j} (e : O.k x y = E.fare v i j) :
    O.field.kernel.S 1 1 x y = (E.trial I).S i j v := by
  dsimp [RealField.kernel]
  rw [allowed_one]
  conv => rhs; rw [(E.rt v).densityE i j]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem isOpen_off.measurableSet] with t ht
  simp only [RealField.density,RealField.tap,RealField.offset,sub_self,shift_zero,one_mul]
  have p := O.field.cost_pos x y ht
  rw [ENNReal.ofReal_inv_of_pos (pow_pos p _),ENNReal.ofReal_pow p.le]
  rw [show O.field.cost x y = _ from e,E.ofReal_fare]
  rfl

lemma diagonal (x) : O.field.kernel.S 1 1 x x = lam.restrict off := by
  obtain ⟨v,h⟩ := O.exact_kernel.to_trial (fun _ : Unit => x)
  exact (O.measure v (h () ())).trans ((E.rt v).diag ())

variable [CompactSpace G] [T2Space G] [IsTopologicalGroup G]

attribute [local irreducible] Kernel.score

lemma calls (z : I → ℝ) (hz : ∀ i, 0 < z i) :
    SameCalls (Haar (I → G)) (E.atPrice z).mean
      (O.field.kernel.read (z:=z)) (E.atPrice z).read := by
  let p i := Real.log (z i)
  let a i := shift D (p i)
  have e (i) : 1 * scale (a i) = 1 * z i := by simp [a,scale,p,Real.exp_log (hz i)]
  have cf (l : Probe D z) : Continuous (O.field.kernel.read l) := by
    refine continuous_iff_continuousAt.mpr (fun x => ?_)
    have c : Continuous (fun y : I → G => ((z l.i,z l.j),y l.i,y l.j)) := by fun_prop
    exact (O.field.continuous_score (hz l.i) (hz l.j) l.test.toTestOn (x l.i) (x l.j)).tendsto.comp (c.tendsto x)
  let g (l : Probe D z) :=
    (E.trial I).score l.i l.j (liftTest (a l.i) (a l.j) l.f)
  have match' (x : I → G) (u : (E.trial I).space)
      (h : ∀ i j, O.k (x i) (x j) = E.fare u i j)
      (l : Probe D z) : O.field.kernel.read l x = g l u := by
    unfold Kernel.read
    rw [← one_mul (O.field.kernel.score ..), ← O.field.lift (hz _) (hz _) zero_lt_one
      (p l.i) (p l.j) (e _) (e _) l.test.toTestOn]
    rw [Kernel.score,O.measure u (h ..)]
    rfl
  intro _ _ b c
  calc
    _ = (E.trial I).mean.expect (fun u => max (c - ∑ i, g (b i) u) 0) :=
      O.orbit_test ((continuous_const.sub (continuous_finsetSum _ (fun i _ => cf (b i)))).max
        continuous_const) (fun x u h => congrArg (fun r => max (c - r) 0)
          (Finset.sum_congr rfl (fun i _ => match' x u h (b i))))
    _ = _ := by simpa only [one_mul] using
      (E.ordinary.transform z _ hz 1 zero_lt_one a e b c).symm

lemma presents : O.field.kernel.Presents E.toExperiments where
  loc := O.field.loc
  gauge hp hq a x y := (O.field.eq_iff hp hq ..).mpr (O.gauge a x y)
  scale hp hq hc _ hf := O.field.scale_score hp hq hc hf.toTestOn
  continuous hp hq _ hf := O.field.continuous_score hp hq hf.toTestOn
  calls := O.calls
  recovery := O.field.recovery subset_rfl nonempty_Ioi
  faithful a h := O.faithful a fun x => (O.field.alias_iff ..).mp (h x)

end RealExperiment.OrbitKernel

end

public theorem real_state :
    ∀ (D : Type) [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D] [AtInfinity D]
      (E : Experiments D), E.Ordinary → E.Contact → RealState E := by
  apply ballReduction (fun D _ _ _ _ _ => ∀ E : Experiments D,
    E.Ordinary → E.Contact → RealState E)
  intro D _ _ _ _ _ _ dim E h c
  obtain ⟨C,⟨O⟩⟩ := (RealExperiment.mk E h c).exists_orbit_kernel
  exact ⟨C,O.field,dim,O.presents,O.diagonal⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
