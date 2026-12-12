module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Seam
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Hull
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.BandReadings
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.PhaseDistance
import all OAI.NumberTheory.Transcendence.Schanuel.Microstates.Convexity
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Independence

-- Reuse private PeriodRelations lemma instead of duplicating W/convexity argument

/-!
# Reynolds comparison for readings on growing bands

To compare the full and split translations at a cut, reindex the pool
average (using the same spectator). Thus compare a reading with its
permutation under the shim relating the two translations. Low-end
shim: drift tiny, use edge bound to preserve everything above the
deepest reading digit with high probability. High-end: the coarse
part of the reading helps predict the high digit of the full difference.

Also pooling helper lemmas, including `StateSpace.PoolPass`: passing a fee
bound to the Reynolds state.

File named for a current of air.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Arena StateSpace Equiv SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT

theorem large_spool [Digit] (n : ℕ) : n ≤ Nat.card (DigitRing n) := by
  rw [Nat.card_zmod]
  exact (Nat.lt_pow_self Digit.prime.one_lt).le

open scoped Alphabet in
theorem StateSpace.PoolPass.of_prerequisites [Arena.ReynoldsFact] : StateSpace.PoolPass := by
  constructor
  intro _ A _ _ X _ _ u p x f K b h
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨δ,hδ,near⟩ : ∃ δ, 0 < δ ∧ (K:ℝ) * δ ≤ ε :=
    ⟨ε / (K+1:ℝ), by positivity, by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith⟩
  obtain ⟨n,good⟩ := approx_pool u x hδ
  let Y := DigitRing n
  obtain ⟨g,hg,hf,fees⟩ := h Y
  apply (hf _).trans
  let e := (Equiv.refl Y).prodCongr p
  let z := run e (pool u x Y)
  apply le_trans _ (add_le_add (show g z ≤ b from ?_) near)
  · rw [← sub_le_iff_le_add']
    refine (Real.sub_le_dist ..).trans ((hg.lip.dist_le_mul ..).trans
      (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg))
    simpa only [z,e,Hush.run_prod,A.run_anchor] using le_of_eq (dist_run e _ _) |>.trans
      ((dist_comm ..).trans_le (good Y (large_spool n)).le)
  · unfold z pool
    rw [isometry_av (isometry_run (X := A.S) e)]
    exact av_mem (s := {w | g w ≤ b}) (isClosed_le hg.lip.continuous continuous_const)
      (hg.convex b) fees

namespace ThermalShift
open Hush
variable [Digit] {A : Arena}

section
variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y]

/-- Shim between translations with two labels; pool is placed on the left. -/
def gap (e : X ≃ Y) (f : Z → X) : Perm (Z × X) :=
  let E := (Equiv.refl Z).prodCongr e
  (shear f).trans (E.trans ((shear (e ∘ f)).symm.trans E.symm))

omit [Digit] in
theorem gap_apply (e : X ≃ Y) (f : Z → X) (a : Z × X) :
    gap e f a = (a.1,e.symm (e (a.2 - f a.1) + e (f a.1))) := rfl

open scoped Alphabet in
theorem two_labels [A.ReynoldsLaw] [Alphabet X] [Alphabet Y] (u : ℝ) (e : X ≃ Y)
    (x : A X) {r : ℝ}
    (h : ∀ (Z : Type) [Alphabet Z] (f : Z → X), toll (A.anchor Z u ⊠ x) (gap e f) ≤ r) :
    dist (reynolds u x) (run e.symm (reynolds u (run e x))) ≤ r := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n,d⟩ := approx_pool u x (half_pos hε)
  obtain ⟨m,d'⟩ := approx_pool u (run e x) (half_pos hε)
  let Z := DigitRing (max n m)
  let E := (Equiv.refl Z).prodCongr e
  have p (x : A X) : run E (A.anchor Z u ⊠ x) = A.anchor Z u ⊠ run e x := by
    rw [run_prod, A.run_anchor]
  have core : dist (run E (pool u x Z)) (pool u (run e x) Z) ≤ r := by
    let i : (Z → X) ≃ (Z → Y) := arrowCongr (.refl _) e
    rw [pool, pool, ← av_equiv i, isometry_av (isometry_run (X := A.S) E)]
    cases nonempty_fintype (Z → X)
    refine (dist_av ..).trans (Finset.expect_le Finset.univ_nonempty fun f _ => ?_)
    rw [← p, ← dist_run (shear (i f)).symm, undo, ← dist_run E.symm, undo]
    have b := h Z f
    simp only [toll, gap, run_trans] at b
    exact b
  rw [← dist_run e, undo', ← dist_pack_left (A.anchor Z u), ← p]
  refine (dist_triangle4 _ (run E (pool u x Z)) (pool u (run e x) Z) _).trans ?_
  rw [dist_run, dist_comm (A.anchor Z u ⊠ _)]
  exact (add_le_add (add_le_add
    (d Z ((le_max_left ..).trans (large_spool _))).le core)
    (d' Z ((le_max_right ..).trans (large_spool _))).le).trans (le_of_eq (by ring))

end

variable {t : Therm}
section
variable {X Z : Type} [Alphabet X]

theorem reading_toll [Arena.Facts] (f : X → Z) (p : Perm X) :
    toll (reading A t f) p ≤ 2 * t.width * √(due f (fun a => f (p a))) := by
  rw [toll, reading, run_shift, dist_shift_shift]
  let s := NNReal.mk t.width t.width_nonneg
  have eq : (A.readRay f).flow s (A.anchor X 0) = A.read f t.width := by
    simpa using! (A.readRay f).flow_ray 0 s
  rw [← eq]
  exact flow_cost (A.run_anchor p 0) f s

theorem reading_pack {Y R : Type} [Alphabet Y] (f : X → Z) (g : Y → R) :
    reading A t f ⊠ reading A t g = reading A t (Prod.map f g) :=
  CuspComparison.reread_pack t.le f g

theorem reading_run {Y : Type} [Alphabet Y] (e : X ≃ Y) (f : X → Z) :
    run e (reading A t f) = reading A t (f ∘ e.symm) :=
  CuspComparison.run_reread t.le e f

theorem reading_hot :
    A.anchor X t.u = reading A t (@id X) :=
  (CuspComparison.reread_id t.le).symm

end

end ThermalShift

theorem DiskClosed.two {X Y : Type 1} [MetricSpace X] [Space X] [WSpace X] [MetricSpace Y]
    [Space Y] [WSpace Y] {f g : X → Y} (hf : Isometry f) (hg : Isometry g)
    (wf : WMap f) (wg : WMap g) (r : ℝ) :
    DiskClosed {x | dist (f x) (g x) ≤ r} := by
  obtain ⟨a,b,c⟩ := OAI.NumberTheory.Transcendence.Schanuel.Microstates.stable_dist hf hg wf wg r
  exact ⟨c,a,b⟩

theorem fee_two {X Y : Type 1} [MetricSpace X] [Space X] [WSpace X] [MetricSpace Y]
    [Space Y] [WSpace Y] {f g : X → Y} (hf : Isometry f) (hg : Isometry g)
    (wf : WMap f) (wg : WMap g) :
    Fee 2 (fun x => dist (f x) (g x)) where
  lip := by simpa using! LipschitzWith.dist.comp (hf.lipschitzWith.prodMk hg.lipschitzWith)
  convex r := (DiskClosed.two hf hg wf wg r).geoconvex

namespace ThermalShift

open Hush DigitBand
variable [Digit] {A : Arena} {t : Therm}

variable {ι : Type} [Finite ι] {B : DigitBand ι} {R : ℕ}
variable {v : A (innerLabels ι R)}

theorem two_reads [A.FlagInterpolation] [A.Fold] [Arena.ReynoldsFact] [CropFacts]
    (hv : Heats t v) (h : (Region.dark R).all ι ≤ B)
    {Y : Type} [AddCommGroup Y] [Alphabet Y] (e : Labels B ≃ Y)
    {r : ℝ} (reads : ∀ {W : Type} (g : innerLabels ι R → W)
      (Z : Type) [Alphabet Z] (f : Z → Labels B),
      toll (A.anchor Z t.u ⊠ rawOn t (reading A t g) B) (gap e f) ≤ r) :
    dist (warmOn t v B)
      (run e.symm (reynolds t.u (run e (rawOn t v B)))) ≤ r := by
  refine two_labels t.u e _ (fun Z _ f => ?_)
  simp only [rawOn, dite_eq_left h] at reads ⊢
  let s (x) := A.anchor Z t.u ⊠ grow t h x
  have i : Isometry s := (isometry_pack_left _).comp (isometry_grow t h)
  have w : WMap s := (StateCross.wMap_left PreservesInterpolation.wMap_pack _).comp (wMap_grow ..)
  have set := DiskClosed.two ((isometry_run (gap e f)).comp i) i
    ((PreservesInterpolation.wMap_run _).comp w) w r
  refine set.hull ?_ hv
  rintro _ ⟨W,g,rfl⟩
  exact reads g Z f

theorem raw_grow [CropFacts] [A.FlagInterpolation] [A.Fold]
    {C : DigitBand ι} (h : (Region.dark R).all ι ≤ C) (i : C ≤ B) :
    rawOn t v B = grow t i (rawOn t v C) := by
  rw [rawOn, rawOn, dite_eq_left (h.trans i), dite_eq_left h, grow_grow]

theorem reynolds_anchor [Arena.Facts] [A.ReynoldsLaw]
    {X : Type} [AddCommGroup X] [Alphabet X] {l u : ℝ} (h : l ≤ u) :
    reynolds u (A.anchor X l) = A.anchor X l := by
  have i := reynolds_proj (A.anchor X l) ((caps_anchor A le_rfl h).upper (X := X))
  rw [dist_self] at i
  exact (dist_eq_zero.mp (i.antisymm dist_nonneg)).symm

omit [Finite ι] in
theorem focusHead_eq (h : (Region.dark R).all ι ≤ B)
    {Y : Type} (g : innerLabels ι R → Y) (x : Labels B) :
    focusHead h g x = (g (focus h x), head 0 x) :=
  Prod.ext rfl (header h x)

theorem bump {Ω : Type} [Alphabet Ω] {f g : Ω → Labels B} (hf : Fair f)
    {r : ℝ} {k} (hr : 0 ≤ r) (hk : r ≤ tick k)
    (h : ∀ a, DriftAlong r (g a - f a)) :
    (unif Ω).prob (fun a => head k (g a) ≠ head k (f a)) ≤
      Nat.card ι * (2 * (r / tick k)) := by
  choose bad p whereEq using fun i => drifter (J := B i) k hr hk
  cases nonempty_fintype ι
  refine ((unif Ω).union_bound Finset.univ (fun i a => bad i (f a i)) ?_).trans ?_
  · intro a _ hneq
    contrapose! hneq
    funext i
    obtain ⟨_,_,e⟩ := whereEq i _ _ (h a i)
    exact sub_eq_zero.mp (e (hneq i (Finset.mem_univ _)))
  · rw [Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ => ((hf.then (fair_eval _ i)).prob _).trans_le (p i)

omit [Finite ι] in
theorem focusHead_head (h : (Region.dark R).all ι ≤ B) {x y : Labels B}
    (e : head (-(R:ℤ)) x = head (-(R:ℤ)) y) {W : Type} (g : innerLabels ι R → W) :
    focusHead h g x = focusHead h g y :=
  congrArg (fun z => (g ((finish h).split z).1, ((finish h).split z).2)) e

def bill (B : DigitBand ι) (p w : ℝ) :=
  2 * w * √(mist (Nat.card ι * (2*p)) (width (Labels B)))

variable [Arena.Facts] [A.FlagInterpolation] [A.Fold] [Arena.ReynoldsFact] [HeatFacts] [CropFacts]

theorem warm_low {w} (hw : t.width ≤ w) (hv : Heats t v) (k : ℤ)
    (hc : (Region.dark R).all ι ≤ B.high (fun _ => k))
    (tiny : 3 * tick k ≤ tick (-(R:ℤ))) (p)
    (hp : (3 * tick k) / tick (-(R:ℤ)) ≤ p) :
    dist (warmOn t v B)
      (grow t (B.high_le (fun _ => k)) (warmOn t v (B.high (fun _ => k)))) ≤ bill B p w := by
  let cut := B.cut fun _ => k
  have i := B.high_le fun _ => k
  have h := hc.trans i
  conv_rhs => unfold bill
  rw [grow_high, warmOn, warmOn, Parts.splice, ← reynolds_anchor (A := A) t.le,
    ← reynolds_pack]
  rw [show _ ⊠ rawOn t v _ = run cut.split (rawOn t v B) from by
    rw [raw_grow hc i, grow_high, Parts.splice, undo']]
  refine two_reads hv h cut.split ?_
  intro W g Z _ f
  rw [rawOn_reading h, reading_hot, reading_pack]
  refine (reading_toll ..).trans (mul_le_mul (by gcongr) (Real.sqrt_le_sqrt ?_) (by positivity)
    (by have := t.width_nonneg.trans hw; positivity))
  let q := gap cut.split f
  have small (a) : DriftAlong (3*tick k) ((q a).2 - a.2) := by
    change DriftAlong _ (seam k (a.2 - f a.1) (f a.1) - a.2)
    simpa using seam_drift k (a.2 - f a.1) (f a.1)
  refine due_mist (fun a => (q a).2) _ ((bump fair_snd (by have := tick_pos k; positivity)
    tiny small).trans (by gcongr)) ?_ ?_
  · intro a b e ha hb
    refine Prod.ext (Prod.mk.inj e).1 ?_
    change focusHead h g (q a).2 = focusHead h g (q b).2
    rw [focusHead_head h (not_not.mp ha), focusHead_head h (not_not.mp hb)]
    exact (Prod.mk.inj e).2
  · intro a b e _ _ u
    exact Prod.ext (Prod.mk.inj e).1 (congrArg (focusHead h g) u)

theorem warm_high {w} (hw : t.width ≤ w) (hv : Heats t v) (k : ℤ)
    (hc : (Region.dark R).all ι ≤ B.low (fun _ => k)) (hk : 0 ≤ k) :
    dist (warmOn t v B)
      (grow t (B.low_le (fun _ => k)) (warmOn t v (B.low (fun _ => k)))) ≤
        2 * w * √(hail ι (tick 0 / tick k)) := by
  let cut := B.cut fun _ => k
  have i := B.low_le fun _ => k
  have h := hc.trans i
  rw [grow_low, warmOn, warmOn, Parts.splice, ← reynolds_anchor (A := A) (le_refl t.u),
    ← reynolds_pack]
  rw [show rawOn t v _ ⊠ _ = run cut.split (rawOn t v B) from by
    rw [raw_grow hc i, grow_low, Parts.splice, undo']]
  refine two_reads hv h cut.split ?_
  intro W g Z _ f
  rw [raw_grow hc i, grow_low, Parts.splice, rawOn_reading hc, reading_hot, reading_hot,
    reading_pack, reading_run, reading_pack]
  refine (reading_toll ..).trans (mul_le_mul (by gcongr) (Real.sqrt_le_sqrt ?_) (by positivity)
    (by have := t.width_nonneg.trans hw; positivity))
  let m := Prod.map (focusHead hc g) id ∘ cut.split
  let key := Prod.map (@id Z) m
  let q := gap cut.split f
  let change (a : Z × Labels B) := a.2 - f a.1
  have uniform : Fair change := (fair (shear f)).then fair_snd
  have d (a b) (e : key a = key b) : DriftAlong (tick 0) (change a - change b) := by
    obtain ⟨ez,ex⟩ := Prod.mk.inj e
    obtain ⟨low,high⟩ := Prod.mk.inj ex
    rw [focusHead_eq, focusHead_eq] at low
    have lo := (Prod.mk.inj low).2
    unfold change
    rw [show a.1 = b.1 from ez, sub_sub_sub_cancel_right]
    intro j
    apply drift_xy
    rw [← Word.split_xy (cut j), ← Word.split_xy (cut j)]
    change |((cut.split a.2).1 j).xy + ((cut.split a.2).2 j).xy -
      (((cut.split b.2).1 j).xy + ((cut.split b.2).2 j).xy)| ≤ _
    rw [show (cut.split a.2).2 = (cut.split b.2).2 from high, add_sub_add_right_eq_sub]
    exact head_xy (congrFun lo j)
  have out (a) : cut.split (q a).2 = ((cut.split a.2).1,
      head k (change a) + head k (f a.1)) := by
    rw [gap_apply, apply_symm_apply]
    refine Prod.ext ?_ rfl
    let p := cut.good.proj
    change p (a.2 - f a.1) + p _ = p a.2
    rw [map_sub, sub_add_cancel]
  change due key (fun a => key (q a)) ≤ _
  refine le_trans (due_mono ?_) (hail_predict uniform key (tick_pos _).le
    (tick_strict.monotone hk) d)
  intro a b e h
  obtain ⟨ez,ex⟩ := Prod.mk.inj e
  refine Prod.ext ez ?_
  change Prod.map _ _ (cut.split (q a).2) = Prod.map _ _ (cut.split (q b).2)
  rw [out, out, h, show a.1 = b.1 from ez]
  exact Prod.ext (Prod.mk.inj ex).1 rfl

end ThermalShift

open ThermalShift Bond DigitBand

private theorem decay_bill [Digit] (ι : Type) [Finite ι] (w : ℝ)
    {p : ℕ → ℝ} (hp : Decays p) :
    Decays fun n => bill (radial (ι := ι) (n+1)) (p n) w := by
  have h : Decays fun n => bill (radial (ι := ι) n) (p (n-1)) w := by
    simp only [bill,mist,mul_add]
    have d := (((hp.back 1).const_mul 2).const_mul (Nat.card ι)).sqrt
    exact ((d.mul_const _).add (decay_width ι d)).sqrt.const_mul _
  exact h.along (i := fun n => n+1) (k := 1) (by norm_num) 0 (by simp)

theorem StateSpace.WarmNext.of_prerequisites [Arena.Facts] [Arena.ReynoldsFact]
    [HeatFacts] [CropFacts] : StateSpace.WarmNext := by
  constructor
  intro _ ι _ w
  let p (n : ℕ) := 3*tick (-(n:ℤ)) / tick (-((n/2:ℕ):ℤ))
  have dp : Decays p := by
    simp only [p,mul_div_assoc]
    exact (ticks 2 (by decide) (by intro; omega)).const_mul _
  have hi : Decays fun n => 2*w*√(hail ι (tick 0 / tick n)) :=
    ((ticks 1 (by decide) (by intro; omega)).hail ι).sqrt.const_mul _
  obtain ⟨b,fee,hb⟩ := (((decay_bill ι w dp).add hi).major.and (Bond.ample 4)).exists
  refine ⟨b, ?_⟩
  intro A _ _ t hw R v hv n hn h
  have amp : 4 *(R+1) ≤ n := by
    have j := hb hn
    rw [max_eq_right (by simp)] at j
    exact_mod_cast j
  let B := radial (ι := ι) (n+1)
  let lo := fun _ : ι => -(n:ℤ)
  let D := B.high lo
  let high := fun _ : ι => (n:ℤ)
  have e : D.low high = radial n := by
    ext i
    all_goals simp [D, B, lo, high, radial]
    all_goals omega
  have hc : (Region.dark R).all ι ≤ D.low high := by
    rw [e]
    intro j
    simp [Region.le_iff,radial]
    omega
  have r := tick_strict.monotone (show -((n/2:ℕ):ℤ) ≤ -(R:ℤ) by omega)
  have lr := warm_low hw hv _ (hc.trans (D.low_le _))
    ((spare n (by omega)).trans r) (p n)
    (div_le_div_of_nonneg_left (by have := tick_pos (-(n:ℤ)); positivity) (tick_pos _) r)
  revert h
  rw [← e]
  intro h
  rw [← grow_grow (h := D.low_le high) (k := B.high_le lo)]
  refine (dist_triangle ..).trans ((add_le_add lr ?_).trans (fee n))
  rw [(isometry_grow t _).dist_eq]
  exact warm_high hw hv _ hc (by omega)

end OAI.NumberTheory.Transcendence.PeriodBounds
