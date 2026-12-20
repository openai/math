module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Kit
public import OAI.NumberTheory.RankCircuits.DeskTheory.Support
public import OAI.NumberTheory.RankCircuits.DeskTheory.Aperture

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

namespace Reel
open scoped Classical
variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α} {T : Config S K α}

lemma Stock.copy_bound (hx : x.Stock) (hT : T.Good)
    (F : Frame S) (f : α → β) (B : Finset F.M) (ne : B.Nonempty)
    (held : ∀ᶠ s in horizon, ∀ q ∈ B, (x.trial T s).cfg.Holds (F.site q) (f ∘ x.port))
    (z : F.M) :
    x.price .cold (record (F.site z) f) ≤
      x.price .cold T + (gwidth (insert z B) - gwidth B) * rangeLog f := by
  apply le_of_tendsto_of_tendsto (hx.roll.tendsto _ good_record)
    ((hx.roll.tendsto _ hT).add_const _)
  filter_upwards [held,eventually_ge 0] with s hh hs
  have cp := C.copy (v := .cold) .cold (hx.trial_valid hT hs)
    F.apt ne (Finset.subset_insert z B) hh
  rw [rangeLog_comp _ hx.onto,
    ← Finset.add_sum_erase _ _ (Finset.mem_insert_self z B)] at cp
  let A := ∑ q ∈ (insert z B).erase z, (record (F.site q) (f ∘ x.port) : Config S K Ω)
  have ag : A.Good := (good_sum ..).mpr fun _ _ => good_record
  have mo := C.mono (.cold) (hx.trial_valid
    (good_record (p := F.site z) (f := f)) hs) (((good_pull x.port).mpr hT).add ag)
  have eq : (x.trial (record (F.site z) f) s).cfg + (pull x.port T + A) =
      (x.trial T s).cfg + (record (F.site z) (f ∘ x.port) + A) := by
    simp only [trial_cfg,pull_record]; abel
  rw [eq] at mo
  unfold Shot.bill
  rw [trial_q,trial_q, sub_add_eq_add_sub]
  exact sub_le_sub_right (mo.trans cp) _

lemma Iso.ray [Finite Ω'] [Nonempty Ω'] {y : Reel C Ω' β} {e E}
    (i : x.Iso y e E) (hy : y.Roll) {p} (r : y.ray p) : x.ray p := by
  have hp : record (K := K) p (@id α) = pull e (record p id) := by
    rw [pull_record]
    exact record_congr _ (fun _ _ => e.injective.eq_iff.symm)
  rw [Reel.ray,hp,i.price hy _ good_record]
  exact r

lemma Stock.scale_ray (hx : x.Stock) {p} (r : x.ray p) {t : ℝ} (ht : 0 ≤ t) :
    x.ray (t • p) := by
  rw [ray, ← scale_record, hx.scale good_record ht]
  rw [ray] at r
  rw [r,mul_zero]

lemma Stock.ray_zero (hx : x.Stock) : x.ray 0 := by
  have eq := hx.send_zero .cold good_zero id
  rw [add_zero,hx.roll.cold_zero] at eq
  exact eq

lemma Stock.price_free_sum (hx : x.Stock) {ι : Type} (I : Finset ι)
    (T : ι → Config S K α)
    (g : ∀ i ∈ I, (T i).Good) (e : ∀ i ∈ I, x.price .cold (T i) = 0) :
    x.price .cold (∑ i ∈ I, T i) = 0 := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty,hx.roll.cold_zero]
  | @insert a I ha ih =>
    simp only [Finset.forall_mem_insert] at g e
    have gs := (good_sum ..).mpr g.2
    have u := hx.inc_na .cold g.1 gs
    rw [ih g.2 e.2, e.1, zero_add] at u
    rw [Finset.sum_insert ha]
    exact le_antisymm u (hx.roll.nonneg (g.1.add gs))

lemma Stock.ray_bound (hx : x.Stock) (F : Frame S) (B : Finset F.M) (ne : B.Nonempty)
    (free : ∀ q ∈ B, x.ray (F.site q)) (f : α → β) :
    x.H f ≤ (gwidth (insert F.H B) - gwidth B) * rangeLog f := by
  let T : Config S K α := ∑ q ∈ B, record (F.site q) id
  have fee : x.price .cold T = 0 := hx.price_free_sum B _ (fun _ _ => good_record) free
  have gt : T.Good := (good_sum ..).mpr (fun _ _ => good_record)
  rw [← zero_add ((gwidth _ - _) * _), ← fee]
  unfold Reel.H send
  rw [← F.site_H]
  apply hx.copy_bound gt F f B ne _ F.H
  exact Eventually.of_forall fun _ _ r => Holds.add_left
    (((holds_sum (w := fun q => record (K := K) (F.site q) (@id α)) r holds_record).comp f).pull _)

lemma Stock.aperture (hx : x.Stock) (F : Frame S) (N : Finset F.M) (n0 : 0 ∉ N)
    (free : ∀ n ∈ N, x.ray (F.site n)) (f : α → β) :
    x.H f ≤ chamberWeight F N * rangeLog f := by
  apply ge_of_tendsto ((Aperture.margin F N n0).mul_const _)
  filter_upwards [eventually_ge_atTop 0] with t ht
  refine hx.ray_bound F (Aperture.rays F N t) (Finset.insert_nonempty ..) ?_ f
  rw [Aperture.rays,Finset.forall_mem_insert, Finset.forall_mem_image]
  constructor
  · rw [Frame.site, Scene.Apt.site_zero]
    exact hx.ray_zero
  · intro n r
    rw [Frame.site, Scene.Apt.site_smul _ ht]
    exact hx.scale_ray (free n r) ht

lemma Stock.promote_ray (hx : x.Stock) {p} (r : x.ray p) : x.promote.ray p :=
  le_antisymm ((hx.promote_price .cold good_record).trans (le_of_eq r))
    (hx.promote.roll.nonneg good_record)

end Reel

namespace Kit

variable {k : Kit C}

lemma scale_ray (d : Desk k.setup α) {p} {t : ℝ} (ht : 0 < t) (r : d.Ray p) :
    d.Ray (t • p) :=
  (st d).ready.scale_ray r ht.le

lemma common (c : Flow.Ctx k.setup.flow) (F : Frame S) (N : Finset F.M) (n0 : 0 ∉ N)
    (h : ∀ i, ∀ n ∈ N, (c.desk i).2.Ray (F.site n)) (f : c.Ω → β) :
    c.ent f ≤ chamberWeight F N * rangeLog f := by
  rw [ent_eq c f]
  apply (rig_ready c).aperture F N n0
  intro n r
  have rolls := fun i => (item c i).ready.roll
  apply (rig_zero_iso c).ray (Reel.Roll.pi rolls)
  exact (Reel.price_tuple rolls .cold (fun _ => id) (F.site n)).trans
    (Finset.sum_eq_zero (fun i _ => h i n r))

end Kit

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
