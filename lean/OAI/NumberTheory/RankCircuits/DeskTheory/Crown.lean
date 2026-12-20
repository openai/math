module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Lift
public import OAI.NumberTheory.RankCircuits.DeskTheory.Flank

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum
open scoped RealInnerProductSpace Classical

namespace Aperture

variable (K α) (F : Frame S)

def row (q : F.M) : Config S K α := record (F.site q) id

def cloud (B : Finset F.M) : Config S K α := ∑ q ∈ B, row K α F q

def crown (N : Finset F.M) (t u : ℝ) : Config S K α :=
  row K α F 0 + ∑ n ∈ N, (row K α F (t • n) + row K α F (t • n + u • F.H))

section
omit [NumberField K]

lemma cloud_held (B : Finset F.M) {q} (hq : q ∈ B) :
    (cloud K α F B).Holds (F.site q) id :=
  holds_sum hq holds_record

lemma cloud_valid {B : Finset F.M} (ne : B.Nonempty) :
    (cloud K α F B).Valid := by
  obtain ⟨q,hq⟩ := ne
  rw [cloud, ← Finset.add_sum_erase _ _ hq]
  exact valid_id.add ((good_sum ..).mpr fun _ _ => good_record)

lemma cloud_insert (B : Finset F.M) (q : F.M) :
    Match (cloud K α F B + row K α F q) (cloud K α F (insert q B)) := by
  by_cases e : q ∈ B
  · rw [Finset.insert_eq_of_mem e]
    exact (RD.holds (cloud_held K α F B e)).cert.symm
  · unfold cloud
    rw [Finset.sum_insert e,add_comm]
    exact .refl _

lemma overlap (N : Finset F.M) (t u b : ℝ) :
    Match (crown K α F N t u + row K α F (b • F.H)) (cloud K α F (tips F N t u b)) := by
  induction N using Finset.induction_on with
  | empty =>
    simpa [cloud,crown,tips] using cloud_insert K α F {0} (b • F.H)
  | @insert n N hn ih =>
    have e : tips F (insert n N) t u b =
        insert (t • n+u • F.H) (insert (t • n) (tips F N t u b)) := by
      simp only [tips, Finset.image_insert]
      ext
      simp only [Finset.mem_insert, Finset.mem_union]
      tauto
    have g : crown K α F (insert n N) t u + row K α F (b • F.H) =
        crown K α F N t u + row K α F (b • F.H) + row K α F (t • n) +
          row K α F (t • n + u • F.H) := by
      rw [crown,crown,Finset.sum_insert hn]
      abel
    rw [g,e]
    exact (((ih.add_right _).trans (cloud_insert ..)).add_right _).trans (cloud_insert ..)

lemma crown_valid (N : Finset F.M) (t u) : (crown K α F N t u).Valid :=
  valid_id.add ((good_sum ..).mpr fun _ _ => good_record.add good_record)

lemma crown_root (N : Finset F.M) (t u) : (crown K α F N t u).Holds (F.site 0) id :=
  holds_record.add

lemma crown_low (N : Finset F.M) (t u) {n} (hn : n ∈ N) :
    (crown K α F N t u).Holds (F.site (t • n)) id :=
  Holds.add_left (holds_sum hn holds_record.add)

lemma crown_high (N : Finset F.M) (t u) {n} (hn : n ∈ N) :
    (crown K α F N t u).Holds (F.site (t • n+u • F.H)) id :=
  Holds.add_left (holds_sum hn holds_record.add_left)

lemma row_scale {r : ℝ} (hr : 0 ≤ r) (q : F.M) :
    scale r (row K α F q) = row K α F (r • q) := by
  simp only [row, scale_record, Frame.site, F.apt.site_smul hr]

lemma crown_scale (N : Finset F.M) (t u) {r : ℝ} (hr : 0 ≤ r) :
    scale r (crown K α F N t u) = crown K α F N (r*t) (r*u) := by
  simp only [crown,map_add,map_sum,row_scale K α F hr,smul_zero,smul_add,smul_smul]

lemma row_push {a b c : F.M} (e : a+b=c) :
    Push (row K α F a) (row K α F b) (row K α F c) := by
  intro t ht
  have p := sub_pos.mpr ht.2
  rw [row_scale _ _ _ (inv_nonneg.mpr p.le), row_scale _ _ _ (inv_nonneg.mpr ht.1.le)]
  have eq : (1-t) • (1-t)⁻¹ • a + t • t⁻¹ • b = c := by
    rw [smul_inv_smul₀ p.ne', smul_inv_smul₀ ht.1.ne', e]
  rw [← eq]
  exact Mix.record id (.apt F.apt _ _)

lemma crown_push (N : Finset F.M) (t u t' u') :
    Push (crown K α F N t u) (crown K α F N t' u') (crown K α F N (t+t') (u+u')) := by
  refine Push.add (row_push K α F (add_zero _)) ?_
  induction N using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Push.zero
  | @insert n N hn ih =>
    simp only [Finset.sum_insert hn]
    refine Push.add (Push.add (row_push _ _ _ ?_) (row_push _ _ _ ?_)) ih
    · rw [add_smul]
    · rw [add_smul, add_smul]; abel

end

variable {K} (C : Costs S K)
variable (N : Finset F.M)

/-- Crown reel. The large fee has a part linear in the fast scale
(distance to the walls), and one in the slower scale (fee of the
second row). -/
def reel : Reel C α α where
  shot s :=
    let u := s.now
    let t := s.rest.now
    ⟨crown K α F N t u,
      (t * gwidth (insert 0 N) + u * litWeight F N) * Real.log (Nat.card α)⟩
  port := id

variable [Finite α] [Nonempty α] (v : Flavor K)

lemma cost (t u b) :
    C.cost v (crown K α F N t u + row K α F (b • F.H)) =
      gwidth (tips F N t u b) * Real.log (Nat.card α) :=
  ((overlap K α F N t u b).cost C v
    ((crown_valid ..).add good_record)
    (cloud_valid _ _ _ (nonempty ..))).trans (C.diag v α F.apt (nonempty ..))

local notation "X" => reel α F C N

lemma trial_bill (s : Clock) (b : ℝ) :
    ((X).trial (row K α F (b • F.H)) s).bill v =
      (gwidth (tips F N s.rest.now s.now b) - s.rest.now*gwidth (insert 0 N) -
        s.now*litWeight F N) * Real.log (Nat.card α) := by
  simp only [Shot.bill, Reel.trial_cfg, Reel.trial_q, reel, Config.pull_id, cost]
  ring

lemma tendsto_trial (n0 : 0 ∉ N) {b : ℝ} (hb : 0 ≤ b) (a : Clock) :
    Tendsto (fun s => ((X).trial (row K α F (b • F.H)) (s-a)).bill v)
      horizon (𝓝 (b * chamberWeight F N * Real.log (Nat.card α))) := by
  refine Clock.tendsto_cons ?_ tendsto_const_nhds
  filter_upwards [slow_le (eventually_ge_atTop a.now)] with u hu
  have lim := (tips_limit F N n0 (sub_nonneg.mpr hu) hb).sub_const ((u-a.now) * litWeight F N)
  rw [add_sub_cancel_left] at lim
  have g : Tendsto (fun s : Clock => s.now-a.rest.now) horizon atTop := by
    refine tendsto_atTop.2 fun z => ?_
    exact (Clock.eventually_now (z+a.rest.now)).mono fun _ h => le_sub_iff_add_le.mpr h
  simp only [trial_bill,Clock.now_sub,Clock.rest_sub,now_cons,rest_cons]
  exact (lim.comp g).mul_const _

lemma tendsto_bill (n0 : 0 ∉ N) (a : Clock) :
    Tendsto (fun s => ((X).shot (s-a)).bill v) horizon (𝓝 0) := by
  have h := tendsto_trial α F C N v n0 le_rfl a
  rw [zero_mul,zero_mul,zero_smul] at h
  refine h.congr (fun s => ?_)
  simp only [Shot.bill, Reel.trial_cfg, Reel.trial_q, reel, Config.pull_id]
  exact congrArg (· - _) (C.free v (crown_valid ..) (crown_root ..))

lemma stock (n0 : 0 ∉ N) : (X).Stock where
  light := by
    apply Light.step
    intro u
    apply Light.step
    intro t
    exact Light.const ((X).shot (Clock.cons u (Clock.cons t 0)))
  valid _ := crown_valid ..
  capture := tendsto_bill α F C N .cold n0
  onto := Function.surjective_id
  ported := by
    intro s _
    rw [show (0 : S.Site) = F.site 0 by exact F.apt.site_zero.symm]
    exact crown_root ..
  joined :=
    { left := rfl
      right := rfl
      adv := by
        intro s t _ _
        exact ⟨crown_push K α F N _ _ _ _, by simp only [reel,rest_add,now_add]; ring⟩ }
  hom := by
    intro r hr s _
    ext1
    · exact (crown_scale _ _ _ _ _ _ hr).symm
    · simp only [Shot.q_scale,reel,rest_smul,now_smul]
      ring

lemma base (n0 : 0 ∉ N) : (X).price v 0 = 0 :=
  tendsto_nhds_unique ((stock _ _ _ _ n0).roll.tendsto_base v)
    (by simpa using tendsto_bill α F C N v n0 0)

lemma entropy (n0 : 0 ∉ N) :
    (X).e = chamberWeight F N * Real.log (Nat.card α) := by
  have g := tendsto_trial α F C N .cold n0 zero_le_one 0
  simp only [sub_zero,one_mul,one_smul,row, Frame.site_H] at g
  exact tendsto_nhds_unique ((stock _ _ _ _ n0).roll.tendsto .cold good_record) g

lemma free (n0 : 0 ∉ N) {n} (hn : n ∈ N) : (X).ray (F.site n) := by
  rw [Reel.ray, ← zero_add (record _ _)]
  refine ((stock _ _ _ _ n0).roll.record_free .cold good_zero ?_).trans
    (base α F C N _ n0)
  filter_upwards [rest_tendsto.eventually (Clock.eventually_now 1)] with s st
  rw [Reel.trial_zero]
  let t := s.rest.now
  have p : 0 < t := one_pos.trans_le st
  have m := Scene.Mix.apt (t := t⁻¹) F.apt 0 (t • n)
  rw [smul_zero, inv_smul_smul₀ p.ne', zero_add] at m
  exact RD.chord ⟨(inv_pos.mpr p).le, inv_le_one_of_one_le₀ st⟩ m
    (RD.holds (crown_root ..)) (RD.holds (crown_low _ _ _ _ _ _ hn))

omit [Finite α] [Nonempty α] in
lemma wall (v : FinPlace K) {n} (hn : n ∈ N) {U}
    (pos : PosBand U) (clip : ∀ q ∈ U, 0 ≤ ⟪n,q⟫) :
    Far ((X).bare (v := v)) 0 id F U := by
  obtain ⟨a,_,ha,q⟩ := pos
  intro B
  filter_upwards [rest_tendsto.eventually (Clock.eventually_now 0),
    Clock.eventually_now (B/a),Clock.eventually_now 0] with s st sb sz
  refine ⟨s.rest.now • n + s.now • F.H,?_,?_⟩
  · rw [Scene.shift_zero]
    exact crown_high _ _ _ _ _ _ hn
  · intro r hr
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left, F.inner_H]
    exact ((div_le_iff₀ ha).mp sb).trans
      ((mul_le_mul_of_nonneg_left (q hr).1.le sz).trans
        (le_add_of_nonneg_left (mul_nonneg st (clip r hr))))

open Reel

lemma height (n0 : 0 ∉ N) :
    (stock α F C N n0).promote.ht = 0 := by
  have hx := stock α F C N n0
  refine le_antisymm (sub_nonpos.mpr ?_) hx.promote.ht_nonneg
  apply hx.promote_pot.trans
  apply le_trans _ hx.promote.cap_nonneg
  simp [pot,flux,profile,fun v => base α F C N v n0]

end Aperture

open Aperture

lemma Estate.chamber [WAPI] {k : Kit C} (E : Estate k)
    (α : Type) [Nonempty α] [Finite α] (F : Frame S) (N : Finset F.M) (n0 : 0 ∉ N) :
    ∃ d : Desk k.setup α, Chamber d F N := by
  have hx := stock α F C N n0
  refine ⟨k.desk hx.promote, ?_⟩
  constructor
  · rw [k.desk_ht,height α F C N n0]
  · rw [k.desk_e,hx.promote_e]
    exact entropy α F C N n0
  · exact fun _ hn => hx.promote_ray (free α F C N n0 hn)
  · intro n hn v U i pos clip g
    apply (E.promote hx v).zero F U i pos.hBd g
    exact (hx.watches _).proj_zero (f := id) i (wall α F C N v hn pos clip) g

theorem Estate.angular [WAPI] {k : Kit C} (E : Estate k) : Angular k.setup where
  flank := E.flank
  scale_ray := Kit.scale_ray
  chamber := E.chamber
  common c F N n0 h _ f := Kit.common c F N n0 h f

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
