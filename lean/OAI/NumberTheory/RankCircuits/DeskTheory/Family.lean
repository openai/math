module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Pi
public import OAI.NumberTheory.RankCircuits.DeskTheory.Tuple
public import OAI.NumberTheory.RankCircuits.DeskTheory.Flight

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}


namespace Reel

variable {I : Type} [Fintype I] {Ω α : I → Type}
variable {x y z : ∀ i, Reel C (Ω i) (α i)}

lemma placeAt_pi (d : ℝ) : (pi x).placeAt d = pi (fun i => (x i).placeAt d) := by
  ext1
  · funext s; simp only [placeAt_shot, pi_shot, map_sum, Shot.pull_shift]
  · rfl

lemma Chase.pi {T : ∀ i, Config S K (α i)} {d : I → ℝ}
    (h : ∀ i, Chase (x i) (y i) (T i) (d i)) :
    Chase (pi x) (pi y) (∑ i, pull (proj i) (T i)) (∑ i, d i) where
  port := pi_port_congr (fun i => (h i).port)
  recover := by
    filter_upwards [eventually_all.mpr (fun i => (h i).recover)] with s hs
    rw [pi_cfg, pi_trial, Shot.cfg_sum]
    exact Match.sum (fun i _ => (hs i).pull _)
  fee := by
    filter_upwards [eventually_all.mpr (fun i => (h i).fee)] with s hs
    simp only [pi_q, hs, Finset.sum_add_distrib]

variable [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

lemma Behind.pi (h : ∀ i, (x i).Behind) : (pi x).Behind :=
  pi_of (fun x => x.Behind) behind_unit (fun h k => h.prod k)
    (fun i h => i.behind h) h

lemma Ready.pi (h : ∀ i, (x i).Ready) : (pi x).Ready :=
  pi_of Ready ready_unit Ready.prod Iso.ready h

lemma price_tuple (h : ∀ i, (x i).Roll) (v : Flavor K) {B : I → Type}
    (f : ∀ i, α i → B i) (p : S.Site) :
    (pi x).price v (record p (fun a i => f i (a i))) =
      ∑ i, (x i).price v (record p (f i)) := by
  rw [← price_pi h v (fun _ => good_record)]
  simp only [pull_record]
  exact (Roll.pi h).price_match v good_record (by simp) (Match.tuple p _).symm

lemma H_tuple (h : ∀ i, (x i).Roll) {B : I → Type} (f : ∀ i, α i → B i) :
    (pi x).H (fun a i => f i (a i)) = ∑ i, (x i).H (f i) :=
  price_tuple h .cold f _

lemma cls_pi (h : ∀ i, (x i).Ready) :
    (Ready.pi h).cls = ∑ i, (h i).cls := by
  obtain ⟨_,q⟩ := pi_fold (fun x a => ∃ hx : x.Ready, hx.cls = a)
    ⟨ready_unit, Ready.unit_cls⟩
    (by
      rintro _ _ _ _ _ _ _ _ _ _ _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
      exact ⟨_,u.prod_cls v⟩)
    (by
      rintro _ _ _ _ _ _ _ _ _ _ _ _ _ i ⟨u,rfl⟩
      exact ⟨i.ready u, Ready.iso_cls _ _ i⟩)
    (fun i => (h i).cls) (fun i => ⟨h i,rfl⟩)
  exact q

lemma pot_unit : (unit C).pot 0 = 0 := by
  unfold pot
  simp [flux, profile, unit_price]

lemma ht_unit : (ready_unit (C := C)).ht = 0 := by
  refine le_antisymm ?_ ready_unit.ht_nonneg
  unfold Ready.ht; rw [pot_unit]
  exact sub_nonpos.mpr ready_unit.cap_nonneg

lemma ht_pi (h : ∀ i, (x i).Ready) :
    (Ready.pi h).ht ≤ ∑ i, (h i).ht := by
  obtain ⟨_,q⟩ := pi_fold (fun x a => ∃ hx : x.Ready, hx.ht ≤ a)
    ⟨ready_unit, ht_unit.le⟩
    (by
      rintro _ _ _ _ _ _ _ _ _ _ _ _ ⟨u,a⟩ ⟨v,b⟩
      exact ⟨_,(u.ht_prod v).trans (add_le_add a b)⟩)
    (by
      rintro _ _ _ _ _ _ _ _ _ _ _ _ _ i ⟨u,a⟩
      exact ⟨i.ready u,(Ready.ht_iso _ _ i).le.trans a⟩)
    (fun i => (h i).ht) (fun i => ⟨h i,le_rfl⟩)
  exact q

lemma residual_q {X A B : Type} [Finite X] [Nonempty X]
    (x : Reel C X A) (f : A → B) (s : Clock) :
    ((x.residual f).shot s).q = (x.shot s.rest).q + s.now * x.H f := rfl

lemma chase_residual_pi (h : ∀ i, (x i).Roll) {B : I → Type} (f : ∀ i, α i → B i) :
    Chase (pi (fun i => (x i).residual (f i)))
      ((pi x).residual (fun a i => f i (a i))) 0 0 where
  port := rfl
  recover := by
    filter_upwards [Clock.eventually_ge 0] with s hs
    have ht := ((parts_nonneg _).mp hs).1
    simp only [trial_zero, residual_cfg _ ht, pi_cfg, map_add, Finset.sum_add_distrib, pull_send]
    exact ((Match.tuple _ _).add_left _).symm
  fee := by
    filter_upwards with s
    simp only [residual_q, H_tuple h f, pi_q, add_zero, Finset.mul_sum, Finset.sum_add_distrib]

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
