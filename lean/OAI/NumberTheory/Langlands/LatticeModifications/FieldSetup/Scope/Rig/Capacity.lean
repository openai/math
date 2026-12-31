module

public import OAI.NumberTheory.Langlands.LatticeModifications.MoveScale
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Bass

/-!
# Concavity of capacities on coordinate charts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig

open Tags.String MGL Set

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : l.Rig} {z : S.Timbre p}
    {u : a.U z} {d : AutoSpace S.n F} {x y : a.String z}
    {k : ℕ} {C s t : ℝ}
open Tori Wall Gale

lemma SoftAt.add {Q : Osc l.field} {v w}
    (hv : a.SoftAt Q v) (hw : a.SoftAt Q w) : a.SoftAt Q (v+w) := by
  obtain ⟨_,ht,hv⟩ := hv
  obtain ⟨_,ht',hw⟩ := hw
  exact ⟨_,lt_min ht ht',fun i => Ideal.add_mem _
    (Q.bracket_anti (min_le_left ..) (hv i))
    (Q.bracket_anti (min_le_right ..) (hw i))⟩

/-- If `w` glides between depth profiles c, e, a capacity inequality
with lower bounds in offset coordinates. -/
lemma Tested.glide (hu : Tested u k C) (hd : d ∈ levels S k)
    {v w} (hv : a.Soft v) (N)
    {θ c e} (g : Gliss l θ c e w) {lo hi : ℝ}
    (left : ∀ w', (∀ i, w' i ∈ iDep p (c i)) → lo ≤ u d (a.seed z N (v + w')))
    (right : ∀ w', (∀ i, w' i ∈ iDep p (e i)) → hi ≤ u d (a.seed z N (v + w'))) :
    (1-θ)*lo + θ*hi ≤ u d (a.seed z N (v+w)) := by
  let r := (Band l g.domain).incl.w ∘ v + g.u
  have soft : a.SoftAt (Band l g.domain) r := (SoftAt.map (a := a) (Q := l.field.osc) (w := v) hv _).add g.soft
  have h := hu.arpeggio soft hd N g.center

  have expr (t) : (voice l g.domain t).w ∘ r = v + (voice l g.domain t).w ∘ g.u := by
    ext i : 1
    simp only [r,Function.comp_apply,Pi.add_apply,map_add, Osc.Hom.w_back]
  simp_rw [expr] at h
  simpa only [g.center_eq,mul_zero, add_zero] using
    g.mix h (fun _ h => left _ h) (fun _ h => right _ h)

/-- Around some cm. -/
def InChart (x : a.String z) : Prop := ∃ N, Around 0 (a.cm N z) x

lemma inChart_cm (a : l.Rig) (N z) : InChart (a.cm N z) := ⟨_,Around.refl _⟩

lemma InChart.congr (hx : InChart x) (hy : Around t x y) : InChart y :=
  hx.imp fun _ h => h.trans hy.zero

lemma InChart.bound (hx : InChart x) (n : ℕ) : x.Bounded n := by
  obtain ⟨_,h⟩ := hx
  exact (h.bound (a.cm_bound ..)).weaken (Int.natCast_nonneg n)

lemma Soft.inChart {v} (h : a.Soft v) (z N) : InChart (a.seed z N v) := by
  obtain ⟨_,hp,hh⟩ := h.synch_cm z N
  exact ⟨_,_,hp,hp.le,hh⟩

lemma InChart.exists_seed (hx : InChart x) :
    ∃ N v, a.Soft v ∧ x = a.seed z N v := by
  obtain ⟨N,h,hp,_,hh⟩ := hx
  rw [← seed_zero] at hh
  obtain ⟨v,hv,eq⟩ := (seed_synch a.soft_zero hp x).mp hh
  exact ⟨N,v,KeysAgree.soft (t := fun _ => h) hv (fun _ => hp) a.soft_zero,eq⟩

namespace Tested

variable (hu : Tested u k C) (hd : d ∈ levels S k) (hx : InChart x)
include hu hd

lemma seed_lower {v} (hv : a.Soft v) (N) (hs : 0 < s)
    (w) (hw : ∀ i, w i ∈ iDep p s) :
    cap u d (a.seed z N v) s ≤ u d (a.seed z N (v+w)) := by
  apply hu.cap_le hd ((hv.inChart ..).bound k)
  rw [around_iff hs, seed_synch hv hs]
  exact ⟨_,fun i => by simpa using hw i, rfl⟩

include hx
variable {r : ℝ}

private lemma chord' (hs : 0 < s) (ht : s < t) {θ}
    (hθ : θ ∈ Ioo 0 1) (hr : r = (1-θ)*s + θ*t) :
    (1-θ)*cap u d x s + θ*cap u d x t ≤ cap u d x r := by
  have hp : 0 < r := hr.symm ▸ add_pos (mul_pos (by linarith [hθ.2]) hs)
    (mul_pos hθ.1 (hs.trans ht))
  obtain ⟨N,v,hv,rfl⟩ := hx.exists_seed
  apply le_cap
  intro y hy
  obtain ⟨w,hw,rfl⟩ := (seed_synch hv hp _).mp hy.synch
  have hw' (i) : (w-v) i ∈ iDep p r := by
    rw [Pi.sub_apply,← neg_sub]
    exact neg_mem (hw i)

  obtain ⟨g⟩ := Gliss.straight l hs ht hθ hr hw'
  rw [← add_sub_cancel v w]
  exact hu.glide hd hv N g (hu.seed_lower hd hv N hs) (hu.seed_lower hd hv N (hs.trans ht))

open _root_.Topology Filter in
lemma chord (hs : 0 ≤ s) (hr : s ≤ r) (ht : r ≤ t) :
    (r-s)*(cap u d x t - cap u d x s) ≤ (t-s)*(cap u d x r - cap u d x s) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  rcases ht.eq_or_lt with rfl | ht
  · exact le_rfl
  have hb : Tendsto (fun b => b) (𝓝[>] s) (𝓝 s) := tendsto_id'.mpr nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto (f := fun b => (r-b)*(cap u d x t - cap u d x s))
    (g := fun b => (t-b)*(cap u d x r - cap u d x s))
    ((tendsto_const_nhds.sub hb).mul tendsto_const_nhds)
    ((tendsto_const_nhds.sub hb).mul tendsto_const_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with b hb
  have h : 0 < t-b := sub_pos.mpr (hb.2.trans ht)
  have h' : (r-b)/(t-b) ∈ Ioo 0 1 :=
    ⟨div_pos (sub_pos.mpr hb.2) h, (div_lt_one h).mpr (by linarith)⟩
  have i := hu.chord' hd hx (hs.trans_lt hb.1) (hb.2.trans ht) h' (r := r)
    (by field_simp; ring)
  field_simp at i
  linarith [mul_le_mul_of_nonneg_left (hu.cap_mono hd (hx.bound k) hb.1.le)
    (sub_nonneg.mpr ht.le)]

lemma extrapolate {price : ℝ} (hs : 0 ≤ s) (ht : s < t)
    (h : cap u d x t ≤ cap u d x s + price * (t-s))
    {D} (hD : t ≤ D) {y : a.String z} (hy : Synch t x y) :
    cap u d y D ≤ cap u d x s + price * (D-s) := by
  have ht' := (around_iff (hs.trans_lt ht)).mpr hy
  have i := hu.chord hd (hx.congr ht') hs ht.le hD
  rw [← ht'.cap_eq, ← (ht'.mono ht.le).cap_eq] at i
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (ht.le.trans hD))]

end Tested

variable {e : AutoSpace S.n F} {price t₀ L : ℝ}

lemma Relabel.low_of_slope
    (hu : Tested u k C) (he : Relabel u d x k e) (hy : InChart y)
    (hb : bass u e y ≤ bass u d x)
    (ht : 0 < t) (h : cap u e y t ≤ bass u e y + L * t) (hp : L < price)
    (ht' : t ≤ t₀) :
    Low u d x k y t₀ price := by
  have sec : cap u e y t ≤ cap u e y 0 + L * (t - 0) := by simpa
  refine ⟨_,he,fun D hD w hw => ?_⟩
  have i := hu.extrapolate he.tier hy le_rfl ht sec (ht'.trans hD) (hw.mono ht')
  rw [cap_zero, sub_zero] at i

  have j := add_lt_add_of_le_of_lt hb (mul_lt_mul_of_pos_right hp (ht.trans_le (ht'.trans hD)))
  obtain ⟨_,ha,h'⟩ := pick_cap (i.trans_lt j)
  exact ⟨_,ha.synch,h'.le⟩

lemma Relabel.low_center
    (hu : Tested u k C) (he : Relabel u d x k e)
    (ht : 0 < t) (hs : Synch t (a.center z) y)
    (h : u e y ≤ bass u d x + L * t) (hp : L < price)
    (ht' : t ≤ t₀) :
    Low u d x k (a.center z) t₀ price := by
  refine he.low_of_slope hu (inChart_cm ..) he.bass_eq.le ht ?_ hp ht'
  rw [he.bass_eq]
  exact (hu.cap_le he.tier ((inChart_cm ..).bound k) ((around_iff ht).mpr hs)).trans h

lemma Low.cap
    (hu : Tested u k C) (hy : InChart y)
    (h : Low u d x k y t price) {D} (hD : 0 < D) (ht : t ≤ D) :
    ∃ e, Relabel u d x k e ∧ Rig.cap u e y D ≤ bass u d x + price * D := by
  obtain ⟨_,he,h⟩ := h
  obtain ⟨_,hs,hb⟩ := h _ ht _ (Synch.refl _)
  exact ⟨_,he,(hu.cap_le he.tier (hy.bound k) ((around_iff hD).mpr hs)).trans hb⟩
