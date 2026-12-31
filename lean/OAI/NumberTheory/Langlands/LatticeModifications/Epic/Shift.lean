module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Balance
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.StampCost
import OAI.NumberTheory.Langlands.LatticeModifications.SaleBook
import OAI.NumberTheory.Langlands.DepthCuts
import OAI.Combinatorics.Langlands.GapSup

/-!
# Translation along depth

Paying coupons at a uniformly higher fee is compatible with pulling along
the scalar shift. Thus the scalar rule forces the exact price gain under
constant increases in any fee.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic
open Depths Mirror Filter
open scoped Ac Topology

section
variable {C : Ac.{0}} [Abel C] [Measured C] [TauDepth C] {X : C}

lemma colength_pull (A : Sb X) (t : ℝ) :
    gap ⊤ ((tau t X).pull A) = gap ⊤ A - gap ⊤ (A ⊔ D t _) := by
  rw [← Mor.gap_gc, Mor.push_top, TauDepth.tau_range, gap_eq, sup_comm]
  simp only [gap, top_inf_eq]
  ring

omit [Measured C] in
lemma push_slice (A : Sb X) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (tau t X).push (A ⊔ D s _) ≤ A ⊔ D (s + t) _ := by
  rw [Mor.push_sup, ← TauDepth.tau_range, ← Mor.range_seq,
    ← tau_add hs ht, TauDepth.tau_range]
  exact sup_le_sup_right (push_tau_le _ _) _

lemma pull_slice (A : Sb X) {s t W : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : (len _).Flat W A.quot) (hle : s + t ≤ W) :
    (tau t X).pull (A ⊔ D (s + t) _) = A ⊔ D s _ := by
  obtain ⟨r,lin⟩ := h.linear
  have cost (a : ℝ) (ha : 0 ≤ a) (hw : a ≤ W) :
      gap ⊤ (A ⊔ D a _) = a * r := by
    rw [cost_depth, lin, min_eq_left hw, max_eq_left ha]
  have : gap ⊤ ((tau t X).pull (A ⊔ D (s+t) _)) = gap ⊤ (A ⊔ D s _) := by
    rw [colength_pull, sup_assoc, sup_eq_right.mpr (D_anti (le_add_of_nonneg_left hs) _),
      cost _ (add_nonneg hs ht) hle, cost _ ht (by linarith), cost _ hs (by linarith)]
    ring
  simp only [gap, top_inf_eq, sub_right_inj] at this
  symm
  exact eq_of_le_of_rk_ge ((Mor.gc _ _ _).mp (push_slice A hs ht)) this.le

end

variable {I : Type} {U : UFrame I} {g : I → Gear}
variable {S : Type*} {B : ∀ i, (g i).N}

namespace Crate

open Combinatorics.Langlands

variable (p : Crate U g S B)

def pull (t : ℝ) (E : Plate g B) : Plate g B :=
  fun i => (tau ((p.stall i).width * t) _).pull (E i)

def push (t : ℝ) (E : Plate g B) : Plate g B :=
  fun i => (tau ((p.stall i).width * t) _).push (E i)

lemma adjoint (E F : Plate g B) (t : ℝ) :
    p.Below (p.push t E) F ↔ p.Below E (p.pull t F) := by
  unfold Below pull push
  simp only [Mor.gap_gc]

variable {p} {E : Plate g B} {a : S → ℝ} {t : ℝ}

lemma Pays.push (h : p.Pays a E) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    p.Pays (fun x => a x + t) (p.push t E) := by
  intro n ε he
  filter_upwards [h n ε he] with i hi x hx
  have step : (tau ((p.stall i).width * t) _).push ((p.stall i).bill a x) ≤
      (p.stall i).bill (fun x => a x + t) x := by
    unfold Stall.bill Stall.slice
    rw [mul_add]
    have hw := (p.stall i).width_pos.le
    exact push_slice _ (mul_nonneg hw (ha _)) (mul_nonneg hw ht)
  exact (gap_anti_right step _).trans (((tau _ _).gap_push _ _).trans (hi x hx))

lemma Pays.pull (h : p.Pays (fun x => a x + t) E)
    (hp : p.Healthy) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (r : p.Room (fun x => a x + t)) : p.Pays a (p.pull t E) := by
  obtain ⟨_,u,hu,le⟩ := r
  intro n ε he
  obtain ⟨_,b⟩ := hp.bound n
  filter_upwards [h n ε he,b,hu.2] with i hi hb hui x hx
  have step : (tau ((p.stall i).width * t) _).pull ((p.stall i).bill (fun x => a x + t) x) =
      (p.stall i).bill a x := by
    unfold Stall.bill Stall.slice
    rw [mul_add]
    have hw := (p.stall i).width_pos.le
    apply pull_slice _ (mul_nonneg hw (ha _)) (mul_nonneg hw ht) (hb x hx).1
    rw [← mul_add]
    exact (mul_le_mul_of_nonneg_left (le _) hw).trans hui
  rw [← step]
  exact ((tau _ _).gap_pull _ _).trans (hi x hx)

lemma Full.pull (h : p.Full (fun x => a x + t) E)
    (hp : p.Healthy) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (r : p.Room (fun x => a x + t)) : p.Full a (p.pull t E) :=
  ⟨h.pays.pull hp ha ht r,
    fun _ g => (p.adjoint ..).mp (h.spans _ (g.push ha ht))⟩

lemma Below.sup_right {F : Plate g B} (h : p.Below E F) (K : Plate g B) :
    p.Below (E ⊔ K) (F ⊔ K) := by
  rw [below_iff] at *
  intro ε he
  filter_upwards [h ε he] with i hi
  apply le_trans (div_le_div_of_nonneg_right _ (p.cash_pos i).le) hi
  simpa using gap_sup₂ (E i) (K i) (F i) (K i)

variable {K : Plate g B} {r : ℝ}

lemma Special.shallow (s : p.Special K r) (ht : p.Deep t)
    (ha : p.Room a) (h : p.Full a E) (lo : ∀ x, t ≤ a x) :
    p.Full (fun _ => t) (E ⊔ p.slice t) :=
  ⟨(h.pays.anti (b := fun _ => t) lo).sup (p.pays_slice t),
    fun _ g => ((s.slice_full ht).spans _ g).trans ((h.spans _ (s.ker_pays ha)).sup_right _)⟩

lemma Special.value_shift (s : p.Special K r)
    (ha : p.Room a) (ht : p.Deep t) (hb : p.Room (fun x => a x + t)) :
    p.value (fun x => a x + t) = p.value a + t*r := by
  obtain ⟨E,h,_⟩ := s.healthy.exists_full hb
  have c := (h.pull s.healthy ha.1 ht.1 hb).limit s.healthy ha
  have d := (s.shallow ht hb h (fun x => le_add_of_nonneg_left (ha.1 x))).limit
    s.healthy ⟨fun _ => ht.1,t,ht,fun _ => le_rfl⟩
  rw [s.value ht] at d
  refine tendsto_nhds_unique (h.limit s.healthy hb) ((c.add d).congr fun i => ?_)
  rw [cost, cost, cost, pull, colength_pull, sub_div]
  change _ - gap ⊤ (E i ⊔ p.slice t i) / _ + _ = _
  rw [Pi.sup_apply, sub_add_cancel]

end Crate
end OAI.NumberTheory.Langlands.LatticeModifications.Epic
