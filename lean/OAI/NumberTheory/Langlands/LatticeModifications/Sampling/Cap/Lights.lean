module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap.Loom
public import OAI.AlgebraicGeometry.Langlands.Berk.BoxModel
import OAI.AlgebraicGeometry.Langlands.Berk.BoxCurve
import OAI.NumberTheory.Langlands.BLine.DiskSup

/-!
# Warmth on circles and disks
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands.Affinoid

namespace Cap

open AlgebraicGeometry.Langlands ArithmeticGeometry.Langlands
open Silk

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] {r : ℕ}


open Berk Set Topology
variable {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]

variable (K) in
def unit : BLine.Disk K := ⟨0,1,one_pos,1,norm_one⟩

lemma neighborhood_curve (b : BLine.Box K) {s : Set (BLine K)}
    (hs : IsOpen s) (hb : b.set ⊆ s) :
    ∃ (A : AffinoidAlg K) (t : A) (c : BLine.Box K), IsCurve A ∧ BoxModel K t c ∧
      b.set ⊆ interior c.set ∧ ∀ x : A →ₐ[K] K, BLine.pt (x t) ∈ s := by
  obtain ⟨c,hc,h⟩ := b.exists_larger (fun _ h => hs.mem_nhds (hb h))
  obtain ⟨A,t,m,u⟩ := exists_box_curve c
  exact ⟨A,t,c,u,m,hc,fun x => h (line_pt t x ▸ m.mem _)⟩

lemma annulus_box {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (xa : ∃ x : K, ‖x‖ = a) (xb : ∃ x : K, ‖x‖ = b) :
    ∃ p : BLine.Box K, p.set = {x | x 0 ∈ Icc a b} := by
  let u : BLine.Disk K := ⟨0,a,ha,xa⟩
  let v : BLine.Disk K := ⟨0,b,ha.trans_le hab,xb⟩
  obtain ⟨p,-,-,e⟩ := BLine.Box.exists_of_holes v {u} (by simp [u,v,hab,(ha.trans_le hab).le])
  exact ⟨p, by rw [e]; ext; simp [u,v,and_comm]⟩

variable {ω s : ℝ} {v : Vec r K → ℝ}

lemma around_exp (x : Vec r K) (h : ∀ i, ‖x i‖ ∈ Ioo (Real.exp (-ω)) (Real.exp ω)) :
    Around ω x := by
  have pos (i) := (Real.exp_pos _).trans (h i).1
  refine ⟨fun i => norm_pos_iff.mp (pos i), fun i => ?_⟩
  rw [heights, abs_neg, abs_lt, Real.lt_log_iff_exp_lt (pos i), Real.log_lt_iff_lt_exp (pos i)]
  exact h i

private lemma Warm.adjust (h : Warm ω s v) (hw : 0 < ω)
    {x} (hx : Spin x) (i) (a : K) (ha : ‖a‖ = 1) {δ} (lt : v x < δ) :
    ∃ y, Spin y ∧ v y < δ ∧ ‖y i - a‖ < 1 ∧ ∀ j, j ≠ i → y j = x j := by
  have mid : 1 ∈ Ioo (Real.exp (-ω)) (Real.exp ω) := by simp [hw]
  obtain ⟨b,hb⟩ := annulus_box (K := K) one_pos le_rfl ⟨1,norm_one⟩ ⟨1,norm_one⟩
  obtain ⟨A,t,c,ca,m,hc,ht⟩ := neighborhood_curve b
    (isOpen_Ioo.preimage (BLine.continuous_eval 0)) (by
      rw [hb]
      exact fun y (hy : y 0 ∈ Icc _ _) => show y 0 ∈ Ioo (Real.exp (-ω)) (Real.exp ω) from
        (le_antisymm hy.1 hy.2) ▸ mid)
  rw [hb] at hc
  let l := Function.update (algebraMap K A ∘ x) i t
  have ar (z : A →ₐ[K] K) : Around ω (z ∘ l) := around_exp _ fun j => by
    by_cases e : j = i
    · have : BLine.pt (z t) 0 ∈ Ioo _ _ := ht z
      simpa [e,l] using this
    simp [l,e,hx j,hw]

  have : IsDedekindDomain A := ca.1
  let u z := -v (m.point z ∘ l)
  have hu : BLine.WPSHOn {y | y (unit K).c = (unit K).r} u :=
    (m.wpsh (h.curve l ar ca)).mono fun y (e : y 0 = 1) => hc ⟨e.ge,e.le⟩
  have ei (z) (hz : ‖z‖ = 1) : (m.point z ∘ l) i = z := by
    simp only [Function.comp_apply,l,Function.update_self]
    exact m.point_apply (interior_subset (hc (by simp [hz])))
  have ej (z j) (h : j ≠ i) : (m.point z ∘ l) j = x j := by simp [l,h]
  have e : m.point (x i) ∘ l = x := funext fun j => by
    by_cases h : j = i
    · subst j; exact ei _ (hx _)
    exact ej _ _ h
  have l0 : -δ < u (x i) := by simpa [u,e]
  obtain ⟨_,⟨z,hz,rfl⟩,lz,-⟩ :=
    (hu.isLUB_residue (a := a) (by simp [unit,ha])).exists_between
      (l0.trans_le (hu.isLUB_circle.1 ⟨_, by simp [unit,hx i],rfl⟩))
  have b : ‖z-a‖ < 1 := by rwa [← dist_eq_norm]
  have sz : ‖z‖ = 1 := by
    rw [← sub_add_cancel z a, NA.add_eq_right (b.trans_eq ha.symm), ha]
  refine ⟨_,fun j => ?_, neg_lt_neg_iff.mp lz,(ei z sz).symm ▸ b,ej z⟩
  by_cases h : j = i
  · rwa [h, ei _ sz]
  rw [ej _ _ h,hx j]

lemma Warm.low_any (h : Warm ω s v) (hw : 0 < ω)
    {x} (hx : Spin x) {δ} (lt : v x < δ) (y) (hy : Spin y) :
    ∃ z, Spin z ∧ v z < δ ∧ Blur z y := by
  suffices t : ∀ p : Finset (Fin r), ∃ z, Spin z ∧ v z < δ ∧
      ∀ i ∈ p, ‖z i - y i‖ < 1 by simpa [Blur] using t Finset.univ
  intro p
  induction p using Finset.induction_on with
  | empty => exact ⟨_,hx,lt,by simp⟩
  | insert i p hi ih =>
    obtain ⟨w,hw',lw,bw⟩ := ih
    obtain ⟨z,hz,lz,e,f⟩ := h.adjust hw hw' i _ (hy i) lw
    refine ⟨z,hz,lz, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact e
    rw [f _ (ne_of_mem_of_not_mem hj hi)]
    exact bw _ hj

lemma unit_interior {c : BLine.Box K} (i : (unit K).closed ⊆ interior c.set)
    {a : K} (ha : ‖a‖ ≤ 1) : BLine.pt a ∈ c.set :=
  interior_subset (i (by simpa [BLine.Disk.closed,unit]))

lemma tie {x y : Vec r K} (h : Blur y x) :
    ∃ (A : AffinoidAlg K) (t : A) (c : BLine.Box K) (m : BoxModel K t c) (l : Vec r A),
      IsCurve A ∧ (unit K).closed ⊆ interior c.set ∧
      (∀ z : A →ₐ[K] K, Blur (z ∘ l) x) ∧ m.point 0 ∘ l = x ∧ m.point 1 ∘ l = y := by
  let s := {z : BLine K | ∀ i, z 0 * ‖y i - x i‖ < 1}
  have hs : IsOpen s := by
    simp only [s,ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt ((BLine.continuous_eval 0).mul
      continuous_const) continuous_const)
  have hb : (unit K).box.set ⊆ s := fun _ hz i =>
    lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hz.1) (h i)
  obtain ⟨A,t,c,ca,m,hc,ht⟩ := neighborhood_curve _ hs hb
  rw [BLine.Disk.box_set] at hc
  let l i := t * algebraMap K A (y i - x i) + algebraMap K A (x i)
  refine ⟨A,t,c,m,l,ca,hc,fun z i => ?_, ?_, ?_⟩
  · simpa [l] using ht z i
  · ext i
    simp [l,m.point_apply (unit_interior hc (a := 0) (by simp))]
  · ext i
    simp [l,m.point_apply (unit_interior hc (a := 1) (by simp))]

lemma meet_disk {t : A} {c} (m : BoxModel K t c) (hc : (unit K).closed ⊆ interior c.set)
    {f g} (hf : WPSHOn (inner K A) f) (hg : WPSHOn (inner K A) g)
    (r : ℝ) (h : r < f (m.point 0) + g (m.point 1)) :
    ∃ z, r < f z + g z := by
  have F := (m.wpsh hf).mono hc
  have G := (m.wpsh hg).mono hc
  have lb : r < BLine.extend (fun z => (f ∘ m.point) z + (g ∘ m.point) z) (unit K).g := by
    have e : (unit K).g ∈ (unit K).closed := by simp [BLine.Disk.closed]
    rw [(F _ e).extend_add (G _ e)]
    exact h.trans_le (add_le_add
      (F.isLUB_closed.1 ⟨0, by simp [unit], rfl⟩)
      (G.isLUB_closed.1 ⟨1, by simp [unit], rfl⟩))
  obtain ⟨_,⟨a,-,rfl⟩,ha,-⟩ := (F.add G).isLUB_closed.exists_between lb
  exact ⟨m.point a, ha⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap
