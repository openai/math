module

public import OAI.Yamabe.Surgery.EulerCharacteristic.Valuation
public import OAI.Yamabe.Surgery.Pants.SurfaceTopology

namespace OAI

/-!
# Interior of a pair of pants

Three open edges and two open hexagons give cost -3+2=-1.
-/

set_option autoImplicit false

noncomputable section

namespace Yamabe.Surgery.EulerCharacteristic

open Set Function Metric Topology TopologicalSpace
open Klein Pants

local notation "B" => ℝ × ℝ

private def H : Set B := {x | ∀ i, q i x ∈ Ioo (-1) 1}

private def face (b : Bool) : Set Pants := panel b '' H

private def openSeam (i : Fin 3) : Set Pants := edge i ∩ interior core

private lemma Hsub : H ⊆ hex :=
  fun _ hx i => abs_le.mpr ⟨(hx i).1.le, (hx i).2.le⟩

private lemma HW : H ⊆ W :=
  Hsub.trans (hex_subset_half.trans half_subset_W)

private lemma Hcl : closure H ⊆ W :=
  (closure_minimal Hsub isCompact_hex.isClosed).trans
    (hex_subset_half.trans half_subset_W)

private lemma face_eulerValuation (b : Bool) : EulerValuation (face b) 1 := by
  have hc : Convex ℝ H := by
    intro x hx y hy r s hr hs hrs i
    rw [q_add, q_smul, q_smul]
    exact convex_Ioo _ _ (hx i) (hy i) hr hs hrs
  have ho : IsOpen H := by
    rw [H, ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (continuous_q i))
  have hn : (interior H).Nonempty := by
    rw [ho.interior_eq]
    exact ⟨0, fun i => by rw [q_zero]; norm_num⟩
  have hh := EulerValuation.convex_body hc hn (isCompact_hex.isBounded.subset Hsub)
  rw [ho.interior_eq, Module.finrank_prod, Module.finrank_self] at hh
  exact hh.image ((continuousOn_panel b).mono Hcl)
    (fun _ hx _ hy => fun he => injOn_panel b (HW hx) (Hcl hy) he)

private def line (i : Fin 3) (t : ℝ) : B :=
  if i = 0 then (-1, t)
  else if i = 1 then (1 - t, -1)
  else (t, 1 - t)

private lemma q_line (i : Fin 3) (t : ℝ) :
    q i (line i t) = -1 ∧ q (i + 1) (line i t) = t ∧ q (i - 1) (line i t) = 1 - t := by
  fin_cases i <;> simp [line, q, show (0:Fin 3)-1 = 2 from rfl,
    show (1:Fin 3)+1 = 2 from rfl, show (2:Fin 3)+1 = 0 from rfl,
    show (2:Fin 3)-1 = 1 from rfl]
  ring

private lemma three : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i - 1 := by decide

private lemma line_lt (i : Fin 3) {t : ℝ} (ht : t ∈ Ioo 0 1) (j : Fin 3) :
    -1 ≤ q j (line i t) ∧ q j (line i t) < 1 := by
  obtain ⟨hl, hu⟩ := ht
  obtain ⟨h, hn, hp⟩ := q_line i t
  rcases three i j with hj | hj | hj
  · rw [hj, h]; norm_num
  · rw [hj, hn]; constructor <;> linarith
  · rw [hj, hp]; constructor <;> linarith

private lemma openSeam_line (i : Fin 3) (x : Pants) (h : x ∈ openSeam i) :
    ∃ t ∈ Ioo (0 : ℝ) 1, x.coordinate = line i t := by
  have he : q i x.coordinate = -1 := h.1
  have hn := mem_interior_core.mp h.2 (i + 1)
  have hp := mem_interior_core.mp h.2 (i - 1)
  have hs := q_sum i x.coordinate
  refine ⟨q (i + 1) x.coordinate, ⟨by linarith, hn⟩, q_ext ?_⟩
  intro j
  obtain ⟨hi, hn', hp'⟩ := q_line i (q (i + 1) x.coordinate)
  rcases three i j with hj | hj | hj
  · rw [hj, hi, he]
  · rw [hj, hn']
  · rw [hj, hp']; linarith

private lemma openSeam_eulerValuation (i : Fin 3) : EulerValuation (openSeam i) (-1) := by
  have cl : Continuous (line i) := by
    unfold line
    split_ifs <;> fun_prop
  let u := Ioo (0 : ℝ) 1
  have hh : MapsTo (line i) u hex :=
    fun t ht j => abs_le.mpr ⟨(line_lt i ht j).1, (line_lt i ht j).2.le⟩
  have hw : MapsTo (line i) (closure u) W :=
    (hh.closure_left cl isCompact_hex.isClosed).mono_right
      (hex_subset_half.trans half_subset_W)
  have hei : (panel false ∘ line i) '' u = openSeam i := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      have hx := hw (subset_closure ht)
      exact ⟨(panel_edge_iff _ hx i).mpr (q_line i t).1,
        (panel_interior_core_iff _ hx).mpr (fun j => (line_lt i ht j).2)⟩
    · intro x hx
      obtain ⟨t, ht, he⟩ := openSeam_line i x hx
      exact ⟨t, ht, (congr_arg (panel false) he.symm).trans
        (panel_pt (edge_subset_side i false hx.1))⟩
  rw [← hei]
  refine (EulerValuation.interval zero_lt_one).image ((continuousOn_panel _).comp cl.continuousOn hw) ?_
  intro t ht s hs he
  have hline := injOn_panel false (hw (subset_closure ht)) (hw hs) he
  exact (q_line i t).2.1.symm.trans
    ((congr_arg (q (i + 1)) hline).trans (q_line i s).2.1)

private lemma cover :
    (⋃ i, openSeam i) ∪ (⋃ b, face b) = interior core := by
  refine Subset.antisymm (union_subset
    (iUnion_subset fun _ => inter_subset_right)
    (iUnion_subset fun b => ?_)) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact (panel_interior_core_iff b (HW hx)).mpr (fun i => (hx i).2)
  · intro a ha
    by_cases he : ∃ i, q i a.coordinate = -1
    · obtain ⟨i, hi⟩ := he
      exact Or.inl (mem_iUnion.mpr ⟨i, hi, ha⟩)
    have hx : a.coordinate ∈ H := fun i =>
      ⟨(a.coordinate_mem.2 i).lt_of_ne' (fun h => he ⟨i, h⟩), mem_interior_core.mp ha i⟩
    obtain ⟨b, hb⟩ := exists_side a
    exact Or.inr (mem_iUnion.mpr ⟨b, a.coordinate, hx, panel_pt hb⟩)

private lemma face_side (b : Bool) : face b ⊆ side b := by
  rintro _ ⟨x, hx, rfl⟩
  exact panel_mem_side b (hex_subset_half (Hsub hx))

private lemma face_no_edge {b : Bool} {a : Pants} (ha : a ∈ face b) (i : Fin 3) :
    a ∉ edge i := by
  obtain ⟨x, hx, rfl⟩ := ha
  exact fun he => (hx i).1.ne' ((panel_edge_iff _ (HW hx) _).mp he)

public theorem pants : EulerValuation (interior Pants.core) (-1) := by
  have ecol (i : Fin 3) : closure (openSeam i) ⊆ edge i :=
    closure_minimal inter_subset_left (isClosed_edge _)
  have ears : EulerValuation (⋃ i, openSeam i) (-3) := by
    have h := EulerValuation.iUnion openSeam _ openSeam_eulerValuation (fun i _ hij =>
      (disjoint_edge hij).mono (ecol i) inter_subset_left)
    norm_num at h
    exact h
  have faces : EulerValuation (⋃ b, face b) 2 := by
    have d : Pairwise (fun b c => Disjoint (closure (face b)) (face c)) := by
      intro b c h
      rw [disjoint_left]
      have hbc : b = !c := by cases b <;> cases c <;> first | rfl | contradiction
      intro x hx hy
      have hb := closure_minimal (face_side b) (isClosed_side b) hx
      rw [hbc] at hb
      obtain ⟨i, hi⟩ := (side_other (face_side c hy)).mp hb
      exact face_no_edge hy i hi
    simpa using EulerValuation.iUnion face _ face_eulerValuation d
  rw [← cover]
  refine ears.union faces ?_
  rw [closure_iUnion_of_finite, disjoint_left]
  intro x hx hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨b, hb⟩ := mem_iUnion.mp hy
  exact face_no_edge hb i (ecol i hi)

end Yamabe.Surgery.EulerCharacteristic

end

end OAI
