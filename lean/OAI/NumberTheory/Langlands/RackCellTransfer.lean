module

public import OAI.NumberTheory.Langlands.Slot
public import OAI.NumberTheory.Langlands.Rack.NatTransfer
import OAI.NumberTheory.Langlands.Words
import OAI.NumberTheory.Langlands.HasBound.Bounded

/-!
# Natural transfers on cells

A transfer on all FB rows induces transfer on each cell.
It respects integrality of arrows: for an arrow integral on
the bases, use coordinates and the shear compatibility.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac NNReal
open LForm

universe u v
variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  {P Q R : FG C} {L : LForm P} {M : LForm Q} {A B : Row (FB C)}

local notation "S" => FB.system C

omit [LocalCore C] [SemTensor C] [TailTensor C] in
private theorem shear_sum (x : CForm P) (y : CForm Q) (f : Mor P Q) :
    CForm.reframe (bip.shear f) (CForm.sum x y) = CForm.sum x y ↔
      CForm.Integral x y f := by
  rw [CForm.reframe_eq]
  have iff' (g : Mor P Q) :
      CForm.Integral (CForm.sum x y) (CForm.sum x y) (bip.shear g).hom ↔
        CForm.Integral x y g := by
    rw [CForm.integral_to_sum, CForm.integral_from_sum, CForm.integral_from_sum]
    simp [Mor.seq_add, CForm.integral_zero, CForm.integral_aid]
  rw [iff', show (bip.shear f).inv = (bip.shear (-f)).hom from rfl, iff']
  exact and_iff_left_of_imp (·.neg)

omit [LocalCore C] [SemTensor C] [TailTensor C] in
private theorem shear_gen {X Y : FB C} (f : Mor X Y) :
    (gen C).iso (bip.shear f) = bip.shear ((gen C).map f) := by
  apply IsoA.ext
  simp only [AF.iso, bip.shear, bip.lift, AF.map_add, AF.map_seq]
  rfl

namespace Rack.NatTransfer

open Geometry.Langlands

variable [LMS.CompletionTheory.{u}] {Ω : Type v} {J : JensenTest Ω} (T : NatTransfer J (FB.system C))

theorem integral_place (a : L.Coord A) (b : M.Coord B) {f : Mor P Q} (hf : L.Integral M f)
    {x : Ω → S A} {y : Ω → S B} (bx : HasBound x) (by' : HasBound y)
    (h : ∀ t, CForm.Integral (a.place (x t)).val (b.place (y t)).val f) :
    CForm.Integral (a.place (T.map A x)).val (b.place (T.map B y)).val f := by
  obtain ⟨g,hg⟩ := (a.toChart.integral_iff b.toChart _).mp hf
  have d : A.Same B := Subsingleton.elim _ _
  let e : d.sum.Iso d.sum := .shear d g
  have aux (u : S A) (v : S B) :
      CForm.Integral (a.place u).val (b.place v).val f ↔
        (S).act e ((S).sum d u v) = (S).sum d u v := by
    rw [Coord.val_place, Coord.val_place, CForm.integral_from_reframe,
      CForm.integral_to_reframe, ← hg, Mor.seq_assoc, b.iso.hom_inv, Mor.seq_aid]
    have inj : Function.Injective (fun z => (d.sum.asCell z).val) :=
      fun _ _ h => d.sum.asCell.injective (EBT.Cell.ext h)
    rw [← inj.eq_iff, Row.val_asCell_act, Row.val_asCell_sum,
      show e.toIsoA = bip.shear g from rfl, shear_gen]
    exact (shear_sum ..).symm
  rw [aux, ← T.sum d bx by', ← T.act e (bx.lmsSum d by')]
  exact congrArg _ (funext fun t => (aux ..).mp (h t))

private def via (a : L.Coord A) (x : Ω → Cell L) :=
  a.place (T.map A (fun t => a.place.symm (x t)))

variable {x : Ω → Cell L} {y : Ω → Cell M}

private theorem integral_via (a : L.Coord A) (b : M.Coord B)
    {f : Mor P Q} (hf : L.Integral M f) (bx : HasBound x) (by' : HasBound y)
    (h : ∀ t, CForm.Integral (x t).val (y t).val f) :
    CForm.Integral (T.via a x).val (T.via b y).val f :=
  T.integral_place a b hf (bx.afterLip a.lip_symm_place) (by'.afterLip b.lip_symm_place)
    (fun t => by simpa using h t)

private def transferVia (a : L.Coord A) : Transfer J (Cell L) where
  toFun := T.via a
  map_const z := by simp [via]
  gap_le {x y} bx by' := by
    have h := (T.map A).gap_le (bx.afterLip a.lip_symm_place) (by'.afterLip a.lip_symm_place)
    have h' := mul_le_mul_of_nonneg_left h A.dim_pos.le
    rw [← a.gap_place, ← Mean.const_mul] at h'
    simpa only [via, ← a.gap_place, OrderIso.apply_symm_apply] using h'
  rank {x} bx := by
    rw [via, Coord.rk_place, (T.map A).rank (bx.afterLip a.lip_symm_place), ← Mean.const_mul]
    simp only [← a.rk_place, OrderIso.apply_symm_apply]
  map_shift {x} bx {h} hh := by
    have sh (z : Cell L) (t : ℝ) :
        a.place.symm (BT.shift z t) = BT.shift (a.place.symm z) t :=
      a.place.injective (by simp [a.place_shift])
    unfold via
    simp only [sh, (T.map A).map_shift (bx.afterLip a.lip_symm_place) hh, a.place_shift]

variable [FBComplement C]

-- Put the cell into a row alongside 0 on its complement.
private theorem extend (x : Ω → Cell L) : ∃ z : Cell L, ∃ (Q : FG C) (M : LForm Q)
    (A : Row (FB C)) (a : (M.sum L).Coord A),
    z = Cell.eject (T.transferVia a (fun t => Cell.sum 0 (x t))) := by
  obtain ⟨_, _, _, ⟨a⟩⟩ := L.slot
  exact ⟨_, _, _, _, a, rfl⟩

private def raw (x : Ω → Cell L) := (T.extend x).choose

private theorem raw_const (z : Cell L) : T.raw (fun _ => z) = z := by
  unfold raw
  obtain ⟨_, _, _, _, h⟩ := (T.extend (fun _ => z)).choose_spec
  rw [h, Transfer.map_const, Cell.eject_sum]

-- One-sided descent from each coordinate row used as source to each raw target.
private theorem integral_right (a : L.Coord A) {f : Mor P Q} (hf : L.Integral M f)
    (bx : HasBound x) (by' : HasBound y)
    (h : ∀ t, CForm.Integral (x t).val (y t).val f) :
    CForm.Integral (T.transferVia a x).val (T.raw y).val f := by
  unfold raw
  obtain ⟨_, N, _, b, e⟩ := (T.extend y).choose_spec
  rw [e, Cell.val_eject]
  have k := T.integral_via a b (hf.seq (integral_inr ..)) bx
    (by'.afterLip (Cell.iso_slot (0 : Cell N)).lipschitzWith)
    (fun t => (h t).seq (CForm.integral_inr ..))
  have k' := k.seq (CForm.integral_project_self (bip.short_inl ..).epic _)
  rw [Mor.seq_assoc, bip.inr_snd, Mor.seq_aid] at k'
  exact k'

private theorem integral_raw {f : Mor P Q} (hf : L.Integral M f)
    (bx : HasBound x) (by' : HasBound y)
    (h : ∀ t, CForm.Integral (x t).val (y t).val f) :
    CForm.Integral (T.raw x).val (T.raw y).val f := by
  obtain ⟨_, N, _, a, e⟩ := (T.extend x).choose_spec
  rw [raw, e, Cell.val_eject, CForm.integral_project]
  exact T.integral_right a ((integral_snd ..).seq hf)
    (bx.afterLip (Cell.iso_slot (0 : Cell N)).lipschitzWith) by'
    (fun t => (CForm.integral_snd ..).seq (h t))

private theorem raw_eq (a : L.Coord A) (bx : HasBound x) :
    T.raw x = T.transferVia a x := by
  apply le_antisymm <;> rw [← EBT.Cell.val_le, ← CForm.integral_aid]
  · obtain ⟨_, N, _, b, e⟩ := (T.extend x).choose_spec
    rw [raw, e, Cell.val_eject, CForm.integral_project, Mor.seq_aid]
    exact T.integral_via b a (integral_snd ..)
      (bx.afterLip (Cell.iso_slot (0 : Cell N)).lipschitzWith) bx
      (fun _ => CForm.integral_snd ..)
  · exact T.integral_right a L.integral_aid bx bx (fun _ => (CForm.integral_aid ..).mpr le_rfl)

private theorem raw_sum (bx : HasBound x) (by' : HasBound y) :
    T.raw (fun t => Cell.sum (x t) (y t)) = Cell.sum (T.raw x) (T.raw y) := by
  have b := (bx.prodMk by').afterLip Cell.lip_sum
  apply le_antisymm <;> rw [← EBT.Cell.val_le, Cell.val_sum, ← CForm.integral_aid]
  · rw [CForm.integral_to_sum, Mor.aid_seq, Mor.aid_seq]
    exact ⟨T.integral_raw (integral_fst ..) b bx (fun t => CForm.integral_fst ..),
      T.integral_raw (integral_snd ..) b by' (fun t => CForm.integral_snd ..)⟩
  · rw [CForm.integral_from_sum, Mor.seq_aid, Mor.seq_aid]
    exact ⟨T.integral_raw (integral_inl ..) bx b (fun t => CForm.integral_inl ..),
      T.integral_raw (integral_inr ..) by' b (fun t => CForm.integral_inr ..)⟩

private theorem via_sum (a : (L.sum M).Coord A) (bx : HasBound x) (by' : HasBound y) :
    T.transferVia a (fun t => Cell.sum (x t) (y t)) = Cell.sum (T.raw x) (T.raw y) := by
  rw [← T.raw_eq a ((bx.prodMk by').afterLip Cell.lip_sum), T.raw_sum bx by']

private theorem via_slot (a : (M.sum L).Coord A) (bx : HasBound x) :
    T.transferVia a (fun t => Cell.sum 0 (x t)) = Cell.sum 0 (T.raw x) := by
  rw [T.via_sum a (HasBound.const _) bx, T.raw_const]

/-- Transfer on cells induced by row transfer. -/
@[no_expose] def cell (L : LForm P) : Transfer J (Cell L) where
  toFun := T.raw
  map_const := T.raw_const
  gap_le {x y} bx by' := by
    obtain ⟨_, M, _, ⟨a⟩⟩ := L.slot
    have l := (Cell.iso_slot (M := L) (0 : Cell M)).lipschitzWith
    simpa [T.via_slot a bx, T.via_slot a by', Cell.gap_sum] using
      (T.transferVia a).gap_le (bx.afterLip l) (by'.afterLip l)
  rank bx := by
    obtain ⟨_, M, _, ⟨a⟩⟩ := L.slot
    simpa only [T.via_slot a bx, Cell.rk_slot] using
      (T.transferVia a).rank (bx.afterLip (Cell.iso_slot (0 : Cell M)).lipschitzWith)
  map_shift bx _ hh := by
    obtain ⟨_, M, _, ⟨a⟩⟩ := L.slot
    have bh := J.bounded hh
    have e := (T.transferVia a).map_shift (bx.afterLip (Cell.iso_slot (0 : Cell M)).lipschitzWith) hh
    rw [T.via_slot a bx] at e
    simp only [← Cell.sum_shift] at e
    rw [T.via_sum a ((HasBound.const _).btShift bh) (bx.btShift bh)] at e
    simpa using congrArg Cell.eject e

theorem cell_eq (a : L.Coord A) (bx : HasBound x) :
    T.cell L x = a.place (T.map A (fun t => a.place.symm (x t))) :=
  T.raw_eq a bx

theorem exists_cell (L : LForm P) : ∃ D : Transfer J (Cell L),
    ∀ {A} (a : L.Coord A) {x}, HasBound x →
      D x = a.place (T.map A (fun t => a.place.symm (x t))) := ⟨_, fun a _ bx => T.cell_eq a bx⟩

theorem cell_place (a : L.Coord A) {u : Ω → S A} (bu : HasBound u) :
    T.cell L (fun t => a.place (u t)) = a.place (T.map A u) := by
  rw [T.cell_eq a (bu.afterLip a.lip_place)]
  simp

theorem integral_cell {f : Mor P Q} (hf : L.Integral M f)
    (bx : HasBound x) (by' : HasBound y)
    (h : ∀ t, CForm.Integral (x t).val (y t).val f) :
    CForm.Integral (T.cell L x).val (T.cell M y).val f := T.integral_raw hf bx by' h

theorem cell_sum (bx : HasBound x) (by' : HasBound y) :
    T.cell _ (fun t => Cell.sum (x t) (y t)) = Cell.sum (T.cell L x) (T.cell M y) := T.raw_sum bx by'

theorem cell_reframe (e : IsoA P Q) (bx : HasBound x) :
    T.cell _ (fun t => Cell.reframe e (x t)) = Cell.reframe e (T.cell L x) := by
  have b := bx.afterLip (Cell.isometry_reframe e).lipschitzWith
  symm
  apply EBT.Cell.ext
  rw [Cell.val_reframe, CForm.reframe_eq]
  exact ⟨T.integral_cell (integral_reframe ..) bx b (fun t => CForm.integral_reframe ..),
    T.integral_cell (integral_reframe_inv ..) b bx (fun t => CForm.integral_reframe_inv ..)⟩

theorem le_cell_project {p : Mor P Q} (hp : p.Epic) (bx : HasBound x) :
    Cell.project hp (T.cell L x) ≤ T.cell _ (fun t => Cell.project hp (x t)) :=
  (CForm.project_le hp).mpr (T.integral_cell (project_integral ..) bx
    (bx.afterLip (Cell.lip_project hp)) (fun _ => CForm.integral_project_self ..))

theorem cell_restrict_le {i : Mor P Q} (hi : i.Monic) (by' : HasBound y) :
    T.cell _ (fun t => Cell.restrict hi (y t)) ≤ Cell.restrict hi (T.cell M y) :=
  (CForm.le_restrict hi).mpr (T.integral_cell (restrict_integral ..)
    (by'.afterLip (Cell.lip_restrict hi)) by' (fun _ => CForm.integral_restrict_self ..))

open EBT.Cell
open Finish

variable {N : LForm P}

private theorem cell_rebase_of_le (s : EBT.Same (Finish.mk L) (Finish.mk N))
    (hle : L ≤ N) (bx : HasBound x) :
    T.cell N (fun t => rebase s (x t)) = rebase s (T.cell L x) := by
  have b := bx.afterLip (isometry_rebase s).lipschitzWith
  have e (z : Cell L) : rk (rebase s z) = rk z + rk (rebase s 0) := by
    apply sub_eq_iff_eq_add.mp
    rw [← gap_sub_gap, gap_rebase, gap_rebase, gap_sub_gap, EBT.Cell.rk_zero, sub_zero]
  symm
  apply eq_of_le_of_rk_ge
  · rw [← EBT.Cell.val_le, ← CForm.integral_aid, val_rebase]
    exact T.integral_cell ((le_iff ..).mp hle) bx b (fun t => (CForm.integral_aid ..).mpr le_rfl)
  · rw [e, (T.cell L).rank bx, (T.cell N).rank b]
    rw [funext (fun t => e (x t)), Mean.add, Mean.const]

theorem cell_rebase (s : EBT.Same (Finish.mk L) (Finish.mk N)) (bx : HasBound x) :
    T.cell N (fun t => rebase s (x t)) = rebase s (T.cell L x) := by
  have b := bx.afterLip (isometry_rebase s).lipschitzWith
  have r : EBT.Same (Finish.mk N) (Finish.mk (L ⊔ N)) := by
    simpa using (s.sup (EBT.Same.refl (Finish.mk N))).symm
  apply (rebase r).injective
  rw [← T.cell_rebase_of_le r le_sup_right b]
  exact T.cell_rebase_of_le (s.trans r) le_sup_left bx

theorem val_cell_eq {z : Ω → Cell N} (bx : HasBound x) (h : ∀ t, (x t).val = (z t).val) :
    (T.cell L x).val = (T.cell N z).val := by
  have s : EBT.Same (Finish.mk L) (Finish.mk N) :=
    (x J.center).same.symm.trans (by rw [h]; exact (z J.center).same)
  rw [show z = fun t => rebase s (x t) from funext fun _ => EBT.Cell.ext (h _).symm,
    T.cell_rebase s bx]
  rfl

theorem reframe_val_cell (e : IsoA P Q) (bx : HasBound x)
    (h : ∀ t, CForm.reframe e (x t).val = (y t).val) :
    CForm.reframe e (T.cell L x).val = (T.cell M y).val := by
  rw [← Cell.val_reframe, ← T.cell_reframe e bx]
  exact T.val_cell_eq (bx.afterLip (Cell.isometry_reframe e).lipschitzWith) h

end Rack.NatTransfer
end OAI.NumberTheory.Langlands
