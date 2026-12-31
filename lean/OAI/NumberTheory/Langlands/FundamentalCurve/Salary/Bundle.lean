module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Salary.Invoice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Slice
public import OAI.NumberTheory.Langlands.Meter.Basic
import OAI.NumberTheory.Langlands.Meter.Cell
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Tile
import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Foil

/-!
# Column assembly on invariant events
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Salary

open MeasureTheory Down Spindle ED
open scoped Ac

variable {G : Ac} [Abel G] [Measured G] {J : Type} {S : Atelier G J}
  [Division] {d : Type} [Fintype d] {A : Diagram d G}
  {F : Cloth S A} [F.Still]
variable {Ω : Type} [MeasurableSpace Ω] {Λ : Type}

variable (m : Meter F.Pool Ω) (l : Ω → Λ)

def bin (l : Ω → Λ) (j : Λ) := {x | l x = j}

/-- Objects, models, arrows on the tag slices. -/
abbrev cutFamily (j) := (m.cell (bin l j)).flat.toInvariant
abbrev parcel (j) := (cutFamily m l j).slice
abbrev route (j) := (cutFamily m l j).inc 0
abbrev stall (j) := F.slice (cutFamily m l j)

def boxMap (c : Col) (j) :
    Mor (c.eval (parcel m l j 0)) (c.eval (A 0)) :=
  (c.pack _).map (c.pack _) (route m l j)

lemma box_sound (c) (j) :
    S.Sound (S.col c ((stall m l j).m 0)) (S.col c (F.m 0)) (boxMap m l c j) :=
  (S.col_tray ..).map (S.col_tray ..) (F.slice_sub _ _).good

variable [Fintype Λ]

/-- Assemble column cuts. -/
def bundle (c : Col)
    (U : ∀ j, Sb (c.eval (parcel m l j 0))) :
    Sb (c.eval (A 0)) :=
  Finset.univ.sup fun j ↦ (boxMap m l c j).push (U j)

variable {l} (hl : ∀ j, MeasurableSet (bin l j))

include hl in
lemma routes_range :
    Finset.univ.sup (fun j ↦ (route m l j).range) = ⊤ := by
  classical
  have aux (s : Finset Λ) : MeasurableSet {x | l x ∈ s} ∧
      s.sup (fun j ↦ (route m l j).range) = m.cell {x | l x ∈ s} 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [show {x | l x ∈ insert j s} = bin l j ∪ {x | l x ∈ s} by ext; simp [bin]]
      refine ⟨(hl j).union ih.1, ?_⟩
      rw [Finset.sup_insert, ih.2, m.cell_union (hl j) ih.1]
      exact congrArg (· ⊔ _) ((cutFamily m l j).inc_range 0)
  simpa using (aux Finset.univ).2

omit [Division] [Fintype Λ] [MeasurableSpace Ω] in
lemma bins_disjoint (l : Ω → Λ) : Pairwise (Function.onFun Disjoint (bin l)) :=
  fun _ _ n ↦ Set.disjoint_left.mpr fun _ a b ↦ n (a.symm.trans b)

omit [Division] [Fintype Λ] [MeasurableSpace Ω] in
lemma bins_total (l : Ω → Λ) : ⋃ j, bin l j = Set.univ := by ext; simp [bin]

include hl in
lemma routes_mass :
    ∑ j, len G (parcel m l j 0) = len G (A 0) := by
  have a := measureReal_iUnion_fintype (μ := m.measure) (bins_disjoint l) hl
  rw [bins_total] at a
  have eq (s : Set Ω) (h : MeasurableSet s) : m.measure.real s = rk (m.cell s 0) := by
    rw [m.measureReal_apply h, ← Cloth.Pool.rk_at _ 0, ← Cloth.Pool.rk_at ⊥ 0]
    rw [Cloth.Pool.bot_apply, Sb.rk_bot, sub_zero]
  simp_rw [eq _ MeasurableSet.univ, fun j ↦ eq _ (hl j)] at a
  rw [m.cell_univ, Cloth.Pool.top_apply, Sb.rk_eq, Length.sb_top] at a
  exact a.symm

include hl in
lemma routes_iso : (bipro.desc (route m l)).IsIso := by
  have r : (bipro.desc (route m l)).range = ⊤ := by
    apply top_unique
    conv_lhs => rw [← routes_range m hl]
    exact Finset.sup_le fun j _ ↦ (congrArg Mor.range
      (bipro.incl_desc (route m l) j)).ge.trans (Mor.range_seq_le ..)
  rw [(len_faithful G).isIso_iff, Length.rk, r, Length.sb_top,
    Length.apply_bipro, routes_mass m hl]
  exact ⟨rfl,rfl⟩

include hl in
lemma box_iso (c) : (bipro.desc (boxMap m l c)).IsIso := by
  exact Hull.encol_iso (X := fun j ↦ parcel m l j 0) (fun _ ↦ AF.id G) _
    (routes_iso m hl) c

include hl in
private lemma box_ranges (c) : Finset.univ.sup (fun j ↦ (boxMap m l c j).range) = ⊤ := by
  apply top_unique
  rw [← (box_iso m hl c).epic.range, ← Mor.push_top, ← Sb.prodPi_top,
    Mor.push_le_iff, Sb.prodPi_le_iff]
  intro j
  rw [← Mor.seq_pull,bipro.incl_desc,← Mor.push_le_iff,Mor.push_top]
  exact Finset.le_sup (f := fun j ↦ (boxMap m l c j).range) (Finset.mem_univ j)

omit [Division] in
private lemma col_zero (c : Col) {X : G} (x : S.M X) (h : S.d S.tr x ⊤ = 0) :
    S.d S.tr (S.col c x) ⊤ = 0 := by
  induction c with
  | zero =>
    have : (⊤ : Sb (0 : G)) = ⊥ := (len_faithful G).sb_eq_zero.mp (by simp)
    exact (congrArg (S.d S.tr S.nil) this).trans (S.d_bot ..)
  | one => exact h
  | plus c d a b => rw [Atelier.col,S.plus_top,a,b,zero_add]

include hl in
lemma bill_bundle [S.Tame] (c : Col) (t : Toll G) (k : J) (u : ℝ)
    {U V : ∀ j, Sb (c.eval (parcel m l j 0))} {W : Λ → Width d} {n : Λ → ℕ}
    (sale : ∀ j, (stall m l j).Sale (W j) (n j)
      (S.col c ((stall m l j).m 0)) (U j) (V j)) :
    bill (twist S t) k u (S.col c (F.m 0)) (bundle m l c U) (bundle m l c V)
    = ∑ j, n j • bill (twist S t) k u (F.m (W j)) ⊥ (m.cell (bin l j) (W j)) := by
  have le j : U j ≤ V j := by
    obtain ⟨_,_,_,_,_,_,_,s⟩ := sale j
    exact s.le
  refine (bill_sum k u t (box_sound m l c) (box_ranges m hl c) ?_ ?_ le).trans ?_
  · rw [← Length.apply_bipro]
    exact (len G).isIso (box_iso m hl c)
  · rw [col_zero c (F.m 0) (Cloth.Still.total ..)]
    exact Finset.sum_eq_zero fun j _ ↦ col_zero _ _
      ((F.slice_total ..).trans ((m.cell (bin l j)).flat.zero _))
  refine Finset.sum_congr rfl fun j _ ↦ (bill_sale k u (sale j) t).trans (congrArg _ ?_)
  have b := bill_sub k u (twist_sub t (F.slice_sub (cutFamily m l j) (W j)))
    (show (⊥ : Sb _) ≤ ⊤ from bot_le)
  rw [Mor.push_bot,Mor.push_top,Invariant.inc_range] at b
  exact b.symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Salary
