module

public import OAI.NumberTheory.Langlands.LatticeModifications.Littoral.Law
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Torch
public import OAI.NumberTheory.Langlands.Cube.Total
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
import OAI.NumberTheory.Langlands.Cube.LayerEff
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.FullTestSlot
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Foiled
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Pulse

/-!
# Simultaneous width gains; positivity even with arbitrary year re-tagging
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Supply Cube Filter Topology

variable {I : Type} {M : Machine I} {S : Stock M} {n : ℕ} {c : Convoy M Idle n}

private lemma everyHop {U : UFrame I} (P : ∀ i, Hop M i n → Prop)
    (h : ∀ m, c.Selects U m → ∀ᶠ i in U.f, P i (m i)) :
    ∀ᶠ i in U.f, ∀ k, P i (c.hop i k) := by
  classical
  let Q i := ∃ k, ¬ P i (c.hop i k)
  let m : Motion M n := fun i =>
    if q : Q i then c.hop i q.choose else ⟨0,0, fun _ {_ _} _ => 0⟩
  by_contra bad
  have a : ∀ᶠ i in U.f, Q i :=
    (Ultrafilter.eventually_not.mpr bad).mono fun _ b => not_forall.mp b
  have s : c.Selects U m :=
    a.mono fun _ q => ⟨q.choose, by simp only [m, dite_eq_left q]⟩
  obtain ⟨i, q, yes⟩ := (a.and (h m s)).exists
  rw [show m i = _ from dite_eq_left q] at yes
  exact q.choose_spec yes

def Gains (F : Face) (t : Col → ℚ) (W : Set (Col → ℚ)) {i} (h : Hop M i n) : Prop :=
  ∃ Y : Fin n → Tokens,
    Pairwise (fun j l => Disjoint (Y j) (Y l)) ∧
    (∀ j, F.supports (Y j).width ∧ t ≤ (Y j).width ∧ (Y j).width ∈ W) ∧
    ∀ v, h.gain v = deg ((Finset.univ.filter (fun j => v j = true)).biUnion Y)

/-- Each row indeed inserts disjoint words; widths approach from above uniformly. -/
theorem Cast.gains (p : S.Cast c) {W} (w : W ∈ 𝓝 c.fee.width) :
    ∀ᶠ i in S.U.f, ∀ k, Gains S.F c.fee.width W (c.hop i k) := by
  refine everyHop (fun _ => Gains _ _ _) ?_
  intro m sel
  obtain ⟨y, Y, a, -⟩ := p.motion m sel
  have b : Approaches S.U S.F y c.fee.width := a.approaches
  filter_upwards [a.disj, eventually_all.mpr a.pay, b.current, b.le, b.tendsto.eventually w, a.gain]
    with i d g z l t e
  exact ⟨fun j => Y j i, d, fun j => by rw [g j]; exact ⟨z, l, t⟩, e⟩

/-- A vacuum prescription at any Strict zero-label word. Gives support on the pulse,
Cast on every use, and Runs on unit base. As in `Word.pulse` (which continues to
invertibility), made available as standalone statement for interpreting prescriptions. -/
theorem vacuum (p : Littoral.Press S.w S.v) (b : S.E.Basic) (a : S.Ideal)
    {Y} (u : S.Used Y) (policy : S.policy Y)
    (r : Approaches S.U S.F (fun i => (Y i).width) 0) :
    let x : Entry I Idle := {(0 : Entry I Idle) with year := fun i => (Y i).width}
    ∃ g : Pulse M Y, (Pulse.shot g).Uses S.U S.w.region ∧
      (∀ q, S.Cast ⟨q,x,fun i _ => Pulse.motion g i⟩) ∧
      S.book.Runs (Convoy.board ⟨1,x,fun i _ => Pulse.motion g i⟩) := by
  intro x
  let w : S.Word := ⟨⟨⟨Y,x⟩,⟨r,.of_forall fun _ => rfl⟩,u⟩,policy⟩
  obtain ⟨f,h⟩ := p ⊥ (.of_forall fun _ => Store.tiny_bot _)
  let g := fun i => f i (Y i)
  have h := (h Y x w.ok rfl g (.of_forall fun _ => rfl)).1
  refine ⟨g,h.legal.1,
    fun q => ⟨fun m t => ⟨_,h.pulses m (t.mono fun _ ⟨_,e⟩ => e.symm)⟩,.of_forall fun _ _ => Upper.soundHop ..⟩,
    ?_⟩
  let l := w.toWord.launcher g
  have c := Upper.candidate (l := l) b (w.toWord.launcher_local g b h)
  have t (v) : (l.convoy.board.obj v).tag.width = 0 := by
    rw [Upper.tag_convoy]
    exact smul_zero _
  have eb : (l.convoy.board.obj ⊥).box.use = tokens (one a) := Upper.use_convoy ..
  have et : (l.convoy.board.obj ⊤).box.use = tokens w.pkt := Upper.use_convoy ..
  change S.book.Runs l.convoy.board
  refine ⟨fun v => ⟨.ofParcel (S.E.ok_iff.mp (c.ok v)),?_⟩,
    fun {v w} d => go ((t v).trans (t w).symm).le (c.legal d).1, c.runs.comm⟩
  rcases Upper.vbit v with rfl|rfl
  · rw [eb]; exact (ok _).policy
  · rw [et]; exact (ok _).policy

namespace Retag

def sheet (p : Sheet M.N Idle) (y : I → Col → ℚ) : Sheet M.N Idle :=
  ⟨p.box, { p.tag with year := y }⟩

def board (X : Board M Idle n) (y : Vtx n → I → Col → ℚ) : Board M Idle n :=
  ⟨fun v => sheet (X.obj v) (y v), X.map⟩

-- This retagging of the base yields slack t after prefixing by u.
private def stage (c : Convoy M Idle n) (u : Entry I Idle) (t : I → Col → ℚ) :
    Convoy M Idle n :=
  { c with
    base := sheet c.base (fun i => c.base.tag.width + u.width + t i - u.year i)
    fee := { c.fee with year := fun _ => c.fee.width } }

private lemma max_slack {α : Type} {U : UFrame I} {F : Face}
    {x : α → Col → ℚ} {y : α → I → Col → ℚ}
    (a : ∀ v : α, Approaches U F (y v) (x v)) (r : Finset α) :
    ∃ t, Approaches U F t 0 ∧ ∀ v ∈ r, ∀ i, y v i ≤ x v + t i := by
  classical
  induction r using Finset.induction with
  | empty => exact ⟨_, .const (fun _ _ => rfl), by simp⟩
  | @insert v r _ ih =>
    obtain ⟨t, ht, g⟩ := ih
    have neg : F.supports (-x v) := fun c h => by
      simp only [Pi.neg_apply, (a v).supports c h, neg_zero]
    have b := ht.sup ((a v).add (.const neg))
    rw [add_neg_cancel, sup_idem] at b
    refine ⟨_, b, fun w hw i => ?_⟩
    rcases Finset.mem_insert.mp hw with rfl|h
    · rw [← sub_eq_add_neg]
      exact (sub_le_iff_le_add').mp le_sup_right
    · exact (g _ h i).trans (add_le_add le_rfl le_sup_left)

private lemma grow {s : Station I} {m} {p : Sheet M.N Idle} (a : GlintL s m p)
    {t} (h : Approaches s.U s.F t 0) (d : ∀ i, p.tag.year i ≤ p.tag.width + t i) :
    GlintL s m (sheet p (fun i => p.tag.width + t i)) := by
  refine { a with
    approaches := ?_
    term := ?_ }
  · have q := (Approaches.const a.approaches.supports).add h
    rw [add_zero] at q
    exact q
  · filter_upwards [a.term] with i b j
    exact ⟨(b j).1, (sub_le_sub_left (d i) _).trans (b j).2.1, (b j).2.2.trans (d i)⟩

private lemma stage_obj (c : Convoy M Idle n) (u : Sheet M.N Idle) (t y) (v : Vtx n) :
    let p := u * (board c.board y).obj v
    u * (stage c u.tag t).board.obj v = sheet p (fun i => p.tag.width + t i) := by
  refine Sheet.ext rfl (Entry.ext rfl (funext fun i => ?_) rfl)
  change u.tag.year i +
    (c.base.tag.width + u.tag.width + t i - u.tag.year i + level v • c.fee.width) =
    u.tag.width + (c.base.tag.width + level v • c.fee.width) + t i
  abel

theorem marked [Serre.Available.{0}] [FoilLaw] (a : S.Torch) (p : S.Cast c) (y) :
    S.MarkedPositive (board c.board y) := by
  intro m u r h g
  obtain ⟨t, ht, big⟩ := max_slack (fun v => (g v).approaches) Finset.univ
  have pc : S.Cast (stage c u.tag t) := ⟨p.motion, p.sound⟩
  have e : ∀ v, GlintL S.s m (u * (stage c u.tag t).board.obj v) := fun v => by
    rw [stage_obj _ _ _ y]
    exact grow (g v) ht (big v (Finset.mem_univ v))
  exact pc.warm a h e

end Retag

/-! ## Off tester: read on raw commuting cubes -/

open _root_.CategoryTheory DG
variable [Serre.Available.{0}]
variable {X : Board M Idle n} {u : Sheet M.N Idle}

def tableau (comm : X.Comm S.U) (f : ∀ i, S.Fit (u * X.obj i)) :
    Vtx n ⥤ S.reader.heart.C where
  obj i := S.reader.obj (u * X.obj i)
  map g := S.see _ _ ((X.map (Cube.le g)).wl u.box)
  map_id i := by
    rw [see_same S ((comm.id i).wl _), MX.wl_id]
    exact see_id (f i)
  map_comp {i j k} g l := by
    symm
    rw [see_comp (f i) (f j) (f k), ← MX.wl_seq]
    exact see_same S ((comm.seq ..).wl _)

theorem MarkedPositive.tableau_acyclic (p : S.MarkedPositive X) (comm : X.Comm S.U)
    {m r} (h : HasMass S.s m u.box r)
    (g : ∀ i, GlintL S.s m (u * X.obj i)) (b : S.BrightL) :
    cpx.Acyclic (tot (tableau comm (fun i => b (g i)))) :=
  (acyclic_tot_iff _).mpr (p h g)

end Stock

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
