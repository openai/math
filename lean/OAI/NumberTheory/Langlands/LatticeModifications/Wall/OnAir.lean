module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Rendering
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Stand.Cinema.Drawing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Theater
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Bill
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Credence

/-!
# Paid and bare earnings

Including explicit estimates for invoices.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Wall Ordnance ChartBook _root_.Filter Lab Film Euler
open scoped Film.DepthModule CoeffNorm

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {b : A.ChartBook σ}
    {X : A.Rig} {D : ℕ}

namespace Wall.Ordnance.ChartBook

open _root_.Topology Till

lemma checkOut_charge {C : TriCat} (x : b.shelf.Active X)
    {w : C → Paper (b.q X)}
    (h : ∀ ⦃s⦄, (b.q X).dir.Eligible s → IsCharge (fun Y => (w Y).read s)) (u) :
    IsCharge (fun Y => checkOut x (w Y) u) := by
  intro Y Z T e
  change (w Z).sketch (record x u) = (w Y).sketch (record x u) + (w T).sketch (record x u)
  have g := record_mem x u
  generalize record x u = r at g ⊢
  induction g using Submodule.span_induction with
  | mem _ g =>
    obtain ⟨_,k,rfl⟩ := g
    rw [Paper.sketch_chip _ k,Paper.sketch_chip _ k,Paper.sketch_chip _ k]
    exact h k e
  | zero => simp [Paper.sketch_zero]
  | add _ _ g k i j =>
    rw [Paper.sketch_add _ g k,i,j,Paper.sketch_add _ g k,Paper.sketch_add _ g k]
    exact add_add_add_comm ..
  | smul _ _ g i =>
    rw [Paper.sketch_smul _ _ g,i,smul_add,Paper.sketch_smul _ _ g,Paper.sketch_smul _ _ g]


lemma paid_charge [TillLaw] {T : Till (b.q X).dir} (h : T.Equipped D)
    (x : b.shelf.Active X) (u) :
    IsCharge (C := T.home.C.triCat) (fun Y => checkOut x (parchment h Y) u) :=
  checkOut_charge x (fun _ e => (TillLaw.valid h).register.charge_read e.sound) u

lemma delayed_charge [BookLaw] [Price.InitialAPI] [TillLaw] [Collapse.RateTheorem]
    {I : Type} {U : UFrame I} {T : I → Till (b.q X).dir}
    (h : Fleet U T D) (x : b.shelf.Active X) (u) :
    IsCharge (C := (merger U T).C.triCat) (fun Y => checkOut x (scroll h Y) u) :=
  checkOut_charge x (merger_bill h).2.1 u

namespace Stand.Cinema

variable [BookLaw] [SealLaw] [TillLaw] [Collapse.RateTheorem]
    {B : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant σ)} {m : Seal.Mode} {r : b.Stand B}
    (h : r.Cinema m D)

include h

lemma earns (x : b.shelf.Active X) {u} (hu : u ∈ ripe x)
    {Y Z} (g : (r.book X).Pull m Y Z) :
    Tendsto (fun i => watch (b.q X).dir.old
      (checkOut x (parchment (h.equipped x) (Z i)) u)) UFrame.omega.f
        (𝓝 ((h.matinee_valid Y).redeem u)) := by
  rw [hu (h.matinee_valid Y)]
  exact h.collapse_sketch x g (record_mem x u)

lemma redeem_charge (g : b.Scaffold) {u} (hu : u ∈ b.purse) :
    IsCharge (C := (B.sec m).C.triCat) (fun Y => (h.matinee_valid Y).redeem u) := by
  have := g.ample
  obtain ⟨X,x,rx⟩ := (g.active.and (ripening g hu)).exists
  intro Y Z T e
  dsimp only
  rw [rx x (h.matinee_valid Y),rx x (h.matinee_valid Z),rx x (h.matinee_valid T)]
  have k := record_mem x u
  generalize record x u = v at k ⊢
  induction k using Submodule.span_induction with
  | mem _ j =>
    obtain ⟨_,s,rfl⟩ := j
    simp only [Matinee.Valid.chip_kiosk]
    refine rune_ext fun l => ?_
    rw [map_add, (h.matinee_valid Y).reflects x s,(h.matinee_valid Z).reflects x s,
      (h.matinee_valid T).reflects x s]
    exact h.stable_wage x l s e
  | zero => simp
  | add _ _ _ _ i j =>
    simp only [map_add,i,j]
    exact add_add_add_comm ..
  | smul _ _ _ i => simp only [map_smul,i,smul_add]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Stand.Cinema

namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.WT

open Lab Film AG Space _root_.Filter Ordnance ChartBook
variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    {d : Dial S σ} {b : B.ChartBook τ}
    {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}
    {a : ℕ} {W : Input S i a} {u : Plan A d i j e W}
    [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    {f : Chord A σ B τ} {p : Freight (A.alcove d) b f}


variable [ChowPointAPI R.k] [ProperCancel (Space R.k)]
    (C : Canvas A.D)

theorem Channel.air_charge (h : Channel p i j e)
    [BookLaw] [SealLaw] [TillLaw] [Collapse.RateTheorem]
    {P : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant τ)} {m : Seal.Mode} {n : ℕ} {q : b.Stand P}
    (v : q.Cinema m n) (z) :
    IsCharge (C := (P.sec m).C.triCat)
      (fun Y => broadcast p i j e C (v.matinee_valid Y) z) := by
  intro X Y Z t
  have := replay_neBot C z
  obtain ⟨w,x,y,z⟩ := ((h.air C (v.matinee_valid X) z).and
    ((h.air C (v.matinee_valid Y) z).and (h.air C (v.matinee_valid Z) z))).exists
  dsimp only
  rw [← x,← y,← z]
  exact v.redeem_charge h.sb (h.sent w) t

end Wall.WT
namespace Wall.WT

open Ordnance ChartBook _root_.Filter Lab Film

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    {a : A.ChartBook σ} {b : B.ChartBook τ}
    {X : A.Rig} {Y : B.Rig} {j : ℕ}
    {D : Setting R} {P : D.Batch} {k : Finset ℤ}

namespace Invoice

open Till Euler
open scoped Film.DepthModule

variable {l : Allowance j} {x : a.shelf.Active X} {z : σ → ℝ}
    {due : (P.I → ℂ) → a.Prices} {s : P.I × k → (a.q X).desk.Script}
    (h : Invoice P k l x z due s) {d : ℕ}

include h
theorem bare_cost {F : Matinee a} (v : F.Valid) {Z u L m t}
    (p : Box (orthant σ) z l.r Z u L m t) (c) :
    ‖runeAt u L (v.redeem (due c))‖ ≤
      l.K * (rateCap l.tag L.length F.dim l.r m t * F.mass Z) * ‖P.step c‖ := by
  rw [h.redeemable c v,v.at_kiosk _ _ _ (record_mem x _)]
  exact h.cost _ (v.cap_at x h.anchor p _) _

theorem paid_cost [TillLaw] [Collapse.RateTheorem]
    {t : Till (a.q X).dir} (g : t.Equipped d) {Z u L m n}
    (p : Box (a.q X).dir.cone ((a.q X).dir.old.vec z) l.r Z u L m n) (Y c) :
    ‖runeAt u L (checkOut x (parchment g Y) (due c))‖ ≤
      l.K * (rateCap l.tag L.length d l.r m n * (t.home.P.fare Z Y).m) * ‖P.step c‖ := by
  rw [checked]
  exact h.cost _ (capAt_parchment g p _ _) _

theorem merger_cost [BookLaw] [Price.InitialAPI] [TillLaw] [Collapse.RateTheorem]
    {ι : Type} {U : UFrame ι} {t : ι → Till (a.q X).dir}
    (g : Till.Fleet U t d) {Z u L m n}
    (p : Box (a.q X).dir.cone ((a.q X).dir.old.vec z) l.r Z u L m n) (Y c) :
    ‖runeAt u L (checkOut x (scroll g Y) (due c))‖ ≤
      l.K * (rateCap l.tag L.length d l.r m n * ((merger U t).P.fare Z Y).m) * ‖P.step c‖ := by
  rw [checked]
  exact h.cost _ (capAt_scroll g h.anchor p _ _) _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Invoice
