module

public import OAI.NumberTheory.Langlands.LatticeModifications.Littoral.Shoal
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Convoys
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.TestDrive
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Sponsor
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.AnnualProof

/-!
# Sand: paying convoys on a coast

Specializes the assay in `PIT.Payroll` (in particular `sponsored_box`
and `Stationary.convoy`). Use `assay` with slot worths as there,
retrieving sites on the coast for each selector. Convoy motion conditions
needed *only on selectors*, and the selected motion's job consumes only
the width as an eventual price (its "year" specifics can vary with the motion).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Littoral

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

open Cube Payroll
variable {s : Station I} {m : I → Marker} {v : Viewer M}
variable {n : ℕ} {J : I → Type} {p : Sheet M.N Idle}

/-- Retrieving one slot. -/
theorem Coast.held (h : Coast s m p) {R : Receipts M p.box}
    (hr : Receipts.Valid s.U R) (d : Placing p.box J) (u : Pick s.U J) :
    ∃ A r, Worn s p.tag.width m A ∧ Auth s A r ∧
      ∀ᶠ i in s.U.f, ∀ k, Slot R i (d i (u.at k)) (A i) (r i) := by
  let t := u.map (fun i => d i)
  obtain ⟨A,eA⟩ := t.make (fun _ => ⟨∅⟩) p.box.words
  obtain ⟨r,er⟩ := t.make (fun _ => ⟨⟨∅,∅,0⟩⟩) R
  refine ⟨A,r,h.wears A ?_,?_,?_⟩
  · filter_upwards [t.live,eA] with i k e using ⟨_,(e k).symm⟩
  · filter_upwards [hr,t.live,eA,er] with i hr k e f
    rw [e k,f k]
    exact hr _
  · filter_upwards [h.aligned,eA,er] with i p e f k
    rw [e k,f k]
    exact ⟨p _,rfl⟩

/-- The box assay, with slot access from a coast as opposed to homogeneous years. -/
private theorem coast_box [∀ i, Fintype (J i)] (d : Bare.Dock s v.lamp)
    {a : Vtx n → Sheet M.N Idle} {g : Tapes (fun u => (a u).box)}
    {d₀ : ∀ u, Placing (a u).box J} {P Q : Vtx n → Plate v.lamp} {k}
    {R : ∀ u, Receipts M (a u).box}
    (h : ∀ u, Coast s m (a u))
    (r : ∀ u, Receipts.Valid s.U (R u))
    (stripe : ∀ i u t e, Stripe (g u t e) (d₀ u i) (d₀ t i))
    (source : SponsorBox s (a ⊥).tag.width g P Q d₀ (fun _ => True) k) :
    Thin s v.lamp (boxFee g P Q R k) := by
  refine assay (worth (d₀ ⊥))
    (fun i j => OfferBox g P Q R k i (fun u => d₀ u i j) (worth (d₀ ⊥) i j))
    (fun _ _ => Bench.rank_nonneg ..)
    (.of_forall fun i _ => (annual _).cube (d.aboard.full i) (stripe i)) ?_
  intro j
  obtain ⟨Y,E,f,fee,b⟩ := source j
  choose A t w e z using fun u => (h u).held (r u) (d₀ u) j
  refine ⟨(fun i => (v.lamp i).ν
    (toothSigned P Q f i (fun u => A u i) (fun u => t u i) k)),?_,?_⟩
  · filter_upwards [b,eventually_all.mpr z] with i b z hi
    obtain ⟨X,y,k⟩ := (b hi).2 _ (fun u => (z u hi).degree)
    exact ⟨Y,E,f,X,_,⟨y,k⟩,post_worth _ (b hi).1 (y ⊥),
      by rw [funext (fun u => (z u hi).slip)]⟩
  · simp only [worth_total]
    refine paid (s.unit_pos m) (weight_nonneg _ _) (h ⊥).mass
      (tiny_tooth (fun _ => True) (w ⊥).peg (w ⊤).peg (fun u _ => e u)
        ?_ k (fun l => fee _ _ (w ⊥) l _))
    filter_upwards [j.live,b,eventually_all.mpr z] with i hi b z u v e
    obtain ⟨X,y,k⟩ := (b hi).2 _ (fun u => (z u hi).degree)
    exact (k _ _ e).choose

/-- A convoy with bare approval for each row. The year vector of
the fee can be adjusted to the row; what matters is having tests at the
limiting width. -/
structure Flotilla (w : Wharf M) (v : Viewer M) (c : Convoy M Idle n) : Prop where
  sound : ∀ᶠ i in w.st.U.f, ∀ k, (c.hop i k).Sound
  rows (m : Motion M n) : c.Selects w.st.U m →
    ∃ y, (bare w v).motion {c.fee with year := y} m

variable {w : Wharf M} {c : Convoy M Idle n}

abbrev tent (w : Wharf M) (v : Viewer M) :=
  bareOffice w.st.F v

open Payroll.Convoys

private theorem drive (u : Ready w v) (h : Flotilla w v c)
    {x : Qty}
    (live : ∀ a : Vtx n, w.st.F.White (x + level a • c.fee.width)) (k : ℕ) :
    TestDrive w.st (tent w v) c.board (rows c) x
      (fun _ => 0) (fun _ => True) k := by
  intro j
  obtain ⟨q,g⟩ := j.make hop_ne c.hop
  have sel : c.Selects w.st.U q := by
    filter_upwards [j.live,g] with i hi t
    exact ⟨_,(t hi).symm⟩
  have sound : ∀ᶠ i in w.st.U.f, (q i).Sound := by
    filter_upwards [sel,h.sound] with i sel s
    obtain ⟨k,d⟩ := sel
    exact d ▸ s k
  obtain ⟨y,m⟩ := h.rows q sel
  obtain ⟨Y,_,_,_,f,b,l⟩ := u.key.appro.motion _ _ m
  have white := live ⊥
  have l0 : level (⊥ : Vtx n) = 0 := by
    change level (fun _ : Fin n => false) = _
    simp [level]
  rw [l0,zero_smul,add_zero] at white
  refine ⟨Y,_,f,checks white (l.cube x 0 live),?_⟩
  filter_upwards [g,sparks sound b] with i g s hi y
  rw [column_eq]
  rw [g hi] at s
  exact (s.jump _).jump _

theorem Flotilla.fee (u : Ready w v) (h : Flotilla w v c)
    (coast : ∀ a, Coast w.st m ((c.board.wl p).obj a))
    (k : ℕ) :
    (tent w v).gapFee w.st (c.board.wl p) k := by
  have live (a : Vtx n) : w.st.F.White
      (((c.board.wl p).obj ⊥).tag.width + level a • c.fee.width) := by
    have l0 : level (⊥ : Vtx n) = 0 := by
      change level (fun _ : Fin n => false) = _
      simp [level]
    change w.st.F.White
      ((p.tag + (c.base.tag + level (⊥ : Vtx n) • c.fee)).width + _)
    rw [l0,zero_smul,add_zero]
    change w.st.F.White ((p.tag + c.base.tag + level a • c.fee).width)
    rw [add_assoc]
    exact (coast a).white
  exact coast_box u.dock coast (fun a => (coast a).forms u.dock)
    ((tracks c).links p) ((drive u h live k).box p)

variable [Serre.Available.{0}]

theorem clear_of_fee (d : Bare.Dock s v.lamp) (b : Board M Idle n)
    (coast : ∀ a, Coast s m (b.obj a))
    (k : ℕ) (fee : (bareOffice s.F v).gapFee s b k) :
    (v.reader s.U).Clear b k := by
  let r : Reader M Idle := v.reader s.U
  have air : LayerTest (fun a => v.airObj s (b.obj a).box)
      (fun _ _ e => v.airMap s (b.map e.le)) (fun _ => ⊤) (fun _ => ⊥) k := by
    rw [← show (fun a => (bareOffice s.F v).airRoom s (b.obj a) false) = _ from
      funext fun a => ((coast a).full d).hi]
    rw [← show (fun a => (bareOffice s.F v).airRoom s (b.obj a) true) = _ from
      funext fun a => ((coast a).full d).lo]
    exact (Office.gapFee_iff ..).mp fee
  let a x := outflow d ((coast x).seen d)
  obtain ⟨i⟩ := Fuse.Seam.gap_iso
    (X := fun _ x => r.obj (b.obj x))
    (E := fun _ x y e => r.map _ _ (b.map e.le))
    (H := fun _ _ => ⊤) (L := fun _ _ => ⊥)
    (e := fun _ _ e => v.airMap s (b.map e.le))
    a (fun _ _ _ => outflow_map ..)
    (fun x => (a x).top_cut) (fun x => (a x).bot_cut) k
  refine (LayerTest.iff_gap ..).mpr ?_
  exact (d.clearGlass.path.beam_faithful s.U).of_map_isZero
    (((LayerTest.iff_gap ..).mp air).of_iso i)

theorem Flotilla.read (u : Ready w v) (h : Flotilla w v c)
    (coast : ∀ a, Coast w.st m ((c.board.wl p).obj a)) :
    (v.reader w.st.U).Exact (c.board.wl p) :=
  fun k => clear_of_fee u.dock _ coast k (h.fee u coast k)

end OAI.NumberTheory.Langlands.LatticeModifications.Littoral
