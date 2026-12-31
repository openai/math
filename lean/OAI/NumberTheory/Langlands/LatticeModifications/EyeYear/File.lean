module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FeeSample
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.ABI
import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.Rung
import OAI.NumberTheory.Langlands.ULPlan.Eventually

@[expose] public noncomputable section

/-! # Bridge from BP over receipt ordinary terms to glow -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

open Filter Supply PIT
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {M : Machine I} {a : Batch M.N}
  (p : Lamps M) (r : Receipts M a) (i : I)

/-- Ordinary summand in the lamp, over the slip root word. -/
abbrev summand (j) :=
  (p i).eval (M.V i (r i j).root ⊗ₒ a.termAux i j)

/-- Annual BP over the receipt's ordinary terms. -/
def purse := bipro (summand p r i)

/-- Transport via slip fee (passive spectator) and wiring. -/
def bridge : Mor (purse p r i) (glow p a i) :=
  bipro.desc fun j =>
    (p i).eye.active.wr ((p i).eye.map ((r i j).map (a.words i j))) (a.termAux i j) ≫ₐ
      (p i).eval.map (M.orient i ((a i).term j)) ≫ₐ
      (p i).eval.map (M.into i (a i) j)

/-- BP subobject, from dressed ordinary cuts. -/
def paper (P : Plate p) : Sb (purse p r i) :=
  (Cable.bp (summand p r i)).cut fun j =>
    (p i).wr (P.cut i (r i j).root) (a.termAux i j)

end OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

/-! # Annual BP seam -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

open Filter Supply PIT
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {M : Machine I} {a : Batch M.N}
  {p : Lamps M} (r : Receipts M a) (i : I)
  (hp : ∀ k, (p k).Full)

abbrev start :=
  Lamp.coil (powerLine hp i) (a.termAux i)
    (V := fun j => M.V i (r i j).root) (Cable.bp _)

abbrev finish (e : a.Aligned i) :=
  (Dial.basic e).seam (powerLine hp i)

abbrev fee (p : Lamps M) (j) :=
  (p i).eye.map ((r i j).map (a.words i j))

theorem carries (e : a.Aligned i) :
    (start r i hp).Arrow (finish i hp e) (fee r i p) (bridge p r i) := by
  erw [start,finish,Dial.seam,Lamp.coil_arrow]
  intro j
  dsimp only [Cable.bp,Dial.cord,Cable.map]
  erw [bridge,bipro.incl_desc,Dial.incl,← AF.map_seq,
    Machine.orient_posture _ _ (e j)]
  rfl

theorem paid (P : Plate p) :
    (start r i hp).Cut (fun j => P.cut i (r i j).root) (paper p r i P) :=
  (hp i).bright.coil_cut _ _ _ _

include hp in
theorem claim (e : a.Aligned i) (P : Plate p) :
    (bridge p r i).push (paper p r i P) = P.claim r i :=
  ((carries r i hp e).push (paid r i hp P)).eq
    ((Dial.basic e).seam_cut _ (hp i).bright P (r i))

end OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

/-! # Bridge: through vacuum insertions, negligible damage -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

open Filter Supply PIT
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {M : Machine I} (s : Station I) (p : Lamps M)
  {a : Batch M.N} (w : Qty) (m : Stamping a) (r : Receipts M a)

abbrev entries (i) (j : (a i).idx) : FeeSample M i := ⟨a.words i j,m i j,r i j⟩

/-- The receipt branch seen through any term sample: authentic ordinary
root of same width; slip contribution is a vacuum whenever allowed;
for these terms, insertions have effectively zero price. -/
structure ValidBranch (z : ∀ i, FeeSample M i) : Prop extends FeePoll s w z where
  ordinary : OrdMark s w (fun i => (z i).r.root) (fun i => (z i).m)
  vacant : Vacant s p (fun i => (z i).r.fee)
  fee_damage :
    Small s p (fun i => (z i).m) (fun i => ((z i).arrow p).ker.obj) ∧
    Small s p (fun i => (z i).m) (fun i => ((z i).arrow p).range.quot)

/-- BP credential of annual wires, with bridge of negligible damage
carrying paper to claim. -/
structure Acquit : Prop where
  floats : Floats s w m
  valid : Receipts.Valid s.U r
  aligned : ∀ᶠ i in s.U.f, a.Aligned i
  branch {z} : Picks s.U (entries m r) z → ValidBranch s p w z
  loss : Thin s p (fun i => (bridge p r i).ker.obj)
  missing : Thin s p (fun i => (bridge p r i).range.quot)
  claim : ∀ᶠ i in s.U.f, ∀ P, (bridge p r i).push (paper p r i P) = P.claim r i

variable {s p w m r}

theorem acquit {B} (g : Anchor s p B) (h : Floats s w m) (v : Receipts.Valid s.U r) :
    Acquit s p w m r := by
  have a_roll := h.roll g.toAdjusted
  have f := g.fees _ _ _ a_roll r v
  refine ⟨h,v,h.aligned,?_,h.loadBound.thin g.full _ _ ?_ f.1,
    h.loadBound.thin g.full _ _ ?_ f.2,h.aligned.mono fun i e => claim r i g.full e⟩
  · intro z hz
    have poll := a_roll.feePoll v hz
    exact ⟨poll,poll.root g.toAdjusted,
      g.clears _ (poll.auth.credit poll.mark.allowed poll.spare),poll.fee g⟩
  · exact h.aligned.mono fun i e => (carries r i g.full e).ker.obj_iso
  · exact h.aligned.mono fun i e => (carries r i g.full e).range.quot_iso

end OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

/-! # Eye-year BP file at a swarm -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

open Filter Supply PIT
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false

open Emission Oriel

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records}

  {w : Qty} {q : Batch (x.machine m).N}
  {g : Stamping q} {r : Receipts (x.machine m) q}

abbrev price (P : Plate (x.lamp m)) (r : Receipts (x.machine m) q) (h : Ok U m q) :
    Sb (vault U m h) :=
  (step x U).sub _ (P.claim r)

variable (r) (h : Ok U m q)
  (k : (step x U).ok (purse (x.lamp m) r))

/-- Annual BP paper. -/
abbrev book (P : Plate (x.lamp m)) : Sb ((step x U).obj _ k) :=
  (step x U).sub _ (fun i => paper (x.lamp m) r i P)

abbrev ferry :=
  (step x U).map ((step x U).obj _ k) (vault U m h) (bridge (x.lamp m) r)

variable (U F w g)

/-- BP file at yearly vault. -/
structure File : Prop extends Acquit (m.station U F) (x.lamp m) w g r where
  ok : Ok U m q
  packed : (step x U).ok (purse (x.lamp m) r)
  iso : (ferry r ok packed).IsIso
  intact (P) : (ferry r ok packed).push (book r packed P) = price P r ok

variable {U F w g r h k}

omit [Serre.Available] in
lemma bill_len {B : Bench} {l : Lamp B} (b : l.Balanced) (X : l.C) :
    l.ν X = len _ X := by
  have e : l.ν X = l.factor * (len _ X - (len _).rk (l.τ.app X)) := l.film.cost _
  rw [e]
  rw [b.factor,b.dark]
  simp

theorem Acquit.file (b : ∀ i, (x.lamp m i).Balanced)
    (a : Acquit (m.station U F) (x.lamp m) w g r) (h : Ok U m q) :
    File U F w g r := by
  obtain ⟨k,i⟩ := rung U _ (bridge (x.lamp m) r) h
    (Tendsto.congr (fun i => bill_len (b i) _) a.loss)
    (Tendsto.congr (fun i => bill_len (b i) _) a.missing)
  refine ⟨a,h,k,i,fun P => ?_⟩
  rw [book,ferry,price,← ULPlan.sub_push]
  exact (step x U).sub_congr_ae _ (a.claim.mono fun _ c => c P)

end OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

/-! # Ordinary comparison of price, local to a receipt -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

open Filter Supply PIT
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false

section

variable {I : Type} {M : Machine I} (s : Station I)
  {p : Lamps M} {a : Batch M.N} {w : Qty}
  (m : Stamping a) (r : Receipts M a)

abbrev deb (P : Plate p) (z : ∀ i, FeeSample M i) (i) :=
  P.cut i (z i).r.root

/-- Order comparison separately at receipt roots:
on every branch through this receipt alone. -/
def Tally (P Q : Plate p) :=
  ∀ z, Picks s.U (entries m r) z →
    Ble s p (fun i => (z i).m) (deb P z) (deb Q z)

/-- Agreement on this receipt. -/
def Staple (P Q : Plate p) :=
  Tally s m r P Q ∧ Tally s m r Q P

variable {s m r} {P Q : Plate p}

theorem tally (hp : ∀ i, (p i).Full)
    (f : Acquit s p w m r) (t : Tally s m r P Q) :
    Subtle s p (fun i => paper p r i P) (fun i => paper p r i Q) := by
  let damage (i) (z : FeeSample M i) :=
    (P.cut i z.r.root).defect (Q.cut i z.r.root)
  exact f.floats.loadBound.thin hp (fun i j => damage i (entries m r i j)) _
    (.of_forall fun i => (paid r i hp P).defect_iso (paid r i hp Q))
    (Minute.select (entries m r) (fun i z => z.charge s p (damage i z)) t)

end

open Emission Oriel

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records}

  {w} {q : Batch (x.machine m).N} {g : Stamping q}
  {r : Receipts (x.machine m) q} {P Q : Plate (x.lamp m)}
  (hp : ∀ i, (x.lamp m i).Balanced)
  (f : File U F w g r)
include hp

lemma File.paper_le (t : Tally (m.station U F) g r P Q) :
    book r f.packed P ≤ book r f.packed Q := by
  have s := tally (fun i => (hp i).toFull) f.toAcquit t
  have d : Tendsto (fun i => len _ ((paper _ r i P).defect (paper _ r i Q))) U.f (𝓝 0) := Tendsto.congr (fun i => bill_len (hp i) _) s
  have j := ENNReal.tendsto_ofReal d
  rw [ENNReal.ofReal_zero] at j
  refine ((step x U).sub_le_iff ..).mpr (j.congr ?_)
  intro i
  rw [Length.eGap,Length.rk,Mor.range_seq,Sb.range_incl]
  rfl

lemma File.le (t : Tally (m.station U F) g r P Q) :
    price P r f.ok ≤ price Q r f.ok := by
  rw [← f.intact, ← f.intact]
  exact Mor.push_mono _ (f.paper_le hp t)

lemma File.eq (t : Staple (m.station U F) g r P Q) :
    price P r f.ok = price Q r f.ok :=
  le_antisymm (f.le hp t.1) (f.le hp t.2)

end OAI.NumberTheory.Langlands.LatticeModifications.EyeYear
