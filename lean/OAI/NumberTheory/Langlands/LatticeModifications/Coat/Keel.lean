module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Drawer
public import OAI.NumberTheory.Langlands.PMRotor
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Desk

/-!
# Joint clearance kernel

* `deck`: storage wire for all source packets.
* `keel`: joint high region.
* `bilge`: kernel, imposing specified cuts on raw sources and rows.
* Plucking.
 -/

open OAI.CategoryTheory.Langlands

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat.Ink.Adder

open scoped Ac

variable {b : Bench} {G : Type} [AddCommGroup G]
variable {R : Graded b.N G} {H : Heart} (e : b.Eye H)
variable {c : Coat R} {d : c.Ink b.A} (v : d.Adder)
variable {J K : Fidx} (p : J → Pkt b.N G) (q : K → Pkt b.N G)
variable (f : ∀ k j, Mat R b.A (p j) (q k))
variable (u : ∀ j, Sb (e.eval ((p j).val R))) (w : ∀ k, Sb (e.eval ((q k).val R)))

@[instance_reducible]
def deck :=
  v.sum J fun j => (v.housing (p j)).obj

def keelWheel :=
  (v.deck p).pmZip (v.deck p) fun j => v.wheel (p j)

def keel :=
  (e.eval.map (v.keelWheel p)).range

lemma keel_proj (j) :
    (e.eval.map ((v.deck p).proj j)).push (v.keel e p) ≤ (v.packet e (p j)).q.hi := by
  rw [keel, ← Mor.range_seq, ← AF.map_seq, keelWheel, BiproData.pmZip_proj, AF.map_seq,
    Mor.range_seq, ← v.wheel_range, ← Mor.push_top (e.eval.map (v.wheel (p j)))]
  exact Mor.push_mono _ le_top

def vent (j) :=
  (v.deck p).proj j ≫ₐ v.dump (p j)

def outflow (k) :=
  ∑ j, b.F.map (v.vent p j) ≫ₐ (f k j).eval

def bilge :=
  v.keel e p ⊓
    ((Finset.univ.inf fun j => (e.eval.map (v.vent p j)).pull (u j)) ⊓
      (Finset.univ.inf fun k => (e.map (v.outflow p q f k)).pull (w k)))

lemma le_bilge {r} :
    r ≤ v.bilge e p q f u w ↔
      r ≤ v.keel e p ∧
      (∀ j, (e.eval.map (v.vent p j)).push r ≤ u j) ∧
      ∀ k, (e.map (v.outflow p q f k)).push r ≤ w k := by
  simp [bilge, Mor.push_le_iff]

variable {X : b.N} (a : b.Arr X (v.deck p).obj)

def draw (j) :=
  v.pluck (a ≫ₐ b.F.map ((v.deck p).proj j))

lemma supports_draw {r} (h : b.s.Supports r a) (j l m) :
    b.s.Supports r ((v.draw p a j).at l m).arr :=
  v.pluck_supports (h.seq (b.s.supports_passive ..)) l m

lemma legal_draw (s : d.Deep e) (oa : d.ok a) (h : (e.map a).range ≤ v.keel e p) (j l m) :
    d.Legal ((v.draw p a j).at l m) := by
  apply v.pluck_legal s (d.seq oa (v.proj ..))
  rw [e.map_seq, Mor.range_seq, e.map_passive]
  exact (Mor.push_mono _ h).trans (v.keel_proj ..)

lemma emit_draw (j) :
    emit (v.draw p a j) = a ≫ₐ b.F.map (v.vent p j) := by
  rw [draw, emit_pluck_dump, Mor.seq_assoc, ← b.F.map_seq]
  rfl

lemma emit_drained (k) :
    emit (∑ j, (v.draw p a j).seq (f k j)) = a ≫ₐ v.outflow p q f k := by
  rw [apply_sum_additive _ emit_add, outflow, Mor.seq_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [emit_seq, emit_draw, Mor.seq_assoc]

lemma clears_draw (h : (e.map a).range ≤ v.bilge e p q f u w) :
    (∀ j, (e.map (v.draw p a j).eval).range ≤ u j) ∧
    ∀ k, (e.map (∑ j, (v.draw p a j).seq (f k j)).eval).range ≤ w k := by
  obtain ⟨-,hv,ho⟩ := (v.le_bilge ..).mp h
  constructor
  · intro j
    rw [← map_emit_range, emit_draw, e.map_seq, Mor.range_seq]
    exact hv j
  · intro k
    rw [← map_emit_range, emit_drained, e.map_seq, Mor.range_seq]
    exact ho k

end OAI.NumberTheory.Langlands.LatticeModifications.Coat.Ink.Adder

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat.Ink.Adder
open PIT
open scoped Ac

variable {b : Bench} {G : Type} [AddCommGroup G]
variable {R : Graded b.N G} (e : Lamp b) {r : b.S.Region}
variable {c : Coat R} {d : c.Ink b.A} (v : d.Adder)
variable {J K : Fidx} (p : J → Pkt b.N G) (q : K → Pkt b.N G)
variable (f : ∀ k j, Mat R b.A (p j) (q k))
variable (u : ∀ j, e.Cut ((p j).val R)) (w : ∀ k, e.Cut ((q k).val R))

lemma drawer_keel :
    Drawer r (p := e) (v.keel e.eye p) :=
  ⟨_, _, b.s.supports_passive r (v.keelWheel p), rfl⟩

lemma drawer_bilge (hr : b.S.Bank r) (rich : e.eye.Rich)
    (hu : ∀ j, Drawer r (u j)) (hw : ∀ k, Drawer r (w k))
    (hf : ∀ k j, b.s.Supports r (f k j).eval) :
    Drawer r (p := e) (v.bilge e.eye p q f u w) := by
  apply Drawer.inf hr rich (v.drawer_keel ..)
  apply Drawer.inf hr rich
  · refine Finset.inf_induction Drawer.top (fun _ x _ y => x.inf hr rich y) fun j _ => ?_
    exact (hu j).pull hr rich (b.s.supports_passive ..)
  · refine Finset.inf_induction Drawer.top (fun _ x _ y => x.inf hr rich y) fun k _ => ?_
    apply (hw k).pull hr rich
    exact Desk.support_sum fun j => (b.s.supports_passive ..).seq (hf k j)

end OAI.NumberTheory.Langlands.LatticeModifications.Coat.Ink.Adder

end
end

/-!
# Kiosk comparison on kernel

Only this inclusion will be needed, with later one-way gap estimates.
 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat.Sprig

open scoped Ac

variable {b : Bench} {G : Type} [AddCommGroup G]
variable {R : Graded b.N G} {H : Heart} {e : b.Eye H}
variable {c : Coat R} {d : c.Ink b.A} (v : d.Adder)
variable {J K : Fidx} (x : Sprig J R e) (y : Sprig K R e)
variable (f : x.Eqs y)

abbrev crates := fun j => (x j).packet

variable {v x}

lemma has_keel {a z} (h : (x.base v).q.has a z) :
    a ∈ v.keel e x.crates := by
  refine ⟨a, ?_⟩
  apply bundle_ext (e.eval.mapBipro (v.deck x.crates))
  intro j
  change e.eval.map ((v.deck x.crates).proj j) (e.eval.map (v.keelWheel x.crates) a) = _
  rw [← Mor.seq_apply, ← AF.map_seq, Ink.Adder.keelWheel, BiproData.pmZip_proj,
    AF.map_seq, Mor.seq_apply]
  exact v.wheel_eq e _ (x.proj_fits v j h)

lemma has_vent {a z} (h : (x.base v).q.has a z) (j) :
    e.eval.map (v.vent x.crates j) a = x.hull.proj j z := by
  rw [Ink.Adder.vent, AF.map_seq, Mor.seq_apply]
  exact v.dump_eq e _ (x.proj_fits v j h)

lemma has_outflow {a z} (h : (x.base v).q.has a z) (k) :
    e.map (v.outflow x.crates y.crates f k) a = y.hull.proj k (x.mat y f z) := by
  rw [Ink.Adder.outflow, apply_sum_additive _ e.map_add, Mor.sum_apply,
    ← Mor.seq_apply, mat, BiproData.blockMap_proj, Mor.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by
    rw [e.map_seq, Mor.seq_apply, e.map_passive, has_vent h, Mor.seq_apply]

variable (v x)

/-- Joint kiosk kernel lies in the raw bilge with kiosk cuts. -/
lemma kernel_le_bilge :
    x.kernel v y f ≤
      v.bilge e x.crates y.crates f (fun j => (x j).clip.hi) (fun k => (y k).clip.lo) := by
  refine (v.le_bilge ..).mpr ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨_, -, h⟩ := (Sq.mem_pull _).mp ha
    exact has_keel h
  · rintro j _ ⟨a, ha, rfl⟩
    obtain ⟨_, ⟨hz,-⟩, h⟩ := (Sq.mem_pull _).mp ha
    obtain ⟨_,hv⟩ := (Sq.mem_hi _).mp hz
    rw [has_vent h]
    exact (Sq.mem_hi _).mpr ⟨_, x.proj_clip j hv⟩
  · rintro k _ ⟨a, ha, rfl⟩
    obtain ⟨_, ⟨-,hz⟩, h⟩ := (Sq.mem_pull _).mp ha
    rw [Mor.mem_pull, Sq.mem_lo] at hz
    rw [has_outflow _ _ h, Sq.mem_lo]
    simpa using y.proj_clip k hz

end OAI.NumberTheory.Langlands.LatticeModifications.Coat.Sprig
