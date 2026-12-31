module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Temper
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Launch

/-!
# Verifying ridge readers

Once given checks on a program of readings (e.g. all native
endpoint specializations), we verify all readers with contrast.
An additional criterion covers "late" clearance behind an edge.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat
open PIT
open scoped Ac

variable {I D : Type} {U : UFrame I} {M : Machine I}
variable {H L : I → Heart} {e : ∀ i, (M.bench i).Eye (H i)}
variable {m : Air U H} {n : Air U L} {p : Paper M.R}
variable [Serre.Available.{0}]

lemma Salon.home_exact {s : p.Storage} (q : Salon e m s) (v : Reel e m p n)
    {x y z : q.cat} {f : Mor x y} {g : Mor y z} (hfg : f ≫ₐ g = 0)
    (h : ExactA ((q.realize v).map f) ((q.realize v).map g)) :
    ExactA (q.home.map f) (q.home.map g) := by
  have t : ExactA (v.map x.1 y.1 f.1) (v.map y.1 z.1 g.1) := h
  change ExactA f.1 g.1
  apply exact_of_erank_ge (Subtype.mk.inj hfg) (q.tame y.2)
  erw [← v.elen_read, ← (elen _).rk_add t]
  exact add_le_add (v.map_bound f.2) (v.map_bound g.2)

lemma Kiosk.reader_clear (k : Kiosk D e m p) {d : ℕ} (X : Board M D d) (j : ℕ)
    (v : Reel e m p n) (hh : k.Heard X j) (hc : X.Comm U)
    (h : (k.turns v).Clear X j) : k.reader.Clear X j :=
  (k.main.clear X j hh hc _ _).mpr <|
    Salon.home_exact _ v (k.main.pair X j hh hc)
      ((k.main.clear X j hh hc _ _).mp h)

end OAI.NumberTheory.Langlands.LatticeModifications.Coat

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Cube
open scoped Ac

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {e : Edict M D ι}

section

variable {n : ℕ} {U : UFrame I}


private lemma board {X : Board M D n} (h : X.Comm U) (x) :
    (X.wl x).Comm U where
  id s := by
    have g := (h.id s).wl x.box
    rw [MX.wl_id] at g
    exact g
  seq h₁ h₂ := by
    have g := (h.seq h₁ h₂).wl x.box
    rw [MX.wl_seq] at g
    exact g

private lemma comm {l : Launch M D} {a b} (h : l.OK e a b) :
    l.board.Comm e.st.U where
  id s := h.sound.mono fun i hi => by
    intro j
    funext _ _
    change (l.q i).walk j _ = _
    rw [hi.1.id]
    exact (Mat.id_same _ _ ((l.board.obj s).box i) ()).symm
  seq h₁ h₂ := h.sound.mono fun i hi => by
    intro j
    funext _ _
    change (∑ _ : Unit, ((l.q i).walk j h₁).seq ((l.q i).walk j h₂)) = _
    rw [Fintype.sum_unique]
    exact hi.1.seq _ _ _

private lemma band {l : Launch M D} {a b} (h : l.OK e a b) (d : D) :
    (l.band d).Comm e.st.U where
  id s := (comm h).id (Fin.tail s)
  seq h₁ h₂ := (comm h).seq (fun _ => h₁ _) (fun _ => h₂ _)

end

variable [Serre.Available.{0}]
namespace Office

variable (e)

/-- The header for applying a kiosk constructed at an office. -/
structure Roof (o : Office M D) (p : Coat.Paper M.R) : Prop where
  valid : (o.lease e.st).Valid e
  tight {x} : Lit e.st e.head x → o.Tight e.st x
  good : e.guard.Good e.st.U
  guard {x y} (f : MX M x y) : e.guard.OK e.st.U f → p.guard.OK e.st.U f

variable {e} {o : Office M D} {p : Coat.Paper M.R}

namespace Roof

variable (r : o.Roof e p) (b : p.Storage)
include r

lemma validates : (o.kiosk e.st b).passage.Valid e where
  growth _ _ _ hx hy w rel g :=
    (r.tight hx).pass (r.tight hy) b _ _
      (r.valid.growth _ _ _ hx hy w rel g) (r.guard _ g)
  go x _ _ _ _ hx u v hp hq s t go :=
    (r.tight (hx.lit hp.toParcel u s)).pass (r.tight (hx.lit hq.toParcel v t)) b _ _
      (r.valid.go x hx u v hp hq s t go)
      (r.guard _ ((Loom.legal r.good go).2.wl r.good _))
  launch l x h hx u live i j edge := by
    obtain ⟨a,c,w⟩ := h
    have t k := r.tight (hx.lit (w.parcel k)
      (u.mono (.of_forall (l.use_subset_all k))) (live k))
    exact (t i).pass (t j) b _ _
      (r.valid.launch _ _ ⟨_,_,w⟩ hx u live _ _ edge)
      (r.guard _ ((w.guard edge).wl r.good _))

variable {H L : I → Heart} {m : Coat.Air e.st.U H} {n : Coat.Air e.st.U L}
variable {P : Coat.Program (fun i => (o.lamp i).eye) (ridge e.st.U o.ink) p m} {full : Prop}
variable {v : Coat.Reel (fun i => (o.lamp i).eye) (ridge e.st.U o.ink) p n}



lemma assay {n} {X : Board M D n} {x : Context M D}
    (run : e.program.Runs X) (hx : x.OK e.st) (u : ∀ v, x.Use e.st (X.obj v).box.use)
    (live : (X.wl x.sheet).Live e.head) (k) :
    (o.kiosk e.st b).Heard (X.wl x.sheet) k ∧ (X.wl x.sheet).Comm e.st.U :=
  ⟨Coat.Kiosk.heard _ _ _ (fun _ _ le =>
    (r.validates b).go x hx (u _) (u _) (run.ok _) (run.ok _) (live _) (live _) (run.go le)),
    board run.comm _⟩

lemma launch {l : Launch M D} {x : Context M D}
    (ok : ∃ a b, l.OK e a b) (hx : x.OK e.st) (u : x.Use e.st l.all)
    (live : (l.board.wl x.sheet).Live e.head) (k) :
    (o.kiosk e.st b).Heard (l.board.wl x.sheet) k ∧ (l.board.wl x.sheet).Comm e.st.U :=
  have ⟨_,_,g⟩ := ok
  ⟨Coat.Kiosk.heard _ _ _ ((r.validates b).launch _ _ ok hx u live),board (comm g) _⟩

lemma reader (checks : ((o.kiosk e.st b).turns v).Checks e) :
    (o.kiosk e.st b).reader.Verified e where
  primitive X x run cube hx u live k :=
    have ⟨a,c⟩ := r.assay b run hx u live k
    Coat.Kiosk.reader_clear _ _ _ _ a c (checks.primitive X x run cube hx u live k)
  launch l x ok hx u live k :=
    have ⟨a,c⟩ := r.launch b ok hx u live k
    Coat.Kiosk.reader_clear _ _ _ _ a c (checks.launch l x ok hx u live k)
  via := ⟨_, r.validates b, Coat.Kiosk.reads _ _ _ rfl⟩

lemma verifies (h : P.Contrast v full)
    (checks : ∀ i, ((o.kiosk e.st b).turns (P.play i)).Checks e) :
    ((o.kiosk e.st b).turns v).Verified e where
  primitive X x run cube hx u live k :=
    have ⟨a,c⟩ := r.assay b run hx u live k
    Coat.Kiosk.contrast_clear _ _ _ _ a c h
      (fun i => (checks i).primitive X x run cube hx u live k)
  launch l x ok hx u live k :=
    have ⟨a,c⟩ := r.launch b ok hx u live k
    Coat.Kiosk.contrast_clear _ _ _ _ a c h (fun i => (checks i).launch l x ok hx u live k)
  via := ⟨_, r.validates b, Coat.Kiosk.reads_turns _ _ _ _ rfl⟩

omit [Serre.Available] r in
private lemma away {n} (v : Vtx (n+1)) (h : 2 ≤ level v) : Band.Away v := by
  intro g
  have e (i) : v (Fin.succ i) = false := congrFun g i
  rw [level, Fin.sum_univ_succ] at h
  cases b : v 0 <;> simp [b,e] at h

omit [Serre.Available] r in
private lemma tilt {s : Station I} {a} {y : Sheet M.N D} (g : Parcel M s a y) (d) :
    Parcel M s a (y.tilt d) where
  allowed := g.allowed
  approaches := by simpa [Sheet.tilt, Sheet.as, Entry.pure] using g.approaches
  term := by simpa [Sheet.tilt, Sheet.as, Entry.pure] using g.term
  usage := g.usage
  bound := g.bound

lemma behind {l : Launch M D} (w : ∃ a b, l.OK e a b)
    {d z} (u : o.Late e d z l) {x : Context M D}
    (hx : x.OK e.st) (a : x.Use e.st l.all) (hz : e.head.lab x.pre.tag = z) :
    let B := (l.band d).wl x.sheet
    (∀ v, Band.Away v → e.head.Live (B.obj v).tag) →
      ∀ k, 3 ≤ k → (o.kiosk e.st b).Heard B k ∧ B.Comm e.st.U := by
  intro B live k hk
  obtain ⟨_,_,g⟩ := w
  refine ⟨?_, board (band g d) _⟩
  have t i (hi : Band.Away i) : o.Tight e.st (B.obj i) :=
    r.tight (hx.lit (tilt (g.parcel (Fin.tail i)) _)
      (a.mono (.of_forall (l.use_subset_all _))) (live i hi))
  intro i j edge hit
  have hi := away i (by have := edge.level; omega)
  have hj := away j (by have := edge.level; omega)
  exact ((t i hi).pass (t j hj) b _ _
    ((u x hx a hz live).1 i j edge hi hj)
    (r.guard _ ((g.guard (fun _ => edge.le _)).wl r.good _))).1

lemma reader_late {l : Launch M D} (w : ∃ a b, l.OK e a b)
    {d z} (u : o.Late e d z l)
    (late : ((o.kiosk e.st b).turns v).Late e d z l) :
    (o.kiosk e.st b).reader.Late e d z l := by
  intro x hx a hz B live k hk
  obtain ⟨h,c⟩ := r.behind b w u hx a hz live k hk
  exact Coat.Kiosk.reader_clear _ _ _ _ h c (late x hx a hz live k hk)

lemma late (h : P.Contrast v full)
    {l : Launch M D} (w : ∃ a b, l.OK e a b)
    {d z} (u : o.Late e d z l)
    (late : ∀ i, ((o.kiosk e.st b).turns (P.play i)).Late e d z l) :
    ((o.kiosk e.st b).turns v).Late e d z l := by
  intro x hx a hz B live k hk
  obtain ⟨g,c⟩ := r.behind b w u hx a hz live k hk
  exact Coat.Kiosk.contrast_clear _ _ _ _ g c h (fun i => late i x hx a hz live k hk)

end Roof
end Office
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
