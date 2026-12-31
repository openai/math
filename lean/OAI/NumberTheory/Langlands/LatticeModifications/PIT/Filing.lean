module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Emboss
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Partners
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage

/-!
# Filing a clearing solution

To reverse, file the desired columns (switch, lifts, and killing
the residual). Legality on lift columns required; on change columns
automatic by the Guard.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

variable {I D ι : Type} {M : Machine I}

namespace Guard

variable {G : Guard M} {U : UFrame I}

theorem OK.toPair {X Y} {g : Pulse M (together X Y)}
    (p : G.Good U) (h : G.OK U (Pulse.shot g)) :
    G.OK U (toPair g) := by
  filter_upwards [p,h] with i pr hue
  intro j k l
  unfold Mat.at MX.val PIT.toPair
  split
  next w =>
    have a : G.accepts i (Pulse.car g i j) := by
      have v := hue j () ()
      unfold Mat.at MX.val Pulse.shot at v
      have z := accepts_regrade v (sub_zero (deg (together X Y i)))
      erw [Car.regrade_regrade] at z
      exact z
    have d := pr.seq a (pr.left (tUnit _)).2 (add_zero _)
    refine accepts_regrade ?_ w
    refine (congrArg (G.accepts i) ?_).mpr d
    apply Car.ext
    erw [Car.arr_thenTo,Car.act_pure,Active.wr_passive,Pulse.car,
      Car.arr_mk,Car.arr_mk,Mor.seq_assoc,← AF.map_seq]
    rfl
  · exact pr.zero ..

private theorem deduct {p q} (h : G.Good U) {a : MX M p q} {J : Type}
    {b : J → MX M p q} (s : Finset J)
    (ha : G.OK U a) (hb : ∀ j, G.OK U (b j)) :
    G.OK U (a - ∑ j ∈ s, b j) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℚ]
  apply OK.add h ha
  apply OK.smul h
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact OK.zero h
  | @insert j s ne ih => rw [Finset.sum_insert ne]; exact OK.add h (hb j) ih

end Guard

namespace Challenge

variable [AddCommGroup D] {t : Term I D} (c : Challenge M t)

/-- The residual after attempting to lift. -/
def residual (x : Term I D) (g : Pulse M (together x.text t.text))
    (y : ∀ j, Shot M (x.sheet M * c.port j).box) (k) :
    Shot M (x.sheet M * c.dest k).box :=
  (toPair g).seq ((c.aim k).wl (x.sheet M).box) -
    ∑ j, (y j).seq ((c.via j k).wl (x.sheet M).box)

private theorem residual_ok
    {G : Guard M} {U} (h : G.Good U)
    (x : Term I D) (g : Pulse M (together x.text t.text))
    (y : ∀ j, Shot M (x.sheet M * c.port j).box) (k)
    (a : G.OK U (Pulse.shot g)) (b : ∀ j, G.OK U (y j))
    (p : G.OK U (c.aim k)) (q : ∀ j, G.OK U (c.via j k)) :
    G.OK U (c.residual x g y k) :=
  Guard.deduct h _ (Guard.OK.seq h (Guard.OK.toPair h a) (Guard.OK.wl h p _))
    (fun j => Guard.OK.seq h (b j) (Guard.OK.wl h (q j) _))

/-- Filing certificate avoids arranging positions of residuals. -/
def Filed (e : Edict M D ι) (flat : Prop) :=
  ∀ A, Usage e.st.U e.st.K e.st.F e.roles A →
    ∃ x : Term I D, e.TermOK x ∧ apartFrom e.st x.text A ∧
      e.Even flat (x.tag+t.tag) ∧
      ∃ v : Pulse M (together x.text t.text), e.Switch (x.tag+t.tag) v ∧
      ∃ y : ∀ j, Shot M (x.sheet M * c.port j).box,
        (∀ j, e.fired false (x.sheet M * c.port j) (y j) ∧ e.loom.Legal (y j)) ∧
        ∀ k, e.fired true (x.sheet M * c.dest k) (c.residual x v y k)

variable {c} {e : Edict M D ι}

theorem Filed.reversed {flat} (h : c.Filed e flat) (b : e.Basic)
    (p : e.Partners flat) (vc : c.Valid e) :
    c.Reversed e flat := by
  intro A u r k
  obtain ⟨x,v,d,w,g,z,y,f,m⟩ := h A u
  refine ⟨x,v,d,p.kickback v u k,w,g,z,y,
    fun j => .invited ⟨.extra (.shot (f j).1),(f j).2⟩,
    fun j => .invited ⟨.extra (.shot (m j)),?_⟩⟩
  have hg : e.loom.guard.Good e.loom.U := b.guard.mono fun _ h => h.1
  have a := Loom.legal hg (vc.aim j)
  have r t := Loom.legal hg (vc.via t j)
  constructor
  · exact residual_ok c (Guard.good_ofRegion _) x g y j z.legal.1
      (fun t => (f t).2.1) a.1 (fun t => (r t).1)
  · exact residual_ok c hg x g y j z.legal.2 (fun t => (f t).2.2) a.2 (fun t => (r t).2)

end Challenge

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
