module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Select
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Band.TesterBand
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Foundation
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D : Type} {M : Machine I} {s : Station I}
variable {m : I → Marker}

lemma near {x y} (adj : s.Adjusted) (a : Approaches s.U s.F y x) : Near s y x := by
  refine ⟨a.supports, a.current, a.le, fun c ε hε => ?_⟩
  have e : x c < x c + s.pad + ε :=
    lt_of_le_of_lt (le_add_of_nonneg_right adj.pad) (lt_add_of_pos_right _ hε)
  exact (tendsto_pi_nhds.mp a.tendsto c).eventually (ge_mem_nhds e)

/-- Worn signed-word input for a picked atom on a plate. -/
structure Worn (s : Station I) (x : Qty) (m : I → Marker) (A : I → Tokens) : Prop
    extends Band.Foot s x A m where
  ok : s.Open A

lemma Worn.mark {A x} (a : Worn s x m A) (w : s.F.White x) : Mark s x A m where
  white := w
  width := a.width
  allowed := a.allowed
  marked := a.badge.mono fun _ h => ⟨h.1,h.2.1.1⟩
  gate := a.badge.mono fun _ h => h.2.2
  trim := a.trim

lemma Worn.peg {A x} (a : Worn s x m A) : Peg s A m :=
  a.badge.mono fun _ h => h.1

/-- Slot geometry for a presented coordinate. -/
structure Slot {b : Batch M.N} (r : Receipts M b) (i : I) (j : (b i).idx)
    (A : Tokens) (t : Slip M i) : Prop where
  degree : deg A = ((b i).term j).g
  slip : r i j = t

lemma slot {p : Sheet M.N D} (adj : s.Adjusted) (hp : Marked s m p)
    (r : Receipts M p.box) (d : Pick s.U (fun i => (p.box i).idx)) :
    ∃ A t, Worn s p.tag.width m A ∧ (Receipts.Valid s.U r → Auth s A t) ∧
      ∀ᶠ i in s.U.f, ∀ h, Slot r i (d.at h) (A i) (t i) := by
  obtain ⟨A,eA⟩ := d.make (fun _ => ⟨∅⟩) (fun i j => word ((p.box i).term j))
  obtain ⟨t,et⟩ := d.make (fun _ => ⟨⟨∅,∅,0⟩⟩) r
  have sub : ∀ᶠ i in s.U.f, A i ⊆ p.box.use i := by
    filter_upwards [d.live,eA] with i hi e
    rw [e hi]
    exact p.box.subset_use ..
  refine ⟨A,t,?_,?_,?_⟩
  · have ok := hp.regular.mono sub
    refine ⟨⟨near adj (hp.approaches.congr ?_), hp.allowed.mono sub, ?_, adj.trim _ ok.spare⟩,ok⟩
    · filter_upwards [d.live,eA,hp.term] with i hi e h
      rw [e hi]; exact (h _).2.symm

    · filter_upwards [d.live,eA,hp.badge] with i hi e h
      rw [e hi]; exact ⟨h.1 _,h.2⟩
  · intro hr
    filter_upwards [d.live,eA,et,hr] with i hi e f h
    rw [e hi,f hi]
    exact h _
  · filter_upwards [eA,et,hp.term] with i e f h hi
    rw [e hi,f hi]
    exact ⟨(h _).1,rfl⟩

variable {n : ℕ} {k : ℕ} {x : Qty} {p : Lamps M}
variable {E : Battery M} {Y : Fin n → I → Tokens} {f : ∀ j, Op (Y j) E}

/-- Generic signed test needed by the tooth assay (may require
authentication only on certain vertices). -/
def Checks (s : Station I) (x : Qty) (P Q : Vtx n → Plate p)
    (f : ∀ j, Op (Y j) E) (need : Vtx n → Prop) (k : ℕ) :=
  ∀ A m, Worn s x m A → Fits s A m (full Y) →
    ∀ r : ∀ i, Vtx n → Slip M i,
      (∀ a, need a → Auth s (fun i => A i ∪ fill Y a i) (fun i => r i a)) →
      Small s p m (fun i => toothSigned P Q f i (fun a => A i ∪ fill Y a i) (r i) k)

lemma checks {P Q : Vtx n → Plate p} (w : s.F.White x)
    (h : SignedKS s s.Open x P Q f) :
    Checks s x P Q f (fun _ => True) k :=
  fun A m ha e r hr => h A m (ha.mark w) ha.ok e r (fun a => hr a trivial) k

lemma full_gains : full (Band.gains Y) = full Y := by
  funext i
  ext t
  simp [full, Fin.exists_fin_succ, Band.gains]

lemma late_checks [AddCommGroup D] {u : Duplex p D} {d a b}
    (h : Band.Late s s.Open u d x a b f) (ge : 3 ≤ k) :
    Checks s x (fun v => u.hi (Band.yaw d a b v)) (fun v => u.lo (Band.yaw d a b v))
      (Band.ops f) Band.Away k := by
  intro A m ha e r hr
  rw [full_gains] at e
  exact h A m ha.toFoot ha.ok e r hr k ge

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
