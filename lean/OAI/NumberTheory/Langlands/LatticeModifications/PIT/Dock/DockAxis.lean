module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dock.DockTest
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Clasp.DockGap

/-!
# Dock: matching axes and their operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dock

open scoped Ac
open Filter
open Supply
open scoped Topology

variable [Serre.Available.{0}] {I J : Type} {s : Station I} {t : Station J}
  {M : Machine I} {N : Machine J} {b : s.U.Branch t.U}
  {p : Lamps M} {q : Lamps N} {d : Dock s t b p q}
variable {E : Battery M} {E' : Battery N}
  {P Q : Plate p} {P' Q' : Plate q}

section
variable {i : I} {hi : d.good i}

local notation "L" => d.lens i hi
local notation "r" => d.grade i hi

lemma pasBook (A B C : Tokens) :
    (L).Pas ((L).tensor ((r).v (deg A)) ((r).v (deg B))) ((r).v (deg C))
      ((M.book i).mul A B C) (fun j => (N.book j).mul A B C) := by
  by_cases e : deg A + deg B = deg C
  · simp only [Machine.book, Graded.book, dite_eq_left e]
    exact (r).mul e
  · simp only [Machine.book, Graded.book, dite_eq_right e]
    exact (L).pas_zero ..

lemma spin {Y} {f : StepOp Y E} {u : StepOp (fun _ => Y i) E'}
    {v : (L).Cross (E i) E'}
    (h : (L).Pas v ((L).tensor ((r).v (deg (Y i))) v) (f.val i) (fun j => u.val j)) (A B : Tokens) :
    ((L).clasp ((L).tensor ((r).v (deg A)) v)).Rel ((L).clasp ((L).tensor ((r).v (deg B)) v))
      (f.spin p i A B) (fun j => u.spin q j A B) :=
  ((h.wl _).seq (((L).assoc ..).inv.seq ((pasBook A (Y i) B).wr v))).rel.clasp

end

variable {x : Qty} {A B : I → Tokens} {m : I → Marker}

def billed {M : Machine I} {p : Lamps M} (P Q : Plate p)
    {Y} {E : Battery M} (f : StepOp Y E) (i : I) (A B : Tokens) :=
  (f.push P i A B).defect (Q.wr i B (E i))

def edgeMap (j : J) {X : N.N j} {W : Tokens} (g : Mor X (N.V j W ⊗ₒ X)) (A B : Tokens) :=
  (q j).eval.map (Insert.one ((N.book j).mul A W B) g)

private def cost (P Q : Plate q) (j : J) {X : N.N j} {W : Tokens}
    (g : Mor X (N.V j W ⊗ₒ X)) (A B : Tokens) :=
  ((edgeMap (q := q) j g A B).push (P.wr j A X)).defect (Q.wr j B X)

omit [Serre.Available] in
private lemma congrCost {j} {X Z : N.N j} {W} {g : Mor X (N.V j W ⊗ₒ X)}
    {h : Mor Z (N.V j W ⊗ₒ Z)} (x : X = Z) (gh : HEq g h) (A B : Tokens) :
    cost P' Q' j g A B = cost P' Q' j h A B := by
  subst Z
  rw [eq_of_heq gh]

structure Eligible (s : Station I) (A : I → Tokens) : Prop extends Allowed s.U s.K s.F A where
  plain : ∀ᶠ i in s.U.f, (A i).Plain

omit [Serre.Available] in
lemma Eligible.union (a : Eligible s A) (b : Eligible s B) :
    Eligible s (fun i => A i ∪ B i) where
  valid := (a.valid.and b.valid).mono fun _ h => Finset.union_subset h.1 h.2
  fits := (a.fits.and b.fits).mono fun _ h =>
    ⟨fun t ht => (Finset.mem_union.mp ht).elim (h.1.1 t) (h.2.1 t),
      fun t ht => (Finset.mem_union.mp ht).elim (h.1.2 t) (h.2.2 t)⟩
  plain := (a.plain.and b.plain).mono fun _ h t ht => (Finset.mem_union.mp ht).elim
    (h.1 t) (h.2 t)

lemma Rows.applies (h : d.Rows P P') (a : Eligible s A) :
    ∀ᶠ i in s.U.f, ∀ hi : d.good i,
      Row _ _ _ _ ((d.grade i hi).v (deg (A i))) (P.cut i (A i)) (fun j => P'.cut j (A i)) := by
  filter_upwards [h, a.valid, a.fits, a.plain] with i r v f p using fun hi => r hi _ v f p

variable {α : Type} {Y : α → I → Tokens} {f : ∀ a, StepOp (Y a) E}
  {g : ∀ a, StepOp (Y a ∘ b.base) E'} {a : α}

lemma billLimit (h : d.Safe) (r : d.Signs f g)
    (cp : d.Rows P P') (cq : d.Rows Q Q') (c : Eligible s A) (e : Eligible s B) :
    ∀ᶠ i in s.U.f, Tendsto (fun j => (q j).ν (billed P' Q' (g a) j
      (A (b.base j)) (B (b.base j)))) (b.over i).f
      (𝓝 ((p i).ν (billed P Q (f a) i (A i) (B i)))) := by
  filter_upwards [h.good, r, cp.applies c, cq.applies e, h.oldLamp,
    b.eventually_iff.mp h.newLamp] with i hi ri pc qc old new
  obtain ⟨T, v, u, k, ku⟩ := ri hi
  have hν : Tendsto (fun j => (q j).ν (billed P' Q' (u a) j (A i) (B i)))
      (b.over i).f (𝓝 ((p i).ν (billed P Q (f a) i (A i) (B i)))) :=
    Lamp.νLimit _ old new
      ((((pc hi).wr v).push (spin (k a) _ _) (d.lens i hi).scales.exact).defectLimit
        ((qc hi).wr v) (d.lens i hi).scales)
  apply hν.congr'
  filter_upwards [b.back i, ku] with j ji hj
  subst i
  exact congrArg (q j).ν (congrCost hj.1 (hj.2 a) _ _)

lemma Safe.pay (h : d.Safe) (r : d.Signs f g)
    (y : Allowed s.U s.K s.F (Y a)) (py : ∀ᶠ i in s.U.f, (Y a i).Plain)
    (cp : d.Rows P P') (cq : d.Rows Q Q') (fee : OrdPay t x P' Q' (g a)) :
    OrdPay s x P Q (f a) := by
  intro A m w hz
  have c : Eligible s A := ⟨w.allowed, w.plain⟩
  have cp' : Eligible s (Y a) := ⟨y, py⟩
  have lim := billLimit (a := a) h r cp cq c (c.union cp')
  exact h.small w (fee _ _ (h.mark w) (h.fits w y hz)) lim
