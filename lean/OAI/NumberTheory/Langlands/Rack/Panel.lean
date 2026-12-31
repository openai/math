module

public import OAI.NumberTheory.Langlands.Rack.Maximal
public import OAI.NumberTheory.Langlands.Rack.Signed
import OAI.NumberTheory.Langlands.HasBound.Bounded
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Testing after tensor

A panel consists of a maximal joint family and a natural transfer sending
that family. To put a family on the panel, it suffices to show that it
transfers, even when multiplied by any family in a certain polar.
The same argument works for positive and negative expressions: if they
have the good transfer inequality after tensoring with a polar test of the
same sign, then they are signed, and belong to the panel if rank has equality.

The key step bx by' in this tensor bipolar trick is that the bipolar is itself
closed under tensor products (`Panel.Face.mul`). In particular,
although transfer does not commute with tensor products, this property
of transferring well is tensor-stable.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Rack

universe u v

variable {C : Ac.{u}} [Tensor C] [Rows C] {Ω : Type v} {A B D : Row C}
  {J : JensenTest Ω} {S : LMS C} {g g' : Gens S Ω}
  {x : Ω → S A} {y : Ω → S B} {z : Ω → S D}

structure Panel (J : JensenTest Ω) (S : LMS C) where
  m : Gens S Ω
  full : MaxRack J S m
  T : NatTransfer J S
  sends : T.Sends m

theorem Joint.panel [NatTransferWorks.{u,v}] (hg : Joint J S g) :
    ∃ P : Panel J S, g ≤ P.m := by
  obtain ⟨m, h, hm⟩ := hg.exists_max
  obtain ⟨T, ht⟩ := NatTransferWorks.exists_sends hm.1
  exact ⟨⟨m, hm, T, ht⟩, h⟩

lemma Mark.panel (hx : Mark J S g x) (P : Panel J S) (h : g ≤ P.m) :
    x ∈ P.m A :=
  hx h P.full

theorem mark_of_panel [NatTransferWorks.{u,v}]
    (hx : ∀ P : Panel J S, g ≤ P.m → x ∈ P.m A) :
    Mark J S g x := by
  intro m h hm
  obtain ⟨T, ht⟩ := NatTransferWorks.exists_sends hm.1
  exact hx ⟨m, hm, T, ht⟩ h

variable {s : Set Side} {T : NatTransfer J S}

namespace Performs

lemma of_eq (bx : HasBound x) (e : T.map A x = x J.center) :
    Performs T s x where
  bounded := bx
  le i _ := by rw [e]; cases i <;> exact le_rfl

lemma eq (hx : Performs T Set.univ x) : T.map A x = x J.center :=
  le_antisymm (hx.le .neg trivial) (hx.le .pos trivial)

lemma eq_of_rank (hx : Performs T s x) (hs : s.Nonempty)
    (hr : J.source (fun t => rk (x t)) = rk (x J.center)) :
    T.map A x = x J.center := by
  rw [← (T.map A).rank hx.bounded] at hr
  obtain ⟨i, hi⟩ := hs
  cases i
  · exact (eq_of_le_of_rk_ge (hx.le .pos hi) hr.le).symm
  · exact eq_of_le_of_rk_ge (hx.le .neg hi) hr.ge

lemma act (hx : Performs T s x) (e : A.Iso B) :
    Performs T s (fun t => S.act e (x t)) where
  bounded := hx.bounded.act _
  le i hi := by
    rw [T.act e hx.bounded]
    cases i
    · exact S.act_mono e (hx.le .pos hi)
    · exact S.act_mono e (hx.le .neg hi)

lemma of_act (e : A.Iso B) (hx : Performs T s (fun t => S.act e (x t))) :
    Performs T s x := by
  simpa only [S.act_symm_act] using hx.act e.symm

lemma sum_iff (a : A.Same B) :
    Performs T s (fun t => S.sum a (x t) (y t)) ↔ Performs T s x ∧ Performs T s y := by
  have step (bx : HasBound x) (by' : HasBound y) (i : Side) :
      i.LE (S.sum a (x J.center) (y J.center))
          (T.map _ (fun t => S.sum a (x t) (y t))) ↔
        i.LE (x J.center) (T.map A x) ∧ i.LE (y J.center) (T.map B y) := by
    rw [T.sum a bx by']
    cases i <;> exact S.sum_le_sum ..
  constructor
  · intro h
    obtain ⟨bx, by'⟩ := h.bounded.of_lmsSum
    exact ⟨⟨bx, fun i hi => ((step bx by' i).mp (h.le i hi)).1⟩,
      ⟨by', fun i hi => ((step bx by' i).mp (h.le i hi)).2⟩⟩
  · rintro ⟨hx, hy⟩
    exact ⟨hx.bounded.lmsSum a hy.bounded, fun i hi =>
      (step hx.bounded hy.bounded i).mpr ⟨hx.le i hi, hy.le i hi⟩⟩

lemma flip (h : Performs T s (fun t => S.mul (x t) (y t))) :
    Performs T s (fun t => S.mul (y t) (x t)) := by
  simpa only [S.act_mulComm] using h.act (.mulComm ..)

lemma assoc (h : Performs T s (fun t => S.mul (x t) (S.mul (y t) (z t)))) :
    Performs T s (fun t => S.mul (S.mul (x t) (y t)) (z t)) :=
  of_act (.mulAssoc ..) (by simpa only [S.act_mulAssoc] using h)

lemma shift (hx : Performs T s x) {h} (hh : h ∈ J.h) :
    Performs T s (fun t => shift (x t) (h t)) where
  bounded := hx.bounded.btShift (J.bounded hh)
  le i hi := by
    rw [(T.map A).map_shift hx.bounded hh]
    cases i
    · exact shift_mono (hx.le .pos hi) le_rfl
    · exact shift_mono (hx.le .neg hi) le_rfl

end Performs

namespace Panel

variable {P : Panel J S}

/-- Polar test. -/
def Test (P : Panel J S) (s : Set Side) (x : Ω → S A) : Prop :=
  x ∈ polar P.T s P.m A

/-- Performs after multiplication by polar tests. -/
def Face (P : Panel J S) (s : Set Side) (x : Ω → S A) : Prop :=
  x ∈ polar P.T s (polar P.T s P.m) A

lemma bounded (P : Panel J S) (hx : x ∈ P.m A) : HasBound x :=
  P.full.1.bounded hx

lemma sends_of_mem (P : Panel J S) (hx : x ∈ P.m A) : P.T.map A x = x J.center :=
  P.sends (.var hx)

lemma Test.bounded (hx : Test P s x) : HasBound x := hx.1

lemma Face.bounded (hx : Face P s x) : HasBound x := hx.1

lemma Test.check (hx : Test P s x) (hy : y ∈ P.m B) :
    Performs P.T s (fun t => S.mul (x t) (y t)) := hx.2 hy

lemma Face.check (hx : Face P s x) (hy : Test P s y) :
    Performs P.T s (fun t => S.mul (x t) (y t)) := hx.2 hy

lemma test_of_mem (P : Panel J S) (hx : x ∈ P.m A) : Test P s x := by
  refine ⟨P.bounded hx, ?_⟩
  intro B y hy
  have h := P.full.closed.mul hx hy
  exact .of_eq (P.bounded h) (P.sends_of_mem h)

lemma face (P : Panel J S) (bx : HasBound x)
    (h : ∀ ⦃B⦄ ⦃y : Ω → S B⦄, P.Test s y →
      Performs P.T s (fun t => S.mul (x t) (y t))) :
    Face P s x := ⟨bx, h⟩

lemma face_of_mem (P : Panel J S) (hx : x ∈ P.m A) : Face P s x :=
  P.face (P.bounded hx) (fun _ _ hy => (hy.check hx).flip)

lemma Test.performs (hx : Test P s x) : Performs P.T s x := by
  have h := (hx.check (P.full.closed.const (0 : S 1))).act (.mulOne A)
  simpa only [S.act_mulOne] using h

lemma Test.mul_mem (hx : Test P s x) (hy : y ∈ P.m B) :
    Test P s (fun t => S.mul (x t) (y t)) := by
  refine ⟨hx.bounded.lmsMul (P.bounded hy), ?_⟩
  intro _ z hz
  exact (hx.check (P.full.closed.mul hy hz)).assoc

namespace Face

lemma test (hx : Face P s x) : Test P s x :=
  ⟨hx.bounded, fun _ _ hy => hx.check (P.test_of_mem hy)⟩

lemma performs (hx : Face P s x) : Performs P.T s x :=
  hx.test.performs

lemma mul_test (hx : Face P s x) (hy : Test P s y) :
    Test P s (fun t => S.mul (x t) (y t)) := by
  refine ⟨hx.bounded.lmsMul hy.bounded, ?_⟩
  intro _ z hz
  exact (hx.check (hy.mul_mem hz)).assoc

lemma mul (hx : Face P s x) (hy : Face P s y) :
    Face P s (fun t => S.mul (x t) (y t)) :=
  P.face (hx.bounded.lmsMul hy.bounded)
    (fun _ _ hz => (hx.check (hy.mul_test hz)).assoc)

lemma act (hx : Face P s x) (e : A.Iso B) :
    Face P s (fun t => S.act e (x t)) := by
  refine P.face (hx.bounded.act e) ?_
  intro D z hz
  simpa only [S.act_mul, S.act_refl] using (hx.check hz).act (e.mul (.refl D))

lemma sum_iff (a : A.Same B) :
    Face P s (fun t => S.sum a (x t) (y t)) ↔ Face P s x ∧ Face P s y := by
  have step {D} {z : Ω → S D} :
      Performs P.T s (fun t => S.mul (S.sum a (x t) (y t)) (z t)) ↔
      Performs P.T s (fun t => S.mul (x t) (z t)) ∧ Performs P.T s (fun t => S.mul (y t) (z t)) := by
    rw [← Performs.sum_iff (a.mul .rfl),
      ← funext (fun t => S.act_sumMul a (x t) (y t) (z t))]
    exact ⟨fun h => h.act _, Performs.of_act _⟩
  constructor
  · intro h
    obtain ⟨bx, by'⟩ := h.bounded.of_lmsSum
    exact ⟨P.face bx (fun _ _ hz => (step.mp (h.check hz)).1),
      P.face by' (fun _ _ hz => (step.mp (h.check hz)).2)⟩
  · rintro ⟨hx, hy⟩
    exact P.face (hx.bounded.lmsSum a hy.bounded)
      (fun _ _ hz => step.mpr ⟨hx.check hz, hy.check hz⟩)

lemma sum (hx : Face P s x) (a : A.Same B) (hy : Face P s y) :
    Face P s (fun t => S.sum a (x t) (y t)) :=
  (sum_iff a).mpr ⟨hx, hy⟩

lemma shift (hx : Face P s x) {h} (hh : h ∈ J.h) :
    Face P s (fun t => shift (x t) (h t)) := by
  refine P.face (hx.bounded.btShift (J.bounded hh)) ?_
  intro _ z hz
  simpa only [S.shift_mul] using (hx.check hz).shift hh

end Face

lemma word_face (h : ∀ {A} {x : Ω → S A}, x ∈ g A → Face P s x)
    (hx : In J S g x) : Face P s x := by
  induction hx with
  | var hx => exact h hx
  | const x => exact P.face_of_mem (P.full.closed.const x)
  | act e _ ih => exact ih.act e
  | sum a _ _ i j => exact i.sum a j
  | mul _ _ i j => exact i.mul j
  | shift hh _ ih => exact ih.shift hh

lemma Face.mem_of_rank (hx : Face P s x) (hs : s.Nonempty)
    (hr : J.source (fun t => rk (x t)) = rk (x J.center)) :
    x ∈ P.m A := by
  let g : Gens S Ω := fun _ =>
    {x | Face P s x ∧ J.source (fun t => rk (x t)) = rk (x J.center)}
  have hg : Joint J S g := by
    have hb : ∀ {A} {x}, x ∈ g A → HasBound x := fun h => h.1.bounded
    refine ⟨hb, fun h => h.2, ?_⟩
    intro A u hu z
    have f := word_face (fun h => h.1) hu
    have t := (P.T.map A).gap_le f.bounded (.const z)
    rw [Transfer.map_const, f.performs.eq_of_rank hs (hu.rank (fun h => h.2))] at t
    exact t
  have sub : P.m ≤ g :=
    fun _ _ hx => ⟨P.face_of_mem hx, P.full.1.rank hx⟩
  exact P.full.2 hg sub A ⟨hx, hr⟩

lemma Face.mem (hx : Face P Set.univ x) : x ∈ P.m A :=
  hx.mem_of_rank ⟨.pos, trivial⟩ (by rw [← (P.T.map A).rank hx.bounded, hx.performs.eq])

lemma mem (P : Panel J S) (bx : HasBound x)
    (h : ∀ ⦃B⦄ ⦃y : Ω → S B⦄, P.Test Set.univ y →
      P.T.map _ (fun t => S.mul (x t) (y t)) = S.mul (x J.center) (y J.center)) :
    x ∈ P.m A :=
  (P.face (s := Set.univ) bx (fun _ _ hy => .of_eq (bx.lmsMul hy.bounded) (h hy))).mem

end Panel

variable {i : Side}

lemma Signed.face (hx : Signed J S g i x) (P : Panel J S) (h : g ≤ P.m) :
    P.Face {i} x :=
  hx h P.full P.T P.sends

theorem signed_of_face (hx : ∀ P : Panel J S, g ≤ P.m → P.Face {i} x) :
    Signed J S g i x := by
  intro m h hm T ht
  exact hx ⟨m, hm, T, ht⟩ h

end OAI.NumberTheory.Langlands.Rack
