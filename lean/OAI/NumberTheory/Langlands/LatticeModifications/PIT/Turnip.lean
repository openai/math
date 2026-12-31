module

public import OAI.NumberTheory.Langlands.LatticeModifications.Aglet

/-! # Horizontal clearing -/

@[expose] public section

noncomputable section


/-!
External counterpart of tester challenge reversal. Input aim arrows
may have zero width gap! But denominator is an insertion as above;
one strict backstep at a time suffices.

General legality-changing form is for changing window in D. Two ways to
use:
* Chase only: `peel = False`, `g = H.guard`. Compare big
  hedge with a subset of seeds. Same legality on common.
* Straight only: `peel = True`, `g` a stricter guard. Express every
  big edge in narrow span with same hedge except guard.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

/-- Coin insertion charter on a hedge. -/
structure Turnip (M : Machine I) where
  /-- Coin predicate, used when width zero, backed, guarded. -/
  green {Y} : Coins M Y → Prop
  /-- Equality criterion. -/
  agrees {a b} : Shoot M a b → Shoot M a b → Prop

def fields (U : UFrame I) (r : Region M) {Y} (g : Coins M Y) : Prop :=
  ∀ᶠ i in U.f, (M.bench i).s.Supports (r i) (g i)

def permits (U : UFrame I) (G : Guard M) {a b} (f : Shoot M a b) : Prop :=
  ∀ᶠ i in U.f, G.accepts i (f.val i)

def permitsSow (U : UFrame I) (G : Guard M) {Y} (g : Coins M Y) : Prop :=
  ∀ᶠ i in U.f, ∀ E, G.accepts i (seedCar M i (g i) E)

namespace Turnip

open Aglet

variable (T : Turnip M) (H : Hedge M)


structure Nice (x : Aglet I) (g : Coins M x.w) : Prop extends H.Ready x where
  blank : x.width = 0
  green : T.green g
  supports : fields H.st.U H.region g
  permits : permitsSow H.st.U H.guard g

/-- One aim arrow and one denominator arrow. -/
structure Petition (M : Machine I) where
  a : Aglet I
  c : Grain M.N
  b : Grain M.N
  f : Shoot M (a.root M) b
  d : Shoot M c b

/-- Simple insertion. -/
inductive Sown : {c b : Grain M.N} → Shoot M c b → Prop
| intro (c) (x) (g : Coins M x.w) (d : Shoot M c (c.plus x)) :
    T.Nice H x g → Free H.st.U c.ag x →
    d.Same H.st.U (sow g c (c.ag+x)) →
    Sown d

inductive Identity : {c b : Grain M.N} → Shoot M c b → Prop
| intro (c) : Identity (Shoot.id M c)

structure Asks (peel : Prop) (p : Petition M) : Prop where
  a : H.Ready p.a
  c : H.Grown p.c
  b : H.Grown p.b
  f : H.Legal p.f
  d : (peel ∧ Identity p.d) ∨ (¬peel ∧ T.Sown H p.d)

/-- Reversal. Width order of y implicit in application.
`x` shifts p.a to width zero; y shift current width ≥0 even for p.c
since x.width + p.c.width ≥ 0 follows from denominator type. -/
def Paid (G : Guard M) (p : Petition M) (x : Aglet I) :=
  ∃ v : Coins M (p.a + x).w, T.green v ∧ fields H.st.U H.region v ∧
    permitsSow H.st.U G v ∧
    ∃ y : Shoot M 1 (p.c.plus x), permits H.st.U G y ∧
      (∀ᶠ i in H.st.U.f, (M.bench i).s.Supports (H.region i) (y.val i).arr) ∧
      T.agrees
        ((sow v 1 (p.a+x)).seq (p.f.plus x))
        (y.seq (p.d.plus x))

/-- One trial. -/
structure Trial (p : Petition M) (x : Aglet I) (m : I → Marker) : Prop
    extends H.Ready x where
  white : H.st.F.White (p.a.width + x.width)
  mark : ∀ᶠ i in H.st.U.f, (m i).For H.st.F ∧ H.st.Gate (m i) ∧
    (H.st.K i).Marked (x.w i) (m i)
  after : ∀ᶠ i in H.st.U.f, (H.st.K i).Before
    (p.a.w i ∪ p.b.w i ∪ p.c.w i) (x.w i)

def diag (w : Qty) (x : ℕ → Aglet I) (n : I → ℕ) : Aglet I :=
  ⟨fun i => (x (n i)).w i, w⟩

def slow (U : UFrame I) (P : (I → ℕ) → Prop) :=
  ∃ b : I → ℕ, Tendsto b U.f atTop ∧
    ∀ n, Tendsto n U.f atTop → (∀ᶠ i in U.f, n i ≤ b i) → P n

open scoped Topology

structure Pink (x : Aglet I) (m : I → Marker) : Prop extends H.Ready x where
  white : H.st.F.White x.width
  mark : ∀ᶠ i in H.st.U.f, (m i).For H.st.F ∧ H.st.Gate (m i) ∧
    (H.st.K i).Marked (x.w i) (m i)

def Pinkish (Y : ℕ → Aglet I) (m : ℕ → I → Marker) :=
  (∀ n, Pink H (Y n) (m n)) ∧ Tendsto (fun n => (Y n).width) atTop (𝓝 0)

structure Strong (G : Guard M) (peel : Prop) : Prop where
  same {a b} {f g f' g' : Shoot M a b} :
    T.agrees f g → f.Same H.st.U f' → g.Same H.st.U g' →
      T.agrees f' g'
  /-- Agreement of columns is insensitive to shifts. -/
  repot {b} {f g : Shoot M 1 b} :
    T.agrees f g → ∀ x, Free H.st.U b.ag x →
      T.agrees (f.plus x) (g.plus x)
  /-- Coin freshness. -/
  mint (Y : ℕ → Aglet I) (m : ℕ → I → Marker) (r : Region M) :
    Pinkish H Y m →
    (∀ᶠ i in H.st.U.f, (M.bench i).S.Bank (r i) ∧ r i ≤ H.region i) →
      slow H.st.U fun n =>
        let x := diag 0 Y n
        H.Ready x → ∃ g : Coins M x.w, T.green g ∧ permitsSow H.st.U G g ∧ fields H.st.U r g
  /-- Withdrawal by trial. -/
  pay (p : Petition M) :
    T.Asks H peel p →
      ∀ (X : ℕ → Aglet I) (m : ℕ → I → Marker),
        (∀ n, Trial H p (X n) (m n)) →
        Tendsto (fun n => (X n).width) atTop (𝓝 (-p.a.width)) →
          slow H.st.U fun n =>
            let x := diag (-p.a.width) X n
            H.Ready x → T.Paid H G p x

end Turnip
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
