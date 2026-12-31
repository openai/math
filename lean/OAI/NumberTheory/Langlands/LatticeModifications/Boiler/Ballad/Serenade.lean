module

public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Ballad.Release
public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Turntables

/-!
# A gift through either face

A finite set of paired jobs with a common output. Clearance from
either density test (solo or bank). The input must have a large
enough aperture; the parameter sleeve can be rebased if wearing
the appropriate mark.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Boiler

open Mirror Filter Hum
open scoped Ac ENNReal

namespace Ballad

open CategoryTheory.Langlands

variable [Serre.Available.{0}]
variable {I J : Type} {U : UFrame I} {V : UFrame J} {g : J × I → Gear}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  {k : ∀ t, Tone.Clef (g t) (C t.2)} {P : Depot J} {v : Viewport U}
local notation "R" => V.prod U
local notation "w" => v.outer V

variable {K : Type} [Fintype K] [Nonempty K]
variable {ι : Type} [Fintype ι]

section
variable {h u : ℝ} (x y : K → Ballad (C := C) k P V v (Fintype.card ι) h u)
  (z : Ballad (C := C) k P V v (Fintype.card ι) h u)
  (f : ∀ j, Pair (x j).X (y j).X z.X)

def Chorus (T : Crystal.Tolerance) : Prop :=
  ∃ p : ∀ j, Duet (x j) (y j) z (f j),
    BoxWindow.Bank ι (fun j => (x j).window) (fun j => (y j).window) z.window
      (fun j => (p j).send) T


def Plays (T : Crystal.Tolerance) :=
  Fintype.card K = 1 ∧ Chorus x y z f T ∨
  T.N ≤ Fintype.card K ∧ ∃ g,
    Chorus y x z g T ∧ ∀ j, ∀ᶠ i in (R).f, f j i = turn (g j) i

variable {x y z f}
omit [Nonempty K] in
lemma Chorus.power {T} (hc : Chorus x y z f T)
    {D E : Wire g} (hd : Light D) (he : Light E) :
    Chorus (fun j => (x j).power hd) (fun j => (y j).power he)
      (z.power (Tone.Radio.light_pair hd he)) (fun j => Hum.power (f j) D E) T := by
  obtain ⟨p,b⟩ := hc
  exact ⟨fun j => (p j).power hd he,b⟩

end

variable (api : GiftAPI)
include api

variable (o : Order (Fintype.card ι)) {θ : ℝ} {x y : K → Ballad (C := C) k P V v (Fintype.card ι) o.h o.u}
  {z : Ballad (C := C) k P V v (Fintype.card ι) o.h o.u}
variable (pos : 0 ≤ θ)
  (large : ∀ j, (x j).radius ≤ o.C)
  (full : ∀ j, o.h * (o.u * vol (Fintype.card ι) o.b) - (y j).weight o.b + θ ≤ o.thresh)
  {q : ∀ j, Cut (y j).X}
  (wear : ∀ j, (y j).Wears o.b (q j))

include pos large full wear

lemma forward {f} (hc : Chorus x y z f o.T) (one : Fintype.card K = 1) :
    GiftCore R f (fun j => (x j).s) (fun j => (y j).loan (q j)) z.s
      (.ofReal θ) (.ofReal o.loss) := by
  obtain ⟨p,b⟩ := hc
  rw [← zero_add (ENNReal.ofReal o.loss)]
  refine api.gives (o := o) pos {
    input := fun j => (x j).sale o
    param := fun j => (y j).bill o (q j)
    dest := z.sale o
    pair := fun j => (p j).pairing o (x j).s.base (q j) z.s.base
    detects := fun j => (x j).found o (large j)
    crown := fun j => (y j).crown o (wear j) (full j)
    charges := z.charges o
    clear := fun hu => Or.inl ⟨one, ?_⟩
  }
  exact b.density o.pos (fun j => hu.trans_eq (x j).density.symm)
    (fun j => hu.trans_eq (y j).density.symm) (hu.trans_eq z.density.symm) o.L_pos o.width
    (fun j => (x j).watt) (fun j => (y j).watt) z.watt (fun j => (p j).feed)

lemma backward {f} (hc : Chorus y x z f o.T) (many : o.T.N ≤ Fintype.card K) :
    GiftCore R (fun j => turn (f j)) (fun j => (x j).s) (fun j => (y j).loan (q j)) z.s
      (.ofReal θ) (.ofReal o.loss) := by
  obtain ⟨p,b⟩ := hc
  rw [← zero_add (ENNReal.ofReal o.loss)]
  refine api.gives (o := o) pos {
    input := fun j => (x j).sale o
    param := fun j => (y j).bill o (q j)
    dest := z.sale o
    pair := fun j => swap_pairing ((p j).pairing o (q j) (x j).s.base z.s.base)
    detects := fun j => (x j).found o (large j)
    crown := fun j => (y j).crown o (wear j) (full j)
    charges := z.charges o
    clear := fun hu => Or.inr ⟨many, ?_⟩
  }
  exact b.density o.pos (fun j => hu.trans_eq (y j).density.symm)
    (fun j => hu.trans_eq (x j).density.symm) (hu.trans_eq z.density.symm) o.L_pos o.width
    (fun j => (y j).watt) (fun j => (x j).watt) z.watt (fun j => (p j).feed)

lemma gift {f} (play : Plays x y z f o.T) :
    Gift R f (fun j => (x j).s) (fun j => (y j).loan (q j)) z.s
      (.ofReal θ) (.ofReal o.loss) := by
  rcases play with ⟨one,hc⟩ | ⟨many,f',hc,eq⟩
  · intro D E hd he
    exact forward api o (x := fun j => (x j).power hd) (y := fun j => (y j).power he)
      (q := fun j => carry (q j) E) pos large full
      (fun j => (y j).wears_power (wear j) he) (hc.power hd he) one
  · refine gift_congr eq (turn_gift ?_)
    intro D E hd he
    exact backward api o (x := fun j => (x j).power hd) (y := fun j => (y j).power he)
      (q := fun j => carry (q j) E) pos large full
      (fun j => (y j).wears_power (wear j) he) (hc.power he hd) many

end Ballad
end OAI.NumberTheory.Langlands.LatticeModifications.Boiler
