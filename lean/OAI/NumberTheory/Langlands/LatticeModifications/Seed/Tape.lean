module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Pass
public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Turntable.Labor

/-! # Etched stencil and its crew -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed

open Filter FieldSetup Pin Real
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}
    {s : Bool} {t : S.clock.Color} {m : Micro} {u : ℝ}

variable {x : Chip} {L : Lathe S.clock x m} {g δ : ℝ} {n : ℕ}
  {τ : Type} {P : τ → SeedPatch q s}
  {B : Roller L P u δ}

structure Tape (B : Roller L P u δ) (I : Type) where
  y : B.Group × I → q.Pair
  h : B.Group × I → Offset S.n F
  d : B.Group × I → S.clock.Osc → ℝ
  mark i : B.Mark i.1.1 (h i) (y i) (d i)
  press i : ∃ k, L.o.Press u (B.table.focus i.1) k (d i)

variable {I : Type} (T : Tape B I)

abbrev Tape.z (i) := B.abs i.1.1 (T.h i)

lemma Tape.stamp (i) {e} (he : m.Wrap e) :
    (B.Y i.1.1).Stamp u L.v e (T.y i) (T.z i) (T.d i) := by
  obtain ⟨_,p⟩ := T.press i
  obtain ⟨lo,hi⟩ := Roller.seats_of_press he p
  have mark := T.mark i
  exact ⟨mark.mask,mark.label,⟨lo,fun j =>
    (hi j).trans (add_le_add le_rfl (half_le_self (mul_pos B.hu he.pos).le))⟩,
    mark.pitch,mark.exact.mem,fun _ _ => mark.exact.upper _⟩


def Tape.extend {J : Type} (w : B.Group × I × J → Offset S.n F)
    (hw : ∀ i, T.h (i.1,i.2.1) * w i ∈ field S m) : Tape B (I × J) where
  y i := (T.y (i.1,i.2.1)).offset (w i)
  h i := T.h (i.1,i.2.1) * w i
  d i := T.d (i.1,i.2.1)
  mark i := (T.mark (i.1,i.2.1)).offset (hw i)
  press i := T.press (i.1,i.2.1)

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {D : Vox R p C} {f : Fleet R p}

namespace Stand
variable {w : Chip} (st : Stand B g n) (pass : Pass q s L.v m u g n t D w)

def set (i : B.Tile) : Show q s t m u :=
  ⟨_,B.lens i,_,_,_,_,L.hm,B.hu,pass.hb,st.wg,pass.hw,pass.hz,pass.ht,
    pass.has _ (Roller.lens_tier st i)⟩

lemma test (i) : (st.set pass i.1.1).Test (T.y i) (T.d i) True := by
  obtain ⟨_,pr⟩ := T.press i
  have mark := T.mark i
  exact ⟨Roller.seats_of_press st.wg pr,mark.pitch,
    mark.exact.mem,mark.close st.trim,
    fun _ _ _ => mark.exact.upper _⟩

include st pass
lemma clear (i k) :
    D.ClearSong w (song s t (m := m) k (T.y i)) :=
  pass.clear _ ((T.mark i).tier st) _

end Stand

variable [SemTensor C]

structure Crew (B : Roller L P u δ) (g : ℝ) (n : ℕ) (t : S.clock.Color)
    (D : Vox R p C) (w : Chip) (b : TrimBits) where
  pass : Pass q s L.v m u g n t D w
  k : Fin m.trunc
  power : pass.Power k L.a
  bank : Finset m.Leaf
  radial : some (k,false) ∈ b.hands m
  keep : bank ⊆ b.hands m
  disjoint : some (k,false) ∉ bank
  cold : D.Cold w m bank P t u L.v (u * L.top)

variable [Fintype τ] [Fintype I] {w : Chip} {b : TrimBits}

def Crew.labor (A : Crew B g n t D w b) (st : Stand B g n)
    (card : Fintype.card (B.Group × I) ≤ exp (m.lg ^ 20)) :
    B.table.Labor D w b t P T.y T.d where
  n := A.k
  bank := A.bank
  radial := A.radial
  keep := A.keep
  disjoint := A.disjoint
  lease i := ⟨st.set A.pass i,fun _ => rfl,A.power.1,A.power.2⟩
  cold := A.cold
  slot i := i.1
  z := T.z
  ok i := ⟨(T.mark i).mask,(T.mark i).label,(T.mark i).shell⟩
  sep i j := (T.mark i).sep (T.mark j)
  clear := st.clear T A.pass
  press := T.press
  test := st.test T A.pass
  card := card

end OAI.NumberTheory.Langlands.LatticeModifications.Seed
