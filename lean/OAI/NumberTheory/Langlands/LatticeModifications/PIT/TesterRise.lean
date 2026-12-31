module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Band.TesterBand
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reader

/-!
# Launches of fresh motions

A motion in pure form on one-atom packets.
We ask for fresh motions advancing the label arbitrarily far.
They can be placed in prescribed roles and bank (possibly exterior);
and before a prescribed stamp.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Cube

variable {I D ι : Type} {M : Machine I} {n : ℕ}

structure Launch (M : Machine I) (D : Type) where
  n : ℕ
  fee : Entry I D
  q : Motion M n

variable [AddCommGroup D]

namespace Launch

variable (l : Launch M D)

def all (i : I) : Tokens :=
  Finset.univ.biUnion fun v => undeg ((l.q i).gain v)

@[instance_reducible]
def obj (v : Vtx l.n) : Sheet M.N D :=
  ⟨fun i => .single ((l.q i).atV v), level v • l.fee⟩

@[instance_reducible]
def board : Board M D l.n where
  obj := l.obj
  map e := fun i j => fun _ _ => (l.q i).walk j e

/-- Launch eligible in roles r and bank b, including the
authorization as a motion. -/
structure OK (e : Edict M D ι) (r : Roles I) (b : Region M) : Prop where
  sound : ∀ᶠ i in e.st.U.f, (l.q i).Sound ∧ (l.q i).HasWidth (l.fee.year i)
  width : Approaches e.st.U e.st.F l.fee.year l.fee.width
  usage : Usage e.st.U e.st.K e.st.F r l.all
  support {v w} (h : v ≤ w) : (l.board.map h).Uses e.st.U b
  guard {v w} (h : v ≤ w) : e.guard.OK e.st.U (l.board.map h)
  motion (q) : (∀ᶠ i in e.st.U.f, q i = l.q i) → e.motion l.fee q

end Launch

def apartFrom (s : Station I) (A B : I → Tokens) :=
  ∀ᶠ i in s.U.f, Disjoint (A i) (B i)

/-- Rise criterion: every (rational) interior advance can be
achieved by a motion in any syndetic roles and bank;
it can avoid an arbitrary inventory and precede any stamp.
Optionally ask an extra property of the motion (`good`). -/
def Edict.Rise (e : Edict M D ι) (good : Launch M D → Prop := fun _ => True) :=
  ∀ z, e.head.cone.Pos (Lab.qr z) →
  ∀ r b, ManyRoles e.st.U r → BankZone e.st.U b →
  ∀ A, RoleSpare e.st.U A →
  ∀ x : Stamp M, x.Normal e.st →
    ∃ l : Launch M D, l.OK e r b ∧ apartFrom e.st A l.all ∧
      e.st.Before l.all x.text ∧ e.head.lab l.fee = z ∧ good l

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
