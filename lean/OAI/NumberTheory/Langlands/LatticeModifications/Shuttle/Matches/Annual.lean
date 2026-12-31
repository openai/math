module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Forge
public import OAI.NumberTheory.Langlands.DG.Stem.Bay.Pays

/-!
# The annual heart bay
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open CategoryTheory DG

open scoped Ac

open Filter Topology Stem Db

variable {I : Type} {U : UFrame I} {A B : I → Heart}
variable [Db.Law]

def harbor (U : UFrame I) (A : I → Heart) : Bay U where
  C i := Db (A i).C
  P i := price (A i).C

instance : (harbor U A).Coins where
  integral _ := integral _

abbrev yard (U : UFrame I) (A : I → Heart) := (harbor U A).germ

def skiff (U : UFrame I) (X : Entries A) : (yard U A).Obj :=
  fun i => (up _).obj (X i)

def runTest (e : Test A B) (X : (yard U A).Obj) : (yard U B).Obj :=
  fun i => (op (e i)).ob (X i)

def Budget (U : UFrame I) (e : Test A B) (M : ℝ) : Prop :=
  ∀ᶠ i in U.f, (e i).Exact ∧ ∀ X, len _ (e i X) ≤ M * len _ X

variable {e : Test A B}

omit [Db.Law] in
lemma Paid.exact (h : Paid U e) : ∀ᶠ i in U.f, (e i).Exact := by
  obtain ⟨_,h⟩ := h; exact h.mono fun _ a => a.1

omit [Db.Law] in
lemma Paid.budget (h : Paid U e) : ∃ M, 0 ≤ M ∧ Budget U e M := by
  obtain ⟨M,h⟩ := h
  refine ⟨max M 0, le_max_right .., h.mono fun i a => ⟨a.1,fun X =>
    (a.2 X).trans (mul_le_mul_of_nonneg_right (le_max_left ..) ((len _).nonneg _))⟩⟩

def Follows (e : Test A B) (f : (yard U A).Obj → (yard U B).Obj) : Prop :=
  ∀ X, ∀ᶠ i in U.f, Nonempty (f X i ≅ (op (e i)).ob (X i))

lemma follows_runTest : Follows e (U := U) (runTest e) :=
  fun _ => .of_forall fun _ => ⟨Iso.refl _⟩

variable {f : (yard U A).Obj → (yard U B).Obj}

lemma Follows.bound (a : Follows e f) {M} (b : Budget U e M) (X) :
    ∀ᶠ i in U.f, (price _).mass (f X i) ≤ M * (price _).mass (X i) := by
  filter_upwards [a X, b] with i g h
  rw [(price _).mass_iso g.some]
  exact (mark h.1).bound h.2 _

lemma Follows.pays (a : Follows e f) (p : Paid U e) :
    (harbor U A).Pays (harbor U B) f where
  high q X x := by
    filter_upwards [a X,p.exact,x] with i g h y
    exact (price _).high_iso (((mark h).high_low q _).1 y) g.some.symm
  low q X x := by
    filter_upwards [a X,p.exact,x] with i g h y
    exact (price _).low_iso (((mark h).high_low q _).2 y) g.some.symm
  mass := by
    obtain ⟨M,n,b⟩ := p.budget
    exact ⟨M,n,a.bound b⟩

lemma Follows.cost [RoofLaw] [BUP.Law] [U.CI] (a : Follows e f)
    {g} (c : (harbor U A).Costs (harbor U B) f g) {M} (b : Budget U e M) (V) :
    (harbor U B).price.mass (g V) ≤ M * (harbor U A).price.mass V := by
  obtain ⟨X,⟨i⟩⟩ := (harbor U A).matchNow.valid.exists_rep V
  have t := ((harbor U A).ticketsRep X).iso (.refl _) i
  exact le_of_tendsto_of_tendsto (c t).mass (t.mass.const_mul _) (a.bound b _)

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
