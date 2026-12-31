module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Ember

/-!
# A vacancy move between two tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open CategoryTheory DG

open scoped Ac

open Filter Topology Stem Db

variable {I : Type} {U : UFrame I} {A B : I → Heart}
variable [Db.Law]

def Seals (s : Family A B) (X : (yard U A).Obj) :=
  Soft (pure ()) (fun _ => s) X

def Good (U : UFrame I) (s : Family A B) (X : Entries A) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, bill ((s i).g.app (X i)) ≤ ε

structure Vac (U : UFrame I) (e : Test A B) (s : Family A B) : Prop where
  paid : Paid U e
  src : ∀ᶠ i in U.f, (s i).src.Exact ∧ ∀ X, len _ ((s i).src X) = len _ (e i X)
  paidDst : Paid U (dst s)

lemma seals_stable (s : Family A B) : (yard U A).triCat.Stable (Seals s) :=
  soft_stable _ _

variable {e : Test A B} {s : Family A B}

omit [Db.Law] in
lemma Vac.funds (h : Vac U e s) : Funds (pure ()) (fun _ => s) U := by
  obtain ⟨M,n,m⟩ := h.paidDst.budget
  refine ⟨M,n, eventually_pure.mpr ⟨?_,m⟩⟩
  obtain ⟨L,l⟩ := h.paid
  exact ⟨L, (h.src.and l).mono fun _ a =>
    ⟨a.1.1, fun X => (a.1.2 X).le.trans (a.2.2 X)⟩⟩

omit [Db.Law] in
lemma Good.wet {X} (h : Good U s X) : Wet U (pure ()) (fun _ => s) X :=
  fun ε p => eventually_pure.mpr (h ε p)

lemma Vac.seals (h : Vac U e s) {X} (g : Good U s X) :
    Seals s (skiff U X) :=
  g.wet.soft h.funds

lemma Chill.seals {tips} {X} (c : Chill (U := U) B tips X)
    (h : Vac U e s) (g : ∀ Y, tips Y → Good U s Y) :
    Seals s X :=
  c Unit _ _ h.funds (fun _ y => (g _ y).wet)

lemma Vac.r (h : Vac U e s) {X} (z : Seals (U := U) s X) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ i in U.f, (price _).r base (runTest (dst s) X i) ≤
      (price _).r base (runTest e X i) + ε := by
  filter_upwards [h.paid.exact,h.src,eventually_pure.mp (z ε p)] with i a b c
  obtain ⟨Y,⟨w⟩⟩ := repres (X i)
  have eq := (rep_len ((mark a).rep w)).symm.trans
    ((b.2 Y).symm.trans (rep_len ((mark b.1).rep w)))
  refine (sub_le_iff_le_add'.mp ((le_abs_self _).trans
    (((price _).abs_r_sub_le_cost base (atV (opMap (s i).g) (X i))).trans c))).trans ?_
  exact (congrArg (· + ε) eq.symm).le

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
