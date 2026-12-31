module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Fling
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Volume
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Vac
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Bell
public import OAI.NumberTheory.Langlands.DG.Stem.Neg

/-!
# Playing a league at a specified beat
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open CategoryTheory DG

open scoped Ac

open Filter Topology Stem Db

variable {I : Type} {U : UFrame I} {A B : I → Heart}
variable [Db.Law]

section

omit [Db.Law]

lemma stable_shift {C : TriCat.{0}} {p} (h : C.Stable p) {X} (x : p X) (n : ℤ) :
    p (C.shift X n) := by
  induction n using TriCat.shift_ind
  · simpa
  · exact (h.susp (C.susp_shift X _)).symm

lemma r_move {C : TriCat.{0}} (P : Price C) (p : ℝ) (X : C) (n : ℤ) :
    P.r (p+n) (C.shift X n) = P.r p X := by
  induction n using TriCat.shift_ind
  · simp
  · rename_i n; push_cast; rw [← add_assoc,P.r_susp (C.susp_shift X n)]

end

lemma runTest_bell (e : Test A B) (n : ℤ) (X : (yard U A).Obj) :
    ∀ᶠ i in U.f,
      (price _).r (bell n) (runTest e ((yard U A).triCat.shift X (-n)) i) =
        (price _).r base (runTest e X i) := by
  rw [show bell n = base + ((-n : ℤ) : ℝ) by unfold bell base; push_cast; ring]
  filter_upwards [shift_year X (-n)] with i a
  exact ((price _).r_iso _ ((op (e i)).h.mapIso a.some ≪≫
    ((op (e i)).exact.shift _ _).some)).trans (r_move ..)

variable {e : Test A B} {stock tips : Entries A → Prop} {s : Family A B}

omit [Db.Law] in
lemma League.less {tips'} (h : League U e stock tips)
    (k : ∀ X, tips' X → tips X) :
    League U e stock tips' :=
  fun X x ε p δ d S j => h X x ε p δ d S (fun _ y => k _ (j _ y))

structure Compact (U : UFrame I) (e : Test A B) (stock tips : Entries A → Prop)
    (s : Family A B) : Prop where
  league : League U e stock tips
  lifts : ∀ X, stock X → ∀ᶠ i in U.f, Lifts (X i)
  vac : Vac U e s
  plays : ∀ X, tips X → Good U s X
  serves : ∀ X, stock X → Good U s X

/-- Find a cheap residual by attaching stock cells. -/
lemma Compact.play (h : Compact U e stock tips s)
    {C : TriCat.{0}} (F : C ⥤ (yard U A).Obj) [F.Additive]
    {p : C → Prop} (st : Stack p) (n : ℤ)
    (fits : ∀ X, stock X → FitsShift (D := (yard U A).triCat) p F (-n) (skiff U X))
    {W : (yard U A).Obj} (c : Chill B tips W) (x : Vol e W)
    {ε : ℝ} (eps : 0 < ε) :
    ∃ G Z, p G ∧ (yard U A).triCat.ext (F.obj G) W Z ∧
      ∀ᶠ i in U.f, (price _).r (bell n) (runTest (dst s) Z i) ≤ ε := by
  let D := (yard U A).triCat
  let W' := D.shift W n
  choose X ne using fun i => repres (W' i)
  let r := fun i => (ne i).some
  have cw : Chill B tips W' := stable_shift (chill_stable ..) c n
  have hit : Hit U e stock X (ε/2) := force h.vac.paid h.league
    (fed h.vac.paid (stable_shift vol_stable x n) r) (half_pos eps) r cw
  obtain ⟨V,Y,⟨⟨G,g,⟨i⟩⟩,v⟩,t,j⟩ := fling r h.vac.paid hit h.lifts
    ((st.fitsShift (D := D) F (-n)).and (stable_stack (seals_stable s)))
    (fun _ z => ⟨fits _ z,h.vac.seals (h.serves _ z)⟩)
  have y := (seals_stable s).right t v (cw.seals h.vac h.plays)
  have inv := D.shift_add W n (-n)
  rw [add_neg_cancel, TriCat.shift_zero] at inv
  refine ⟨G,D.shift Y (-n),g,(t.shift _).of_iso i.symm inv.some.symm (.refl _),?_⟩
  filter_upwards [runTest_bell (dst s) n Y, h.vac.r y (half_pos eps), j] with k a b d
  exact a.le.trans (b.trans ((add_le_add_left d _).trans_eq (add_halves _)))

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
