module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Ember

/-!
# Chill forces a hit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open CategoryTheory DG

open scoped Ac

open Filter Topology Stem Db

variable {I : Type} {U : UFrame I} {A B : I → Heart}
variable [Db.Law]

/-- Net of finer and finer test sets and tolerances. -/
abbrev Rect {R : Type} (p : R → Prop) :=
  ℕ × Finset (Subtype p)

namespace Rect

section
variable {R : Type} {p : R → Prop}

def set (t : Rect p) : Finset R :=
  t.2.map (Function.Embedding.subtype _)

def radius (t : Rect p) : ℝ := 1 / (t.1 + 1 : ℝ)

omit [Db.Law] in
lemma pos (t : Rect p) : 0 < radius t := by unfold radius; positivity

omit [Db.Law] in
lemma all (t : Rect p) : ∀ x ∈ set t, p x := by
  intro x h
  obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp h
  exact y.2

omit [Db.Law] in
lemma fine {x} (h : p x) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ t : Rect p in atTop, x ∈ set t ∧ radius t ≤ ε := by
  obtain ⟨n,h'⟩ := exists_nat_one_div_lt e
  filter_upwards [eventually_ge_atTop ((n,{⟨x,h⟩}) : Rect p)] with t a
  refine ⟨Finset.mem_map.mpr ⟨⟨x,h⟩,a.2 (Finset.mem_singleton_self _),rfl⟩,
    (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr a.1) 1)).trans h'.le⟩

end
end Rect

variable {e : Test A B} {tips stock : Entries A → Prop}

lemma force {X : Entries A} {ε : ℝ} (p : Paid U e) (L : League U e stock tips)
    (vol : ∃ M, ∀ᶠ i in U.f, len _ (e i (X i)) ≤ M) (eps : 0 < ε)
    {V : (yard U A).Obj} (r : ∀ i, Rep (X i) (V i)) (c : Chill (U := U) B tips V) :
    Hit U e stock X ε := by
  classical
  by_contra g
  choose s blk small using fun t : Rect tips =>
    (L X vol ε eps _ (Rect.pos t) _ (Rect.all t)).resolve_left g
  have funds : Funds atTop s U := by
    obtain ⟨M,n,b⟩ := p.budget
    refine ⟨M,n,.of_forall fun t => ⟨(blk t).paid,?_⟩⟩
    filter_upwards [b,(blk t).dst] with i a d
    exact ⟨d.1, fun Y => (d.2 Y).le.trans (a.2 Y)⟩
  have w Y (h : tips Y) : Wet U atTop s Y := by
    intro δ d
    filter_upwards [Rect.fine h d] with t a
    exact (small t Y a.1).mono fun _ z => z.trans a.2
  obtain ⟨t,k⟩ := (c _ _ _ funds w (ε/3) (by positivity)).exists
  obtain ⟨i,v,a,b,m⟩ := (k.and ((blk t).paid.exact.and
    ((blk t).dst.and (blk t).miss))).exists
  have z : ε/2 ≤ ε/3 := m.trans ((op_miss a b.1 _ (r i)).trans v)
  linarith only [z,eps]

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
