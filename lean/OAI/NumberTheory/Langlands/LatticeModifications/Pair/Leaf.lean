module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Register
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.ProgramBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cylinder
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Leafwise reading formula

Partition-level program readouts are additive over the leaves, simply by
functoriality under register maps compatible with input cuts. No additivity
of the leaf cost as a function on masks is needed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open CategoryTheory.Langlands

open scoped Ac

namespace Program

variable {S : Ac} [Tensor S] [Abel S] [TensorExact S]
  {X Y a b : S} (p : Program X)

theorem mapCut (f : Mor a b) {U : Sb (X ⊗ₒ a)} {V : Sb (X ⊗ₒ b)}
    (h : U ≤ (X ◁ₐ f).pull V) :
    p.after U ≤ (p.wire ◁ₐ f).pull (p.after V) := by
  rw [after, after]
  refine sup_le (le_trans ?_ (Mor.pull_mono _ le_sup_left))
    (le_trans ?_ (Mor.pull_mono _ le_sup_right))
  · rw [← Mor.seq_pull, assoc_wl, Mor.seq_pull, ← left_pull]
    exact Mor.pull_mono _ (AF.sub_mono _ h)
  · obtain ⟨_, g, e⟩ := p.cut.exists_range
    rw [← e, right_range, right_range, ← Mor.push_le_iff, ← Mor.range_seq, wr_seq_wl,
      ← wl_seq_wr]
    exact Mor.range_seq_le ..

theorem mapSecond (f : Mor a b) {U : Sb (Y ⊗ₒ X ⊗ₒ a)} {V : Sb (Y ⊗ₒ X ⊗ₒ b)}
    (h : U ≤ (Y ◁ₐ X ◁ₐ f).pull V) :
    p.second U ≤ (Y ◁ₐ p.wire ◁ₐ f).pull (p.second V) := by
  have k : (cross _ _ _).hom.pull (p.second U) ≤
      (cross _ _ _).hom.pull ((Y ◁ₐ p.wire ◁ₐ f).pull (p.second V)) := by
    rw [← Mor.seq_pull, ← cross_nat, Mor.seq_pull, second_cross, second_cross]
    apply mapCut
    rw [← Mor.seq_pull, cross_nat, Mor.seq_pull]
    exact Mor.pull_mono _ h
  simpa only [← Mor.seq_pull, cross_cross, Mor.aid_pull,
    ← Mor.seq_assoc, Mor.aid_seq] using
    Mor.pull_mono (cross _ _ _).hom k

end Program

/-- Gluing a cut from components using both directions of functoriality. -/
theorem glueCut {C : Ac} [Abel C] {I : Type} [Fintype I]
    {X : I → C} (B : BiproData X) (U : Sb B.obj) (V : ∀ i, Sb (X i))
    (hp : ∀ i, U ≤ (B.proj i).pull (V i)) (hi : ∀ i, V i ≤ (B.incl i).pull U) :
    U = meet (fun i => (B.proj i).pull (V i)) := by
  refine le_antisymm (le_meet.mpr hp) ?_
  intro x hx
  suffices (aid B.obj).act x ∈ U by simpa
  rw [← B.total, Mor.sum_apply]
  refine Sb.sum_mem _ fun i _ => ?_
  rw [Mor.seq_apply]
  exact Mor.mem_pull.mp (hi i (Mor.mem_pull.mp (meet_le _ i hx)))

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]

namespace Program

variable {X Y : S}

theorem read_meet [TensorExact S] {I : Type} [Fintype I] {Z : I → S} (B : BiproData Z)
    (p : Program X) (q : Program Y) (U : ∀ i, Sb (X ⊗ₒ Y ⊗ₒ Z i)) :
    p.read q (len S) (meet fun i => (X ◁ₐ Y ◁ₐ B.proj i).pull (U i)) =
      ∑ i, p.read q (len S) (U i) := by
  let B' := (tLeft p.wire).mapBipro ((tLeft q.wire).mapBipro B)
  let C := (tLeft X).mapBipro ((tLeft Y).mapBipro B)
  let V := meet fun i => (C.proj i).pull (U i)
  suffices e : p.after (q.second V) =
      meet (fun i => (B'.proj i).pull (p.after (q.second (U i)))) by
    change len S (p.after (q.second V)).quot = _
    rw [e]
    refine (biproCodim B' _).trans ?_
    rw [finsum_eq_sum_of_fintype]
    rfl
  apply glueCut B'
  · exact fun i => p.mapCut _ (q.mapSecond (B.proj i) (meet_le _ i))
  · intro i
    refine p.mapCut _ (q.mapSecond (B.incl i) ?_)
    change _ ≤ (C.incl i).pull V
    rw [show V = _ from rfl, pull_meet, le_meet]
    intro j
    rw [← Mor.seq_pull]
    by_cases e : i = j
    · subst j; simp [C.diag]
    · simp [C.off e]

end Program

namespace Deal

variable {x : Hall S} {y : Hall S} {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}
  (d : Deal x y M) (g : Booth x) (b : Booth y)

/-- Singleton pad before checking masks. Need not present Ω. -/
def leaf (a : M) : Pad g.station b.station :=
  ⟨tUnit S, fun i j => (_ ◁ₐ (tRUnit _).hom).pull (d.ker (g.idx i) (b.idx j) a)⟩

variable [TensorExact S]

theorem read_leaf (r : Finpartition Ω) (p : Run g.station) (q : Run b.station) :
    (d.pad g b r).read p q = ∑ a ∈ r.parts, (d.leaf g b a).read p q := by
  let B := biproData (fun _ : r.parts => tUnit S)
  have e : (d.pad g b r).box = meet fun i =>
      (_ ◁ₐ _ ◁ₐ B.proj i).pull (d.leaf g b i).box := by
    change meet _ = _
    congr 1
    funext i
    change (_ ◁ₐ regProj _ i).pull _ = (_ ◁ₐ _ ◁ₐ B.proj i).pull
      ((_ ◁ₐ (tRUnit _).hom).pull _)
    rw [← Mor.seq_pull, ← wl_seq]
    rfl
  rw [Pad.read, e]
  exact (Program.read_meet B _ _ _).trans (Finset.sum_attach _ (fun a => (d.leaf g b a).read p q))

theorem bracket_leaf (r : Finpartition Ω) (K L) (p : Chord g.station) (q : Chord b.station) :
    (d.pad g b r).bracket K L p q = ∑ a ∈ r.parts, (d.leaf g b a).bracket K L p q := by
  simp only [Pad.bracket, read_leaf, Finset.mul_sum, ← Finset.sum_sub_distrib]

end Deal

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
