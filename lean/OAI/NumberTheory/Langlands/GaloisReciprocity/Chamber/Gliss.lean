module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Gap
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Music
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Comb
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Voice.Tuned.Return
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Voice.Tuned.ModRow
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Strikes
import OAI.NumberTheory.Langlands.Biscore.BiscoreGrid
import OAI.NumberTheory.Langlands.RankHomGrid

/-! Stack gaps are invariant under a small-shear comparison. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

variable {I : Type} {U : UFrame I} {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
  {b : Rig U R ι}

/-- A comparison after a small shear on a pivot `j`. -/
def Rig.Gliss (b : Rig U R ι) (u u' : ι → b.Sensor) (j : ι) : Prop :=
  ∃ v : b.Line j, v.Lifts (Pi.single j 1) ∧
    b.PairLower (b.stack Set.univ u 1) (b.move v.shear (b.stack Set.univ u' 1)) (Set.univ : Set ι).ncard

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {V : Voice b L}

namespace Voice.Tuned
variable [Nontrivial R] [Finite R] {r : ℝ} (h : V.Tuned r)
  {j : ι} {u u' : ι → b.Sensor}
include h


omit [DecidableEq ι] [Nontrivial R] in
lemma fix_ice_all (g) :
    (V.act g).mapScore (V.ice Set.univ) = (V.ice Set.univ).toScore := by
  have eq : ((b.pile Set.univ 0).move g).tag (-1) = (b.pile Set.univ 0).tag (-1) := by
    apply Rig.Pick.cold
    intro i a x y
    simp [Rig.Pick.orbit_move, b.orbit_pile, Rig.outside]
  exact ((h.pile_zero Set.univ).act g (-1)).trans (congrArg (fun x => (V.out x).toScore) eq)

omit [DecidableEq ι] [Nontrivial R] in
lemma ice_repr (t : Set ι) :
    V.ice t = V.fire tᶜ 0 + V.ice Set.univ := by
  have d : Disjoint tᶜ t := disjoint_compl_left
  have c := (h.pile_zero tᶜ).comm (h.pile_zero t) (b.apart_pile 0 0 d)
  rw [← t.compl_union_self, h.ice_union d]
  exact Score2.toScore_injective c.2.flip.neg_pos_add.symm

lemma fix_ice (v : b.Line j) (e : v.Lifts (Pi.single j 1)) (t : Set ι) :
    (V.act v.shear).mapScore (V.ice t) = (V.ice t).toScore := by
  rw [h.ice_repr t,Score2.toScore_add,RankHom.mapScore_add,h.fix_ice_all,
    h.fix_fire v e (u:=0) (fun k _ => h.row_zero k)]


lemma gap_gliss (a : V.ok (b.stack Set.univ u 1)) (c : V.ok (b.stack Set.univ u' 1))
    (g : b.Gliss u u' j) (t : Set ι) :
    V.gap Set.univ u t = V.gap Set.univ u' t := by
  obtain ⟨v,e,p⟩ := g
  have y := h.hot c
  have w : V.fire Set.univ u = V.out (b.move v.shear (b.stack Set.univ u' 1)) := by
    refine eq_of_pair_ge (h.fire_self a) ?_ ((h.hot a).gain (y.move _) p)
    rw [← y.act,RankHom.pair_mapScore,V.scale, one_mul]
    exact h.fire_self c
  rw [gap_ice, gap_ice,w,←y.act]
  conv_lhs => rw [←h.fix_ice v e]
  rw [RankHom.pair_mapScore,V.scale,one_mul]

lemma return_gliss (o : ∀ k, V.Row k (u k)) (o' : ∀ k, V.Row k (u' k))
    (g : b.Gliss u u' j) (k) :
    V.out (b.row k (u k)) = V.out (b.row k (u' k)) := by
  obtain ⟨v,e,p⟩ := g
  exact h.return_row v e (fun k _ => o k) (fun k _ => o' k) p trivial

end Voice.Tuned

open Pitch _root_.Filter
open scoped _root_.Topology

namespace Bank
variable (b : Bank R ι) (j : ι) (u w : ι → b.Y → b.g.S) (v : ι → b.g.S) (h : v j = 1)
local notation "all" => (Set.univ : Set ι)

omit [DecidableEq ι] in
private lemma listen_all (x y) :
    (b.pile all u).get x = (b.pile all u).get y ↔
      x.2 + (fun k => u k x.1) = y.2 + (fun k => u k y.1) :=
  ⟨fun e => funext fun k => by simpa [get_pile] using congrFun e ⟨k,trivial⟩,
    fun e => funext fun k => by simpa [get_pile] using congrFun e k⟩

lemma copies_pile (off : ∀ k, k ≠ j → w k = u k) {c : ℝ}
    (few : Few c (fun y => w j y - v ⬝ᵥ (fun k => u k y))) :
    Copies c (b.pile all u).get
      ((b.pile all w).trans (b.substGate (slide j v h)).port).get := by
  obtain ⟨_,_,m,g,l⟩ := few
  refine ⟨_,inferInstance,fun x => m x.1,g,fun x y e => ?_⟩
  have k : (fun k => w k x.1) - slide j v h (fun k => u k x.1) =
      (fun k => w k y.1) - slide j v h (fun k => u k y.1) := by
    funext k
    by_cases r : k=j
    · subst k
      simpa [slide_self] using l x.1 y.1 e
    · simp [slide_other _ _ _ _ r, off k r]

  rw [Port.get_trans,Port.get_trans,listen_all,listen_all,
    ← (slide j v h).injective.eq_iff, map_add, map_add]
  suffices ∀ a z c d e f : ι → b.g.S, e - z = f - d →
      (a + z = c + d ↔ a + e = c + f) from this _ _ _ _ _ _ k
  intro a b c d e f eq
  rw [←add_left_inj (e-b), add_assoc a, show b+(e-b) = e by abel, eq,add_assoc c,
    show d+(f-d) = f by abel]

omit [DecidableEq ι] in
private lemma pair_copies (p q : Port (b.g.Mark all) b.Label) (bd : b.T.Bound)
    (ms : b.T.mass (b.g.Mark all) = (all).ncard)
    {c} (few : Copies c p.get q.get) :
    (all).ncard - 4*b.T.rate*c / 2 ≤ (b.T.tag p 1).pair (b.T.tag q 1) := by
  have g := bd.copies p q few
  rw [Score2.dist_eq, Score.d2_sq (Score2.l2 _) (Score2.l2 _),
    (b.T.hum_tag ..).pair_self,(b.T.hum_tag ..).pair_self, ms] at g
  linarith

end Bank

namespace Bank
variable (b : Bank R ι) (j : ι)

structure Slide where
  v : ι → b.g.S
  pivot : v j = 1
  red : ∀ k, b.g.red (v k) = (Pi.single j 1 : ι → R) k

instance : Nonempty (b.Slide j) := by
  refine ⟨⟨Pi.single j 1,Pi.single_eq_same ..,?_⟩⟩
  intro k
  by_cases h : k=j <;> simp [h]

end Bank
namespace Rig
variable (b)
local notation "all" => (Set.univ : Set ι)

lemma gliss (j : ι) (u w : ι → b.Sensor)
    (cost : I → ℝ) (h : Tendsto (fun i => 4*(b i).T.rate*cost i) U.f (𝓝 0))
    (bd : ∀ᶠ i in U.f, (b i).T.Bound)
    (ms : ∀ᶠ i in U.f, (b i).T.mass ((b i).g.Mark all) = (all).ncard)
    (off : ∀ k, k ≠ j → w k = u k)
    (few : ∀ᶠ i in U.f, ∃ v : (b i).Slide j, ∀ a,
      Few (cost i) (fun y => w j i a y - v.v ⬝ᵥ (fun k => u k i a y))) :
    b.Gliss u w j := by
  obtain ⟨v,hv⟩ := U.eventually_exists.mp few
  let l : b.Line j := ⟨fun i => (v i).v,fun i => (v i).pivot⟩
  refine ⟨l, fun i => (v i).red, ?_⟩
  intro a ha

  have t := (h.div_const 2).const_sub ((all).ncard : ℝ)
  filter_upwards [bd, ms, hv, t.eventually (lt_mem_nhds (a:=a) (by simpa using ha))]
    with i good mass few' hi pane
  refine le_trans (le_of_lt hi) ?_
  simp only [stack, move, Bank.move,Thermal.run_tag]
  apply Bank.pair_copies _ _ _ good mass
  apply Bank.copies_pile
  · intro k ne
    rw [off k ne]
  · exact few' pane

end Rig
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
