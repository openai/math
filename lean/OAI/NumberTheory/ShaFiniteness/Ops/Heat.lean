module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Part
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsAdd
public import OAI.NumberTheory.ShaFiniteness.Flags.Convex

/-!
# Local heater

The vertical lattice modification by one simple score flag at one place,
with arbitrary signed scores. Normalizing to nonpositive scores (by
subtracting the grid high endpoint) gives the lattice obtained by
successively imposing the gap modifications, low to high scores.

Here we only need a tower and a rank-preserving monotone reduction. We
show the heater has a grid-independent universal property of retaining
shifted levels; also volume change and index bounds from the successive
description. Finally we prove composition (ops: cheap comparisons) when
base-lattice reductions are exact for sums: shifted intersections of
levels are retained; these generate levels of the cone sum, giving
inclusion; then compare volumes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Tower

variable {H : Stage} {M : H.Motion}

structure Heater (X : Type*) [Flags X] (T : Tower M) where
  red : Obj X → T.Sub
  mono : Monotone red
  rank (a) : (red a).rank = len a
  bot : red ⊥ = ⊥
  top : red ⊤ = ⊤

namespace Heater

variable {X : Type*} [Flags X] {T : Tower M} (r : Heater X T)

def heat (x : X) (L : T.Lat) : T.Lat :=
  Classical.epsilon fun N => ∀ K, N ≤ K ↔
    ∀ t, L.sg ⊓ (r.red (cut x t)).sg ≤ (K.down t).sg

section
variable (g : Levels) (x : X) (L : T.Lat)

/-- Successive modification along a grid. -/
def run : Fin (g.n + 1) → T.Lat :=
  Fin.induction L (fun i => (r.red (cut x (g i.succ))).move (g.jump i))

lemma run_zero : r.run g x L 0 = L := rfl

lemma run_succ (i : Fin g.n) : r.run g x L i.succ =
    (r.red (cut x (g i.succ))).move (g.jump i) (r.run g x L i.castSucc) := by
  rw [run, Fin.induction_succ, run]

lemma run_le (i) : r.run g x L i ≤ L := by
  induction i using Fin.induction with
  | zero => rw [run_zero]
  | succ i ih =>
    rw [run_succ]
    exact (Tower.Sub.move_le _ (g.jump_pos i).le _).trans ih

lemma kept (i) :
    L.sg ⊓ (r.red (cut x (g i))).sg ≤ (r.run g x L i).sg := by
  induction i using Fin.induction with
  | zero => rw [run_zero]; exact inf_le_left
  | succ i ih =>
    rw [run_succ]
    intro z hz
    refine Tower.Sub.mem_move_of_mem (ih ⟨hz.1, ?_⟩) hz.2
    exact r.mono (antitone_cut x (g.lt_succ i).le) hz.2

private lemma down_le_down_iff {P Q : T.Lat} {s t : ℝ} :
    P.down s ≤ Q.down t ↔ P ≤ Q.down (t - s) := by
  constructor
  · intro h
    simpa [Lat.down_down, sub_eq_add_neg] using Lat.down_mono (-s) h
  · intro h
    simpa [Lat.down_down] using Lat.down_mono s h

lemma anti (K : T.Lat) :
    Antitone fun i => r.run g x L i ≤ K.down (g i) := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i h
  rw [run_succ] at h
  simpa [down_le_down_iff, Levels.jump] using (Tower.Sub.down_le_move ..).trans h

variable {g x} [CutTheory X]

lemma run_last (p : g.Supports x) (K : T.Lat) :
    (r.run g x L (.last _)).down (-g.hi) ≤ K ↔
    ∀ t, L.sg ⊓ (r.red (cut x t)).sg ≤ (K.down t).sg := by
  rw [← K.down_zero, down_le_down_iff, Lat.down_zero, zero_sub, neg_neg]
  constructor
  · intro h t
    rcases p.exists_eq t with e | ⟨i,le,e⟩
    · rw [e, r.bot]
      exact le_trans inf_le_right bot_le
    rw [e]
    exact (r.kept ..).trans (Lat.sg_le_sg.mpr <|
      (r.anti g x L K (Fin.le_last i) h).trans (K.down_anti le))
  · intro h
    suffices ∀ i, r.run g x L i ≤ K.down (g i) from this _
    intro i
    induction i using Fin.induction with
    | zero =>
      rw [run_zero]
      specialize h g.lo
      rw [p.lo le_rfl, r.top] at h
      exact fun _ hz => h ⟨hz,trivial⟩
    | succ i ih =>
      rw [run_succ]
      apply Lat.sg_le_sg.mp
      refine sup_le (le_trans (inf_le_inf (Lat.sg_le_sg.mpr (r.run_le ..)) le_rfl) (h _)) ?_
      rw [Lat.sg_le_sg, down_le_down_iff]
      simpa [Levels.jump]

end

variable [CutTheory X] [ScoreTheory X] {g : Levels} {x y : X} {L K : T.Lat}

lemma heat_le (hx : Simple x) : r.heat x L ≤ K ↔
    ∀ t, L.sg ⊓ (r.red (cut x t)).sg ≤ (K.down t).sg := by
  obtain ⟨g,p⟩ := hx.levels
  exact Classical.epsilon_spec
    (p := fun N => ∀ K, N ≤ K ↔ ∀ t, L.sg ⊓ (r.red (cut x t)).sg ≤ (K.down t).sg)
    ⟨_, r.run_last L p⟩ K

lemma run_eq (p : g.Supports x) (L) :
    r.run g x L (.last _) = (r.heat x L).down g.hi := by
  have h := eq_of_forall_ge_iff fun K => (r.run_last L p K).trans (r.heat_le p.simple).symm
  rw [← h, Lat.down_down, neg_add_cancel, Lat.down_zero]

lemma heat_mono (hx : Simple x) (hy : Simple y) (le : x ≤ y) (h : L ≤ K) :
    r.heat x L ≤ r.heat y K :=
  (r.heat_le hx).mpr fun t => le_trans
    (inf_le_inf (Lat.sg_le_sg.mpr h) (Tower.Sub.sg_le_sg.mpr (r.mono (le_iff_cut.mp le t))))
    ((r.heat_le hy).mp le_rfl t)

private lemma down_le_iff {s : ℝ} : L.down s ≤ K ↔ L ≤ K.down (-s) := by
  rw [← K.down_zero, down_le_down_iff, zero_sub, Lat.down_zero]

lemma heat_shift (hx : Simple x) (s L) :
    r.heat (shift x s) L = (r.heat x L).down (-s) := by
  refine eq_of_forall_ge_iff fun K => ?_
  rw [r.heat_le (hx.shift _), down_le_iff, neg_neg, r.heat_le hx]
  constructor
  · intro h t; simpa [cut_shift, Lat.down_down] using h (s + t)
  · intro h t; simpa [cut_shift, Lat.down_down] using h (t - s)

lemma heat_down (hx : Simple x) (L : T.Lat) (s) :
    r.heat x (L.down s) = (r.heat x L).down s := by
  obtain ⟨g,p⟩ := hx.levels
  have e (i) : r.run g x (L.down s) i = (r.run g x L i).down s := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => rw [run_succ, run_succ, ih, Tower.Sub.move_down]
  have e' := congrArg (fun K : T.Lat => K.down (-g.hi)) (e (.last _))
  simpa [run_eq _ p, Lat.down_down] using e'

lemma heat_zero (L : T.Lat) : r.heat 0 L = L := by
  refine eq_of_forall_ge_iff fun K => (r.heat_le simple_zero).trans ⟨?_,?_⟩
  · intro h
    specialize h 0
    simp only [Lat.down_zero, cut_zero, ite_eq_left le_rfl, r.top] at h
    exact fun _ hz => h ⟨hz,trivial⟩
  · intro h t
    rw [cut_zero]
    split
    · rename_i ht
      have h' : K.down 0 ≤ K.down t := K.down_anti ht
      rw [Lat.down_zero] at h'
      exact le_trans inf_le_left (Lat.sg_le_sg.mpr (h.trans h'))
    · rw [r.bot]; exact le_trans inf_le_right bot_le

private lemma idx_eq (p : g.Supports x) (L) (a) :
    (r.red a).idx (r.heat x L) L =
    g.lo * len a + ∑ i : Fin g.n, (g.jump i * len a -
      (r.red a).idx (r.run g x L i.castSucc) (r.run g x L i.succ)) := by
  let f i := (r.red a).idx (r.run g x L i) L
  have diff i j : (r.red a).idx (r.run g x L i) (r.run g x L j) = f i - f j :=
    (eq_sub_iff_add_eq).mpr ((r.red a).idx_add ..)
  simp only [diff, Finset.sum_sub_distrib, ← Finset.sum_mul, g.sum_jump]
  have hf : f 0 = 0 := by simp [f, run_zero]
  have e : len a * g.hi + f (.last _) = (r.red a).idx (r.heat x L) L := by
    simp only [f, r.run_eq p, ← r.rank a]
    rw [← Tower.Sub.idx_down _ (r.heat x L), Tower.Sub.idx_add]
  linarith [Fin.sum_univ_castSucc f, Fin.sum_univ_succ f]

lemma le_idx (hx : Simple x) (L) (a) :
    pair x (ind a) ≤ (r.red a).idx (r.heat x L) L := by
  obtain ⟨g,p⟩ := hx.levels
  rw [r.idx_eq p, p.pair_ind_eq]
  gcongr with i
  rw [run_succ, le_sub_comm, ← mul_sub, mul_comm, ← r.rank a, ← r.rank (_ ⊓ a)]
  exact Tower.Sub.idx_move_le (r.mono inf_le_left) (r.mono inf_le_right) (g.jump_pos i).le _

lemma idx_heat (hx : Simple x) (L) : (r.heat x L).idx L = len x := by
  obtain ⟨g,p⟩ := hx.levels
  rw [← Tower.Sub.idx_top, ← r.top, r.idx_eq p, p.len_eq, ← total_obj]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [run_succ, Tower.Sub.idx_move (r.mono le_top) (g.jump_pos i).le, rank, rank]
  ring

lemma len_heat (hx : Simple x) (L) : len (r.heat x L) = len x + len L :=
  sub_eq_iff_eq_add.mp (by rw [← Lat.idx_eq, r.idx_heat hx])

/-- Two consecutive charges collapse if their levels belong to a sublattice with exact sums
for the reductions on the starting lattice. -/
lemma heat_cadd [H.Strict] {D : Set (Obj X)}
    (hx : SimpleOn D x) (hy : SimpleOn D y) (hD : IsSublattice D)
    (hs : ∀ a ∈ D, ∀ b ∈ D, L.sg ⊓ (r.red (a ⊔ b)).sg =
      (L.sg ⊓ (r.red a).sg) ⊔ (L.sg ⊓ (r.red b).sg)) :
    r.heat (cadd x y) L = r.heat y (r.heat x L) := by
  apply eq_of_len_eq
  · apply (r.heat_le (hx.simple.cadd hy.simple)).mpr
    intro t
    refine (hx.simple.rec_cut_cadd y t (fun a => a ∈ D ∧ L.sg ⊓ (r.red a).sg ≤ _) ?_ ?_).2
    · intro s
      refine ⟨hD.infClosed (hx.mem _) (hy.mem _), ?_⟩
      -- First charge buys `s` on the intersection. Now buy `t-s`.
      have e := (r.heat_le (L := (r.heat x L).down s) hy.simple).mp le_rfl (t-s)
      rw [r.heat_down hy.simple, Lat.down_down, add_sub_cancel] at e
      refine le_trans (le_inf ?_ ?_) e
      · exact le_trans (inf_le_inf le_rfl (Tower.Sub.sg_le_sg.mpr (r.mono inf_le_left)))
          ((r.heat_le hx.simple).mp le_rfl s)
      · exact le_trans inf_le_right (r.mono inf_le_right)
    · rintro a b ⟨ha,h⟩ ⟨hb,k⟩
      rw [hs a ha b hb]
      exact ⟨hD.supClosed ha hb, sup_le h k⟩
  · rw [r.len_heat (hx.simple.cadd hy.simple), r.len_heat hy.simple, r.len_heat hx.simple,
      len_cadd, add_comm (len x), add_assoc]

end Heater
end OAI.NumberTheory.ShaFiniteness
