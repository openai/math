module

public import OAI.NumberTheory.Langlands.Search.Tile.Program
public import OAI.NumberTheory.Langlands.Search.Tile.Tube.Capacity

/-!
# A panel of marker stamps and its reading program

A panel is indexed by blocks and positions, with one stamp per position to
be replicated over strata. One block is special and we will read an entire
winning label there.

A **paint** assigns the virtual markers and reserves winner slots, parametrized
by stratum. This gives a clean footprint independent of the test protocol.

A **rig** also assigns test labels. If these differ from the virtual markers, it
must be to use the winner at some test. The missing virtual marker is included
in the block as padding after the actual tests.

Our last block will be for cost comparison only.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile

abbrev Pos (g n : ℕ) := Fin (T g n)

abbrev Dock (g n k : ℕ) := Fin (k + 1) × Pos g n
/-- Position or winner port. -/
abbrev Port (g n k : ℕ) := Option (Dock g n k)

abbrev Copy (g n : ℕ) (a : Ax g) := Fin (copies g n a)

@[ext] structure Paint (g n k : ℕ) (a : Ax g) where
  copy : Θ n → Port g n k → Copy g n a

abbrev Pick (n k : ℕ) := Fin k × Θ n

@[ext] structure Rig (g n k : ℕ) (a : Ax g) where
  paint : Paint g n k a
  pick : Pick n k
  test : Dock g n k → Θ n → Lab g n a

@[ext] structure Panel (g n k : ℕ) (a : Ax g) where
  stamp : Dock g n k → Stamp g n a

variable {g n k : ℕ} {a : Ax g}
variable {q v : Dot g n a}

namespace Paint
variable (c : Paint g n k a)

def label (r : Port g n k × Θ n) : Lab g n a := (r.2, c.copy r.2 r.1)
def mark (d : Dock g n k) (θ : Θ n) := c.label (some d, θ)
def star (θ : Θ n) := c.label (none, θ)

/-- Injective assignment within each stratum. -/
def OK : Prop := ∀ θ, Function.Injective (c.copy θ)

variable {c}

lemma OK.label (hc : c.OK) : Function.Injective c.label := by
  rintro ⟨d,θ⟩ ⟨d',θ'⟩ he
  simp only [Paint.label, Prod.mk.injEq] at he
  obtain ⟨rfl,h⟩ := he
  rw [hc θ h]

lemma OK.ne (hc : c.OK) (d θ θ') : c.mark d θ ≠ c.star θ' :=
  fun h => Option.some_ne_none d (congrArg Prod.fst (hc.label h))

end Paint
namespace Rig

variable (r r' : Rig g n k a)

def win := r.paint.star r.pick.2
def block := r.pick.1.castSucc

structure OK : Prop where
  paint : r.paint.OK
  test (d θ) :
    r.test d θ = r.paint.mark d θ ∨ (r.test d θ = r.win ∧ d.1 = r.block)

def ideal (c : Paint g n k a) (u : Pick n k) : Rig g n k a :=
  ⟨c, u, c.mark⟩

lemma ideal_ok {c : Paint g n k a} (hc : c.OK) (u) :
    (ideal c u).OK := ⟨hc, fun _ _ => Or.inl rfl⟩

/-- Agreement through the tests in block i. -/
structure Match (i : Fin (k + 1)) : Prop where
  mark (j) : j < i → ∀ h θ, r.paint.mark (j,h) θ = r'.paint.mark (j,h) θ
  win : (r.block < i ∨ r'.block < i) → r.block = r'.block ∧ r.win = r'.win
  test (h θ) : r.test (i,h) θ = r'.test (i,h) θ

end Rig

namespace Panel

variable (P : Panel g n k a)

def atPort : Port g n k → Stamp g n a
  | none => Stamp.full
  | some d => P.stamp d

structure OK (z : Zoom g n a) : Prop where
  stamp (d) : (P.stamp d).OK
  small (d) : (P.stamp d).height ≤ chunk g n
  cap : (∑ o, (z.shape (P.atPort o)).charge n a) ≤ 1

variable (c : Paint g n k a)

def footprint : Set (Dot g n a) := ⋃ u, (P.atPort u.1).dots (c.label u)

def marks (i : Fin (k+1)) : Set (Dot g n a) :=
  ⋃ h, ⋃ θ, (P.stamp (i,h)).dots (c.mark (i,h) θ)

def through (j : ℕ) : Set (Dot g n a) :=
  ⋃ i : Fin (k+1), ⋃ _ : i.val < j, P.marks c i

variable (r : Rig g n k a)

def program : Program g n k a where
  total i := P.marks r.paint i ∪ ⋃ _ : i = r.block, Stamp.full.dots r.win
  test i := ⋃ h, ⋃ θ, (P.stamp (i,h)).dots (r.test (i,h) θ)

lemma mk_all (u) : (r.win, u) ∈ (P.program r).all := by
  refine Set.mem_iUnion.mpr ⟨r.block, Or.inr (Set.mem_iUnion.mpr ⟨rfl, ?_⟩)⟩
  simp

variable {i j : Fin (k+1)}

lemma mem_total : q ∈ (P.program r).total i ↔
    q ∈ P.marks r.paint i ∨ (i = r.block ∧ q.1 = r.win) := by
  simp [program]

lemma win_total (u) : (r.win, u) ∈ (P.program r).total r.block :=
  (P.mem_total r).mpr (Or.inr ⟨rfl, rfl⟩)

lemma mem_marks : q ∈ P.marks c i ↔
    ∃ h θ, q.1 = c.mark (i,h) θ ∧ q.2 ∈ (P.stamp (i,h)).squares := by
  simp [marks]

lemma marks_down (i) : Down (P.marks c i) :=
  down_iUnion fun _ => down_iUnion fun _ => Stamp.down ..

lemma marks_sub (i) : P.marks c i ⊆ P.footprint c :=
  Set.iUnion₂_subset fun h θ _ he => Set.mem_iUnion.mpr ⟨(some (i,h), θ), he⟩

lemma star_mem (θ) (u) : (c.star θ, u) ∈ P.footprint c :=
  Set.mem_iUnion.mpr ⟨(none, θ), ⟨rfl, Stamp.full_squares.symm ▸ Set.mem_univ u⟩⟩

lemma through_down (j) : Down (P.through c j) :=
  down_iUnion fun _ => down_iUnion fun _ => P.marks_down ..

lemma through_sub (j) : P.through c j ⊆ P.footprint c :=
  Set.iUnion₂_subset fun _ _ => P.marks_sub ..

lemma mem_through {j} : q ∈ P.through c j ↔ ∃ i, i.val < j ∧ q ∈ P.marks c i := by
  simp [through]

lemma all_sub : (P.program r).all ⊆ P.footprint r.paint := by
  refine Set.iUnion_subset fun i q h => ?_
  rcases (P.mem_total r).mp h with hm|⟨-,he⟩
  · exact P.marks_sub _ _ hm
  rw [← Prod.eta (p := q), he]
  exact P.star_mem ..

lemma test_mem {d u} (hu : u ∈ (P.stamp d).squares) (θ) :
    (r.test d θ, u) ∈ (P.program r).test d.1 :=
  Set.mem_iUnion₂.mpr ⟨d.2, θ, rfl, hu⟩

variable {r c}

lemma marks_not_star (hc : c.OK) (hq : q ∈ P.marks c i) (θ) :
    q.1 ≠ c.star θ := by
  obtain ⟨_, _, he, -⟩ := (P.mem_marks c).mp hq
  rw [he]
  apply hc.ne

lemma marks_block (hc : c.OK) (hi : q ∈ P.marks c i) (hj : q ∈ P.marks c j) :
    i = j := by
  obtain ⟨_, _, hei, -⟩ := (P.mem_marks c).mp hi
  obtain ⟨_, _, hej, -⟩ := (P.mem_marks c).mp hj
  exact congrArg Prod.fst (Option.some.inj (congrArg Prod.fst
    (hc.label (hei.symm.trans hej))))

lemma program_ok (hr : r.OK) : (P.program r).OK := by
  constructor
  · exact fun _ => (P.marks_down ..).union (down_iUnion fun _ => Stamp.down ..)
  · exact fun _ => down_iUnion fun _ => down_iUnion fun _ => Stamp.down ..
  · intro i q hq
    obtain ⟨h, θ, he, hs⟩ := Set.mem_iUnion₂.mp hq
    change q.1 = r.test (i,h) θ at he
    apply (P.mem_total r).mpr
    rcases hr.test (i,h) θ with ht | ⟨ht,hb⟩
    · exact Or.inl ((P.mem_marks _).mpr ⟨h,θ,he.trans ht,hs⟩)
    exact Or.inr ⟨hb, he.trans ht⟩

  · intro i j q hi0 hj0
    rcases (P.mem_total r).mp hi0 with hi | ⟨rfl,hi⟩ <;>
      rcases (P.mem_total r).mp hj0 with hj | ⟨rfl,hj⟩
    · exact P.marks_block hr.paint hi hj
    · exact (P.marks_not_star hr.paint hi _ hj).elim
    · exact (P.marks_not_star hr.paint hj _ hi).elim
    · rfl

lemma match_total {r' : Rig g n k a} (hm : r.Match r' i) (hj : j < i) :
    (P.program r).total j = (P.program r').total j := by
  have he : P.marks r.paint j = P.marks r'.paint j := by
    simp only [marks, hm.mark j hj]
  ext q
  rw [mem_total, mem_total, he]
  by_cases h : r.block < i ∨ r'.block < i
  · obtain ⟨hb,hw⟩ := hm.win h
    rw [hb, hw]
  · have h₁ : j ≠ r.block := fun e => h (Or.inl (e ▸ hj))
    have h₂ : j ≠ r'.block := fun e => h (Or.inr (e ▸ hj))
    simp [h₁,h₂]

variable {P} {z : Zoom g n a}

namespace OK
variable (h : P.OK z)
include h

lemma port (o) : (P.atPort o).OK := by
  cases o with
  | none => exact Stamp.full_ok
  | some d => exact h.stamp d

lemma initial {d u} (hu : u ∈ (P.stamp d).squares) : Initial u.2 :=
  (Stamp.mem_squares _ |>.mp hu).2.trans_le (h.small d)

lemma initial_marks (hq : q ∈ P.marks c i) : Initial q.2.2 := by
  obtain ⟨_, _, _, he⟩ := (P.mem_marks c).mp hq
  exact h.initial he

lemma initial_test (hq : q ∈ (P.program r).test i) : Initial q.2.2 := by
  obtain ⟨_, _, _, he⟩ := Set.mem_iUnion₂.mp hq
  exact h.initial he

lemma before_test {r' : Rig g n k a} {b b'}
    (hr : r.OK) (hr' : r'.OK) (hm : r.Match r' i)
    (hq : q ∈ (P.program r).test i) :
    (P.program r).before b q = (P.program r').before b' q := by
  refine (P.program_ok hr).test_congr (P.program_ok hr') hq (h.initial_test hq) ?_
    (fun _ hj => P.match_total hm hj)
  simp only [program, hm.test]

lemma before_central {b u} (hr : r.OK) (hu : Central b u) :
    (P.program r).before b (r.win,u) = P.through r.paint (r.block.val + 1) ∪
      {v | v.1 = r.win ∧ serial b v < serial b (r.win,u)} := by
  ext v
  rw [(P.program_ok hr).eq (P.win_total r u), Program.mem_prior,
    Program.key_central (fun _ hv => h.initial_test hv) (q := (r.win,u)) hu,
    Set.mem_union, Set.mem_ofPred_eq, mem_through, mem_total]
  constructor
  · rintro (⟨j, hj, hv⟩ | ⟨hv, hk⟩)
    · exact Or.inl ⟨j, Nat.lt_succ_of_lt hj, ((P.mem_total r).mp hv).resolve_right
        (fun he => hj.ne he.1)⟩
    · exact hv.imp (fun he => ⟨_, Nat.lt_succ_self _, he⟩) (fun he => ⟨he.2,hk⟩)
  · rintro (⟨j,hj,hv⟩ | ⟨he,hk⟩)
    · have hj' : j ≤ r.block := Nat.lt_succ_iff.mp hj
      rcases hj'.eq_or_lt with rfl|hlt
      · exact Or.inr ⟨Or.inl hv, serial_lt (h.initial_marks hv) hu⟩

      exact Or.inl ⟨j,hlt,(P.mem_total r).mpr (Or.inl hv)⟩
    exact Or.inr ⟨Or.inr ⟨rfl, he⟩, hk⟩

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  {w : World g n L} {p : Tube g n L}

lemma tight (hp : p.OK w a) (hz : z.OK w.c) (hc : c.OK) :
    p.Tight w z (P.footprint c) :=
  hp.capacity hz h.port h.cap hc.label (fun _ => rfl)

lemma step (hp : p.OK w a) (hz : z.OK w.c) (hr : r.OK)
    (hq : q ∈ (P.program r).all) (b) :
    p.Step w z q (p.forward w z ((P.program r).before b q) q) :=
  hp.forward_step hz (h.tight hp hz hr.paint) ((P.program_ok hr).ready b hq)
    (P.all_sub r hq) ((P.program r).subset_all.trans (P.all_sub r))

end OK
end Panel
end OAI.NumberTheory.Langlands.Search.Tile
