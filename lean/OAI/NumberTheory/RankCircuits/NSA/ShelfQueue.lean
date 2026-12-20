module
public import OAI.NumberTheory.RankCircuits.NSA.Algebra
public import OAI.NumberTheory.RankCircuits.NSA.Horizon

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.ShelfModel
open Filter Transfer

universe u v

theorem test₂ {α : Type u} {β : Type v} {x : Hy α} {y : Hy β}
    {i j} {a : Sample → α} {b : Sample → β}
    (hx : Rep i x a) (hy : Rep j y b) (p : α → β → Prop) :
    ★(p x y) ↔ ∀ᶠ w in full, p (a (trim i w)) (b (trim j w)) := by
  let r := Reidx.grow (Stage.le_joint_left i j)
  let s := Reidx.grow (Stage.le_joint_right i j)
  replace hx := hx.reidx r
  replace hy := hy.reidx s
  have h : Tr (i.joint j) ★(p x y) (fun t => p (a (r t)) (b (s t))) := by transfer_rep
  refine h.trans (eventually_congr ((r.eqv.and s.eqv).mono ?_))
  intro w e
  exact iff_of_eq (congrArg₂ p (congrArg a e.1) (congrArg b e.2))

theorem repr_idx : Rep .first idx Sample.idx := rep_germ ..

def scrolls (s : Plane.Sample) :=
  s.tape.flatten.map (List.take (max s.idx (horizonCount s.idx)))

def queue (j : Plane.Stage) : Hy (List (List Letter)) :=
  germ (.bare j) fun s => scrolls s.head

def capacity : ℕˢ := germ .first fun s => s.head.budget

theorem repr_queue (j : Plane.Stage) :
    Rep (.bare j) (queue j) (fun s => scrolls s.head) := rep_germ ..

theorem repr_capacity : Rep .first capacity (fun s => s.head.budget) := rep_germ ..

theorem capacity_large (n : ℕ) : std n ≤ capacity := by
  have h := repr_capacity
  have t : Tr .first (std n ≤ capacity) (fun i => n ≤ i.head.budget) := by transfer_rep
  exact t.mpr (plane (Plane.budget_ge fun _ => n))

theorem capacity_small (f : ℕ → ℕ) : ★[b := capacity](f b) ≤ idx := by
  have h := repr_capacity; have r := repr_idx
  have t : Tr .first (★[b := capacity](f b) ≤ idx)
      (fun i => f i.head.budget ≤ i.idx) := by transfer_rep
  exact t.mpr (idx_ge _)

theorem queue_short (j : Plane.Stage) : ★[l := queue j, c := capacity](l.length ≤ c) := by
  apply (test₂ (repr_queue j) repr_capacity (fun l c => l.length ≤ c)).mpr
  apply plane (p := fun s => (scrolls (Plane.trim j s)).length ≤ s.budget)
  filter_upwards [Plane.short] with s h
  simpa only [scrolls,List.length_map] using (Plane.trim_prefix j s).length_le.trans h

theorem queue_bound (j : Plane.Stage) :
    ★[l := queue j, h := horizonN](∀ b ∈ l, b.length ≤ h) := by
  have r := repr_idx
  have t : Rep .first horizonN (fun i => max i.idx (horizonCount i.idx)) := by
    unfold horizonN; transfer_rep
  apply (test₂ (repr_queue j) t (fun l h => ∀ b ∈ l, b.length ≤ h)).mpr
  exact .of_forall fun _ _ h => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; exact List.length_take_le ..

theorem queue_mono {i j : Plane.Stage} (h : i ≤ j) :
    ★[l := queue i, m := queue j](l <+: m) := by
  apply (test₂ (repr_queue i) (repr_queue j) (· <+: ·)).mpr
  apply plane (p := fun s => scrolls (Plane.trim i s) <+: scrolls (Plane.trim j s))
  filter_upwards [Plane.Stage.le_iff.mp h] with s hs
  rw [← Plane.trim_trim hs]
  exact (Plane.trim_prefix ..).map _

theorem queue_hits (x : Hy Letter) : ∃ j, ★[l := queue j](x ∈ l.flatten) := by
  obtain ⟨j,a,h⟩ := exists_rep_hy x
  let ask (s : Plane.Sample) :=
    (List.range (max s.idx (horizonCount s.idx))).map fun z => a ⟨s,z⟩
  refine ⟨j.horizon.next, ?_⟩
  have p := (test₂ h (repr_queue j.horizon.next) (fun x l => x ∈ l.flatten)).mpr (by
    filter_upwards [plane (Plane.capture j.horizon ask), j.small] with w hw hz
    refine List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hw, ?_⟩
    rw [List.take_of_length_le]
    · exact List.mem_map_of_mem (List.mem_range.mpr hz)
    · simp only [ask,List.length_map,List.length_range]
      exact le_rfl)
  standardize with p; exact p

end OAI.NumberTheory.RankCircuits.NSA.ShelfModel
