module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mul

/-! Rapid API for individual emissions. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space

namespace Tile

variable {C D : Ac} [Space C] [Space D]
variable {X Y : C} {Z : D}

variable [Phases] {L : Type} [AddCommGroup L]

def still (a : Tile L X) (x : L) := a.badge.v x = 0

def idle [PhaseLaws] (L : Type) [AddCommGroup L] (X : C) : Tile L X where
  badge :=
    { d := Empty
      B := 0
      symm := by simp [Matrix.IsSymm]
      v := 0
      c := fun _ => 1
      ne := fun _ => one_ne_zero
      cocycle := by intros; simp }
  grid := Grid.idle _ _

lemma idle_still [PhaseLaws] (x : L) (X : C) : (idle L X).still x := rfl

variable {a : Tile L X} {x : L}

lemma still_zero (a : Tile L X) : a.still 0 := map_zero _

lemma still_q (h : a.still x) : a.q x = 0 := by
  simp [q, Badge.q, deg, show a.badge.v x = 0 from h]

lemma Pair.still [PhaseLaws] [Tensor C] {b : Tile L Y} {c} (h : a.Pair b c)
    (ha : a.still x) (hb : b.still x) : c.still x := by
  obtain ⟨_, _, rfl⟩ := h
  change Sum.elim (a.badge.v x) (b.badge.v x) = 0
  unfold Tile.still at ha hb
  rw [ha, hb]
  funext i; cases i <;> rfl

variable [Division] [TorsionData] [UnaryLaws]

/-- Emission via one grid seed. -/
def emits (a : Tile L X) (x : L) (d : ℤ) (u : P) (f : P → Mor X X) :=
  ∃ w : (a.badge.track x d u).Seed, a.act w = f

variable {d : ℤ} {u : P} {f : P → Mor X X}

lemma emits.has [Abel C] (h : a.emits x d u f) : (a.roll x d u).has f := by
  obtain ⟨w, rfl⟩ := h; exact a.weave.ok w

lemma emits.map (h : a.emits x d u f) (F : AF C D) (hf : Linear F) :
    (a.map F hf).emits x d u (fun s => F.map (f s)) := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨w, funext fun _ => a.grid.map_move F hf ..⟩

lemma emits_pre {L' : Type} [AddCommGroup L'] (t : L' →+ L) (y : L') :
    (a.pre t).emits y d u f ↔ a.emits (t y) d u f := Iff.rfl

lemma Pair.emits [Tensor C] [PhaseLaws] {b : Tile L Y} {c g e v} (h : a.Pair b c)
    (ha : a.emits x d u f) (hb : b.emits x e v g) :
    c.emits x (d+e) (u+v) (fun s => f s ⊗ₐ g s) := by
  obtain ⟨w, rfl⟩ := ha
  obtain ⟨w', rfl⟩ := hb
  obtain ⟨w'', hw⟩ := h.act w w'
  exact ⟨w'', funext hw⟩

lemma still_code (h : a.still x) (r) :
    (a.badge.track x d u).code r = code d u := by
  unfold still at h
  ext f
  rw [show (a.badge.track x d u).code r = a.badge.scroll x d u (origin r) from rfl,
    Badge.mem_scroll]
  have he : (fun s => f s * a.badge.c (origin r)) = a.badge.c (origin r) • f :=
    funext fun _ => mul_comm _ _
  simpa [Badge.path, along, Badge.q, Badge.tw, deg, twist, h, he]
    using ((code d u).smul_mem_iff (a.badge.ne (origin r)) (x := f))

lemma still_emit (h : a.still x) {g} (hg : g ∈ code d u) :
    a.emits x d u (fun s => Space.scalar X (g s)) := by
  let w : (a.badge.track x d u).Seed := fun r => ⟨g, by rwa [still_code h]⟩
  refine ⟨w, funext fun s => ?_⟩
  have adr : a.badge.adr x s = 0 := by unfold still at h; simp [Badge.adr, h]
  rw [act_def, move, Grid.move, adr, Grid.shift_zero, Mor.seq_aid]
  exact a.grid.mark_const _

lemma still_aid (h : a.still x) :
    a.emits x 0 0 (fun _ => aid _) := by
  have h1 := code_prod (s := (∅ : Finset Unit)) (d := 0) (u := 0) (f := 0) (by simp)
  simp only [Finset.prod_empty, Finset.sum_empty] at h1
  simpa [Mor.one_def] using still_emit h h1

variable [Tensor C] [PhaseLaws] {b : Tile L Y} {c : Tile L (X ⊗ₒ Y)}

lemma Pair.left (h : a.Pair b c) (ha : a.emits x d u f) (hb : b.still x) :
    c.emits x d u (fun s => f s ▷ₐ Y) := by
  simpa using h.emits ha (still_aid hb)

lemma Pair.right (h : a.Pair b c) {g} (ha : a.still x) (hb : b.emits x d u g) :
    c.emits x d u (fun s => X ◁ₐ g s) := by
  simpa using h.emits (still_aid ha) hb

end Tile

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
