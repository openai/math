module

public import OAI.Combinatorics.Langlands.GradeLimit
public import OAI.NumberTheory.Langlands.RankSpan

/-!
# Reading across graded lattices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Reading through a raw lattice into a target. In applications to generic
cuts in arithmetic, some raw graded cuts aren't visible after trimming;
`write` describes the correspondence on just the visible part. (Apertures
don't require this subtlety; we can use a total access.) No laws assumed. -/
structure GradeAccess {I : Type*} (L : I → Type*) (M : Type*) where
  Raw : Type
  [rawLat : CompleteLattice Raw]
  [rawRank : Ranked Raw]
  [rawOK : CutOK Raw]
  gut : (∀ i, L i) → Raw
  write : Raw → M → Prop

namespace GradeAccess

open Combinatorics.Langlands

open Filter

attribute [instance] rawLat rawRank rawOK

variable {I : Type*} {L : I → Type*} {M : Type*}
  (g : GradeAccess L M)

/-- Raw but representable. -/
def Visible (u : g.Raw) : Prop := ∃ z, g.write u z

/-- Direct reading. -/
@[instance_reducible]
def Read (x : ∀ i, L i) (z : M) : Prop := g.write (g.gut x) z

variable [CompleteLattice M] [Ranked M]

/-- Rank span describing write. -/
def Models (s : RankSpan g.Raw M) : Prop :=
  ∀ u z, g.write u z ↔ s.Visible u ∧ s.send u = z

/-- Write represents partial rank isomorphism. -/
structure Sound : Prop where
  modeled : ∃ s, g.Models s


variable {g}

/-- Unpack a write via a span. Auxiliary representation by a single
lattice if desired. -/
theorem Models.exists_pair {s : RankSpan g.Raw M} (h : g.Models s)
    {u z} (hu : g.write u z) : ∃ x : s.Mid, u = s.src x ∧ z = s.dst x := by
  obtain ⟨hv, rfl⟩ := (h _ _).mp hu
  exact ⟨s.lift u, hv.src_lift.symm, rfl⟩

theorem Models.visible_iff {s : RankSpan g.Raw M} (h : g.Models s) {u} :
    g.Visible u ↔ s.Visible u := by
  simp [Visible, h _ _]

theorem Models.pair {s : RankSpan g.Raw M} (h : g.Models s)
    (x : s.Mid) : g.write (s.src x) (s.dst x) :=
  (h ..).mpr ⟨s.visible_src _, s.send_src _⟩

namespace Sound

variable {u v : g.Raw} {z z' : M}
  (h : g.Sound)
include h

theorem unique (hu : g.write u z) (hu' : g.write u z') : z = z' := by
  obtain ⟨s, hs⟩ := h.modeled
  exact ((hs ..).mp hu).2.symm.trans ((hs ..).mp hu').2

theorem write_rk (hu : g.write u z) : rk u = rk z := by
  obtain ⟨s, hs⟩ := h.modeled
  obtain ⟨a, rfl, rfl⟩ := hs.exists_pair hu
  simp

theorem write_top : g.write ⊤ ⊤ := by
  obtain ⟨s, hs⟩ := h.modeled
  simpa using hs.pair ⊤

theorem write_bot : g.write ⊥ ⊥ := by
  obtain ⟨s, hs⟩ := h.modeled
  simpa using hs.pair ⊥

theorem write_sup (hu : g.write u z) (hv : g.write v z') :
    g.write (u ⊔ v) (z ⊔ z') := by
  obtain ⟨s, hs⟩ := h.modeled
  obtain ⟨a, rfl, rfl⟩ := hs.exists_pair hu
  obtain ⟨b, rfl, rfl⟩ := hs.exists_pair hv
  simpa using hs.pair (a ⊔ b)

theorem write_inf (hu : g.write u z) (hv : g.write v z') :
    g.write (u ⊓ v) (z ⊓ z') := by
  obtain ⟨s, hs⟩ := h.modeled
  obtain ⟨a, rfl, rfl⟩ := hs.exists_pair hu
  obtain ⟨b, rfl, rfl⟩ := hs.exists_pair hv
  simpa using hs.pair (a ⊓ b)

theorem write_le (hu : g.write u z) (hv : g.write v z') :
    u ≤ v ↔ z ≤ z' := by
  obtain ⟨s, hs⟩ := h.modeled
  obtain ⟨a, rfl, rfl⟩ := hs.exists_pair hu
  obtain ⟨b, rfl, rfl⟩ := hs.exists_pair hv
  rw [s.src.le_iff_le (by simp), s.dst.le_iff_le (by simp)]

theorem write_gap (hu : g.write u z) (hv : g.write v z') :
    gap u v = gap z z' := by
  obtain ⟨s, hs⟩ := h.modeled
  obtain ⟨a, rfl, rfl⟩ := hs.exists_pair hu
  obtain ⟨b, rfl, rfl⟩ := hs.exists_pair hv
  simp

theorem write_rdist (hu : g.write u z) (hv : g.write v z') :
    rdist u v = rdist z z' := by
  obtain ⟨s, hs⟩ := h.modeled
  obtain ⟨a, rfl, rfl⟩ := hs.exists_pair hu
  obtain ⟨b, rfl, rfl⟩ := hs.exists_pair hv
  simp

theorem visible_of_approx (ha : ∀ ε : ℝ, 0 < ε →
    ∃ v, g.Visible v ∧ rdist u v < ε) : g.Visible u := by
  obtain ⟨s, hs⟩ := h.modeled
  simp only [hs.visible_iff] at ha ⊢
  exact RankSpan.visible_of_approx ha

end Sound

/-- Total access to a target by raw cut interpretation. -/
@[instance_reducible]
def total {N : Type} [CompleteLattice N] [Ranked N] [CutOK N]
    (r : (∀ i, L i) → N) : GradeAccess L N where
  Raw := N
  gut := r
  write := Eq

theorem total_sound {N : Type} [CompleteLattice N] [Ranked N] [CutOK N]
    (r : (∀ i, L i) → N) : (total r).Sound := by
  let s : RankSpan (total r).Raw N := ⟨N, RankHom.id N, RankHom.id N, rfl, rfl⟩
  refine ⟨s, ?_⟩
  intro u z
  have he : s.send u = u := s.send_src (u : N)
  have hv : s.Visible u := s.visible_src (u : N)
  change (u : N) = z ↔ _
  simp [hv, he]

variable [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]

/-- Realized by grading then a rank limit; partial isomorphism to target. -/
structure Valid (g : GradeAccess L M) (U : UFrame I) {n : I → ℕ}
    (f : ∀ i, RankStair (n i) (L i)) (c : I → ℝ) : Prop extends g.Sound where
  grader : ∃ G : GradeLimit U n L c g.Raw, G.stair = f ∧ G.cut = g.gut

namespace Valid

variable {U : UFrame I} {n : I → ℕ} {f : ∀ i, RankStair (n i) (L i)} {c : I → ℝ}
  (h : g.Valid U f c)
include h

theorem tendsto_rk (x : ∀ i, L i) :
    Tendsto (fun i => c i * rk (x i)) U.f (nhds (rk (g.gut x))) := by
  obtain ⟨G, _, e⟩ := h.grader
  exact e ▸ G.tendsto_rk x

theorem gut_top : g.gut ⊤ = ⊤ := by
  obtain ⟨G, _, e⟩ := h.grader
  rw [← e, G.cut_top]

theorem gut_bot : g.gut ⊥ = ⊥ := by
  obtain ⟨G, _, e⟩ := h.grader
  rw [← e, G.cut_bot]

variable {x y : ∀ i, L i} {b : ℝ} {z z' : M}

theorem mono (hx : ∀ᶠ i in U.f, x i ≤ y i) : g.gut x ≤ g.gut y := by
  obtain ⟨G, _, e⟩ := h.grader
  rw [← e]
  exact G.mono hx

theorem congr (hx : ∀ᶠ i in U.f, x i = y i) : g.gut x = g.gut y := by
  obtain ⟨G, _, e⟩ := h.grader
  rw [← e]
  exact G.congr hx

theorem rank (hx : g.Read x z) :
    Tendsto (fun i => c i * rk (x i)) U.f (nhds (rk z)) :=
  h.write_rk hx ▸ h.tendsto_rk x

theorem le (hx : g.Read x z) (hy : g.Read y z') (hxy : ∀ᶠ i in U.f, x i ≤ y i) :
    z ≤ z' :=
  (h.write_le hx hy).mp (h.mono hxy)

theorem gap_le (hb : ∀ s, b < s → ∀ᶠ i in U.f, c i * gap (x i) (y i) ≤ s) :
    gap (g.gut x) (g.gut y) ≤ b := by
  obtain ⟨G, _, e⟩ := h.grader
  rw [← e]
  unfold GradeLimit.cut
  refine le_of_forall_gt_imp_ge_of_dense fun s hs =>
    le_of_tendsto (G.lim.tendsto_gap _ _) ?_
  filter_upwards [G.lim.nonneg, hb s hs] with i hc hxy
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hc) hxy
  simpa using (G.stair i).grade.gap_le (x i) (y i)

theorem read_gap (hx : g.Read x z) (hy : g.Read y z')
    (hb : ∀ s, b < s → ∀ᶠ i in U.f, c i * gap (x i) (y i) ≤ s) : gap z z' ≤ b :=
  le_trans (h.write_gap hx hy).ge (h.gap_le hb)

theorem rdist_le (hb : ∀ s, b < s → ∀ᶠ i in U.f, c i * rdist (x i) (y i) ≤ s) :
    rdist (g.gut x) (g.gut y) ≤ b := by
  obtain ⟨G, _, e⟩ := h.grader
  rw [← e]
  unfold GradeLimit.cut
  refine le_of_forall_gt_imp_ge_of_dense fun s hs =>
    le_of_tendsto (G.lim.tendsto_rdist _ _) ?_
  filter_upwards [G.lim.nonneg, hb s hs] with i hc hxy
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hc) hxy
  simpa using (G.stair i).grade.rdist_le (x i) (y i)

theorem read_rdist (hx : g.Read x z) (hy : g.Read y z')
    (hb : ∀ s, b < s → ∀ᶠ i in U.f, c i * rdist (x i) (y i) ≤ s) : rdist z z' ≤ b :=
  le_trans (h.write_rdist hx hy).ge (h.rdist_le hb)

end Valid

end GradeAccess

end OAI.NumberTheory.Langlands
