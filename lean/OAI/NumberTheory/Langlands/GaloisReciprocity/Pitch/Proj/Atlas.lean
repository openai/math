module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj.Marginal
import OAI.NumberTheory.Langlands.GaloisReciprocity.PaneOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.LensLaw.RightOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps

/-!
# Pool refinement to pixels on both sides

Resolve each pooled lens by high and low pixels. These panes certify
alignment, including exact rank comparison to the board on each pane
separately. Each of the two beams into the pool is address-respecting
(using addresses on the corresponding side).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj

open Filter

private lemma refine_split {S : Static} {X : Screen S}
    {ι κ : Type} [Fintype ι] [Fintype κ]
    {Y : ι → Screen S} {p : ∀ i, Beam X (Y i)} {w : ι → ℝ}
    {Z : ι → κ → Screen S} {q : ∀ i j, Beam (Y i) (Z i j)} {v : ι → κ → ℝ}
    (hs : Split X Y p w) (ht : ∀ i, Split (Y i) (Z i) (q i) (v i)) :
    Split X (fun i : ι × κ => Z i.1 i.2) (fun i => (q i.1 i.2).comp (p i.1))
      (fun i => w i.1 * v i.1 i.2) where
  nonneg _ := mul_nonneg (hs.nonneg _) ((ht _).nonneg _)
  pos := by
    rintro ⟨i, j⟩ hr
    have hj : 0 < v i j := (ht i).pos j hr
    have hy : 0 < (Y i).rank := by
      rw [(ht i).rank_eq]
      exact Finset.sum_pos' (fun a _ => mul_nonneg ((ht i).nonneg a) (Rack.rank_nonneg _))
        ⟨j, Finset.mem_univ _, mul_pos hj (hr.symm ▸ zero_lt_one)⟩
    exact mul_pos (hs.pos i ((Y i).rank_spec.resolve_left hy.ne')) hj
  rk_eq x := by
    rw [hs.rk_eq, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [(ht i).rk_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm
  exact := by
    rintro ⟨i, j⟩ A
    constructor
    · intro x y
      simp only [Beam.lip_apply, Beam.cut_comp]
      rw [(hs.exact i).inf, ((ht i).exact j).inf]
    · intro x y
      simp only [Beam.lip_apply, Beam.cut_comp]
      rw [(hs.exact i).sup, ((ht i).exact j).sup]
  onto x := by
    refine ⟨hs.fuse (fun i => (ht i).fuse (fun j => x (i, j))), ?_⟩
    rintro ⟨i, j⟩
    rw [Beam.cut_comp, hs.cut_fuse, (ht i).cut_fuse]

/-- Companion of AuxiliaryRecurrence.board_left. -/
private lemma board_right {K : Sky} {S : Static} {F : Surface K S} (hf : F.Sound)
    {X Y} {d : Shot} (hd : d.On X Y) (hd' : 0 < d.area X Y)
    {A} (x : F.board.Cut A) :
    rk ((F.right d X Y).cut ((F.reduce Y).cut x)) = rk x := by
  let k : NNReal := ⟨rk x, rk_nonneg x⟩
  have h : (F.occ ((F.reduce Y).cut x)).toFun =ᵐ[K.κ] (k • Y.thick).toFun :=
    hf.occ_reduce Y x
  apply mul_left_cancel₀ hd'.ne'
  rw [hf.toLensLaw.area_right hd, d.contact_congr (.refl _ _) h, Shot.contact_smul_right]
  exact mul_comm _ _

private lemma contact_pos {K : Sky} {D : Shot} (hD : D = ⟨D.p, 1, .high⟩)
    {X Y : Shape K} (h : 0 < D.area X Y) :
    ∃ z : K.Z, ∃ k, Y.thick z ≠ 0 ∧ X.thick (z * K.disp D.p 1 k) ≠ 0 := by
  by_contra! hn
  rw [← Shot.area_flip, Shot.area, Shot.contact_eq_const (c := 0)] at h
  · simp at h
  · rw [hD]
    exact .of_forall (fun z hz k => hn z k hz)

variable {g : Geo} {H L : Box} {p : PanelPool g H L}
    {P : Set Nat.Primes} {w : Nat.Primes → ℝ} {d e : ℝ}

/-- Same scene as Facets.arena, using high addresses. -/
abbrev Facets.top (a : Facets p) : Arena g := { a.arena with addr := a.hi }

structure Atlas (P : Set Nat.Primes) (a : Facets p) : Prop extends a.Aligned P where
  high : Respects (Arena.slot g (upper g H)) a.top p.left
  low : Respects (Arena.slot g (lower g L)) a.arena p.right

namespace Meridian

variable (h : Meridian P w d e p) (hf : g.F.Sound)

/-- The refined lens panes. -/
abbrev facets (h : Meridian P w d e p) (hf : g.F.Sound) : Facets p where
  J := p.ι × g.Addr × g.Addr
  pane k := (g.F.lens (p.shot k.1)
    (g.C.cell (upper g H) k.2.1) (g.C.cell (lower g L) k.2.2)).screen
  res k := (hf.focus (h.on k.1)
    ((g.C.partition _).mask k.2.1) ((g.C.partition _).mask k.2.2)).comp (p.res k.1)
  wt k := p.wt k.1 * ((p.shot k.1).area (g.C.cell (upper g H) k.2.1)
    (g.C.cell (lower g L) k.2.2) / (p.shot k.1).area (upper g H) (lower g L))
  prime k := (p.shot k.1).p
  hi k := k.2.1
  lo k := k.2.2

lemma facets_sound : (h.facets hf).scene.Sound :=
  refine_split h.split fun i => hf.focus_split (h.on i)
    ((p.shot i).panes_prod (g.C.partition _) (g.C.partition _))

lemma facets_integral (f : Nat.Primes → ℝ) :
    ∑ j, (h.facets hf).wt j * f ((h.facets hf).prime j) = p.mean f := by
  dsimp [facets]
  rw [Fintype.sum_prod_type]
  unfold Pool.mean
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  rcases (Shot.area_nonneg (p.shot i) (upper g H) (lower g L)).eq_or_lt with hz|hz
  · have : p.wt i = 0 := by rw [Pool.wt, ← hz, zero_div]
    rw [this, zero_mul]
  · have m := (p.shot i).panes_prod (g.C.partition (upper g H)) (g.C.partition (lower g L))
    rw [m.sum_ratio hz, mul_one]

lemma facets_right (i a b) :
    ((h.facets hf).res (i, a, b)).comp p.right =
      (g.F.right (p.shot i) (g.C.cell (upper g H) a) (g.C.cell (lower g L) b)).comp
        (g.F.res ((g.C.partition _).mask b)) := by
  let m := (g.C.partition (upper g H)).mask a
  let n := (g.C.partition (lower g L)).mask b
  change (hf.focus (h.on i) m n).comp ((p.res i).comp p.right) = _
  rw [h.right]
  exact (hf.isFocus (h.on i) m n).right

lemma local_left :
    (g.scene (upper g H)).Local (h.facets hf).scene (h.facets hf).hi p.left := by
  apply Scene.Local.of_factors
  rintro ⟨i, a, b⟩
  refine ⟨g.F.left (p.shot i) (g.C.cell (upper g H) a) (g.C.cell (lower g L) b), ?_⟩
  let m := (g.C.partition (upper g H)).mask a
  let n := (g.C.partition (lower g L)).mask b
  change (hf.focus (h.on i) m n).comp ((p.res i).comp p.left) = _
  rw [h.left]
  exact (hf.isFocus (h.on i) m n).left

lemma local_right :
    (g.scene (lower g L)).Local (h.facets hf).scene (h.facets hf).lo p.right := by
  apply Scene.Local.of_factors
  rintro ⟨i, a, b⟩
  exact ⟨_, h.facets_right hf i a b⟩

lemma atlas : Atlas P (h.facets hf) where
  sound := h.facets_sound hf
  integral := h.facets_integral hf
  sum := by
    simpa [Pool.mean, h.toValid.sum_wt] using h.facets_integral hf (fun _ => 1)
  ok := by
    rintro ⟨i, a, b⟩ hw
    let X := g.C.cell (upper g H) a
    let Y := g.C.cell (lower g L) b
    have ha : 0 < (p.shot i).area X Y := by
      refine lt_of_le_of_ne (Shot.area_nonneg ..) ?_
      intro hz
      change 0 < p.wt i * ((p.shot i).area X Y / _) at hw
      rw [← hz, zero_div, mul_zero] at hw
      exact lt_irrefl _ hw
    have mx := (g.C.partition (upper g H)).mask a
    have my := (g.C.partition (lower g L)).mask b
    refine ⟨h.mem i, ?_, ?_⟩
    · intro A x
      change rk ((((h.facets hf).res (i, a, b)).comp p.right).cut ((g.F.reduce _).cut x)) = _
      rw [h.facets_right, Beam.cut_comp, ← Beam.cut_comp (g.F.res _),
        hf.toSlotLaw.res_reduce]
      exact board_right hf ((h.on i).mask mx my) ha x
    · obtain ⟨z, k, hz, hk⟩ := contact_pos (h.dir i) ha
      obtain ⟨hz, hz'⟩ := (g.C.mem_cell ..).mp hz
      obtain ⟨hk, hk'⟩ := (g.C.mem_cell ..).mp hk
      exact ⟨z, k, (mem_box ..).mp hz', (mem_box ..).mp hk', hz, hk⟩
  high := by
    have hs := g.scene_sound hf.toSlotLaw (upper g H)
    exact ⟨Scene.Local.draw (h.local_left hf) hs (h.facets_sound hf),
      Scene.Local.act (h.local_left hf) hs (h.facets_sound hf)⟩
  low := by
    have hs := g.scene_sound hf.toSlotLaw (lower g L)
    exact ⟨Scene.Local.draw (h.local_right hf) hs (h.facets_sound hf),
      Scene.Local.act (h.local_right hf) hs (h.facets_sound hf)⟩

end Meridian

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj
