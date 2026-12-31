module

public import OAI.NumberTheory.Langlands.RankSub
public import OAI.NumberTheory.Langlands.RankHomGrid

/-!
# The ranked lattice of a closed sublattice

For `h : IsRankSub s`, `h.Space` is a copy of the subtype, with induced
complete lattice and rank. We also give the embedding and descent of scores.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.IsRankSub

variable {L M : Type*} [CompleteLattice L] [Ranked L]
  [CompleteLattice M] [Ranked M]
  {s : Set L} (h : IsRankSub s)

/-- Subtype as a ranked lattice in its own right. -/
@[ext] structure Space (h : IsRankSub s) where
  val : L
  mem : val ∈ s

instance : Lattice h.Space where
  le x y := x.val ≤ y.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h k := Space.ext (le_antisymm h k)
  sup x y := ⟨x.val ⊔ y.val, h.sup_mem x.mem y.mem⟩
  inf x y := ⟨x.val ⊓ y.val, h.inf_mem x.mem y.mem⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf

instance : BoundedOrder h.Space where
  top := ⟨_, h.top_mem⟩
  bot := ⟨_, h.bot_mem⟩
  le_top _ := (le_top (α := L))
  bot_le _ := (bot_le (α := L))

instance : Ranked h.Space where
  rk x := rk x.val
  rk_strictMono := by
    intro x y hxy
    apply rk_strictMono
    rw [lt_iff_le_not_ge] at *
    exact hxy
  rk_sup_add_rk_inf x y := rk_sup_add_rk_inf x.val y.val

/-- Inclusion of the closed subspace. -/
def emb : RankHom h.Space L where
  toFun := Space.val
  map_top' := rfl
  map_bot' := rfl
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' _ := (one_mul _).symm

@[simp] theorem emb_scale : h.emb.scale = 1 := rfl

@[simp] theorem emb_mk (x) (hx) : h.emb ⟨x, hx⟩ = x := rfl

theorem emb_injective : Function.Injective h.emb :=
  h.emb.injective zero_lt_one

theorem emb_mem (x) : h.emb x ∈ s := x.mem

theorem emb_range : Set.range h.emb = s :=
  Set.ext fun x => ⟨by rintro ⟨y,rfl⟩; exact h.emb_mem y, fun hx => ⟨⟨x,hx⟩,rfl⟩⟩

/-- Descend a rank-hom to the sublattice. -/
def desc (f : RankHom M L) (hf : ∀ x, f x ∈ s) : RankHom M h.Space where
  toFun x := ⟨_, hf x⟩
  map_top' := Space.ext (map_top f.toBoundedLatticeHom)
  map_bot' := Space.ext (map_bot f.toBoundedLatticeHom)
  map_sup' x y := Space.ext (map_sup f.toBoundedLatticeHom x y)
  map_inf' x y := Space.ext (map_inf f.toBoundedLatticeHom x y)
  scale := f.scale
  scale_nonneg := f.scale_nonneg
  rk_apply' := f.rk_apply

@[simp] theorem emb_desc (f : RankHom M L) (hf x) :
    h.emb (h.desc f hf x) = f x := rfl

@[simp] theorem desc_scale (f : RankHom M L) (hf) :
    (h.desc f hf).scale = f.scale := rfl

variable [CutOK L]

instance : RankCC h.Space := by
  let := Ranked.metricSpace h.Space
  let := Ranked.metricSpace L
  have he : Isometry h.emb := Isometry.of_dist_eq fun x y =>
    (h.emb.dist_apply x y).trans (one_mul _)
  have := RankMetric.completeSpace L
  have : CompleteSpace h.Space := by
    apply he.isUniformInducing.completeSpace
    rw [emb_range]
    exact h.isClosed.isComplete
  exact RankMetric.rankCC_of_completeSpace h.Space

instance : CompleteLattice h.Space := Ranked.completeLattice _

instance : CutOK h.Space where
  rk_bot := rk_bot (α := L)

/-- Descend a score if all its level cuts belong to the closed sublattice. -/
def descScore (F : Score L) (hf : ∀ t, F.ge t ∈ s) : Score h.Space where
  ge t := ⟨_, hf t⟩
  ge_eq t := by
    apply h.emb_injective
    simp only [h.emb.map_iInf, emb_mk]
    exact F.ge_eq t
  iSup_ge_eq_top := by
    apply h.emb_injective
    simp [h.emb.map_iSup]
  iInf_ge_eq_bot := by
    apply h.emb_injective
    simp [h.emb.map_iInf]

@[simp] theorem emb_mapScore (F : Score L) (hf) :
    h.emb.mapScore (h.descScore F hf) = F := Score.ext rfl

/-- Descend a square-integrable score if all its level cuts belong
to the closed sublattice. -/
def descScore2 (F : Score2 L) (hf : ∀ t, F.ge t ∈ s) : Score2 h.Space where
  toScore := h.descScore F hf
  l2 := by
    have he := h.emb.law_mapScore (h.descScore F hf)
    rw [emb_mapScore, emb_scale, ENNReal.ofReal_one, one_smul] at he
    rw [Score.L2, ← he]
    exact F.l2

@[simp] theorem emb_mapScore2 (F : Score2 L) (hf) :
    h.emb.mapScore2 (h.descScore2 F hf) = F := Score2.ext rfl

end OAI.NumberTheory.Langlands.IsRankSub
