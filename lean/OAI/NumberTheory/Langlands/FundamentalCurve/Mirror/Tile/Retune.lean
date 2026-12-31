module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Block
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Curve

/-! Phase-rigid grid shifts. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space

namespace Tile

variable [Phases] {L : Type} [AddCommGroup L]
variable {C : Ac} [Space C] {X Y : C}

/-- Shift the grid by `a` and retune by a compensating width factor times
constant along each path. -/
def Retunes (t : Tile L X) (x : L) (k : P) (v : P → Mor X X) : Prop :=
  ∃ (a : t.badge.Pts) (μ : P → t.badge.Ids → K0), t.badge.tw x a = k ∧
    (∀ s, v s = t.grid.move (redV a) (μ s)) ∧
    ∀ p, ∃ c, ∀ s,
      μ s (redV (t.badge.path x p s)) * t.badge.c (t.badge.path x (p+a) s) =
        c * t.badge.c (t.badge.path x p s)

variable {x : L} {k : P} {v : P → Mor X X} {t : Tile L X}

lemma Retunes.aid (t : Tile L X) (x : L) : t.Retunes x 0 (fun _ => aid X) :=
  ⟨0, fun _ => 1, by simp [Badge.tw, twist], by simp, fun _ => ⟨1, by simp⟩⟩

lemma Retunes.pre {M : Type} [AddCommGroup M] (f : M →+ L) {y : M}
    (h : t.Retunes (f y) k v) :
    (t.pre f).Retunes y k v := h



lemma Retunes.map {D : Ac} [Space D] (F : AF C D) (hf : Linear F)
    (h : t.Retunes x k v) :
    (t.map F hf).Retunes x k (fun s => F.map (v s)) := by
  obtain ⟨a, μ, hk, hv, hc⟩ := h
  exact ⟨a, μ, hk, fun s => by dsimp only; rw [hv]; exact (t.grid.map_move ..).symm, hc⟩

variable [PhaseLaws]

lemma Pair.retunes [Tensor C] {u : Tile L Y} {tu : Tile L (X ⊗ₒ Y)}
    (h : t.Pair u tu) (h₁ : t.Retunes x k v) {k' : P} {w : P → Mor Y Y}
    (h₂ : u.Retunes x k' w) :
    tu.Retunes x (k+k') (fun s => v s ⊗ₐ w s) := by
  obtain ⟨a, μ, rfl, hv, hc⟩ := h₁
  obtain ⟨b, ν, rfl, hw, hd⟩ := h₂
  obtain ⟨g, hg, rfl⟩ := h
  refine ⟨Sum.elim a b, fun s => box (μ s) (ν s), Badge.tensor_tw .., fun s =>
    by dsimp only; rw [hv, hw]; exact (hg (redV (Sum.elim a b)) _ _).symm, ?_⟩
  intro p
  obtain ⟨c, hc⟩ := hc (p ∘ Sum.inl)
  obtain ⟨d, hd⟩ := hd (p ∘ Sum.inr)
  refine ⟨c*d, fun s => ?_⟩
  exact (mul_mul_mul_comm ..).trans ((congrArg₂ (· * ·) (hc s) (hd s)).trans
    (mul_mul_mul_comm ..))

variable [Abel C] [Division] [TorsionData] [UnaryLaws]


lemma Retunes.routes (h : t.Retunes x k v) (d u) :
    (t.roll x d u).routes (t.roll x d (u-k)) id v := by
  obtain ⟨a, μ, hk, hv, hc⟩ := h
  refine t.weave.routes (fun w => ?_)
  let val (r) := (w r).val
  let f (r) (s) := val (r-redV a) s * μ s (r-redV a+t.badge.adr x s)
  have hf (r) : f r ∈ (t.badge.track x d (u-k)).code r := by
    obtain ⟨p, hp⟩ := redV_onto (r-redV a)
    obtain ⟨c, hc⟩ := hc p
    replace hp : redV (p+a) = r := by simp [hp]
    subst r
    have hw : val (redV p) ∈ (t.badge.track x d u).code (redV p) := (w (redV p)).property
    rw [Badge.track_at, Badge.mem_scroll] at hw ⊢
    rw [Badge.tw_add, hk, add_comm _ k, ← add_assoc, sub_add_cancel]
    convert Submodule.smul_mem _ c hw using 1
    funext s
    simp only [f, map_add, add_sub_cancel_right, Pi.smul_apply, smul_eq_mul]
    rw [← Badge.red_path, mul_assoc, hc, mul_left_comm]
  let w' : (t.badge.track x d (u-k)).Seed := fun r => ⟨_, hf r⟩
  convert (t.weave.ok w').comp (t.grid.shift (redV a)) using 1
  funext s
  simp only [act_def, hv, move, Grid.move_move, Grid.shift_move, w', f, id_eq,
    add_sub_cancel_right]
  rw [add_comm]

end Tile

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
