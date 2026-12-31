module

public import OAI.NumberTheory.Langlands.ArrayPack
import OAI.NumberTheory.Langlands.Score.NormalizedLaw
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Motion under coordinate transformations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Score

theorem nd2_scale {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (F G : Score L) {t : ℝ} (ht : 0 ≤ t) :
    (F.scale t).nd2 (G.scale t) = t * F.nd2 G := by
  rw [nd2, d2_scale _ _ ht, mul_div_assoc]
  rfl

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C]
  {I J K : Type*} [Finite I] [Finite J] [Finite K] {E : C}
  {F : Score (Sb (copies I E))}
  {a b : ℝ}

theorem InRange.tile (h : F.InRange a b) (e : J ≃ K × I) :
    (F.tile e).InRange a b :=
  h.mapScore _

theorem Bounded.tile (h : F.Bounded) (e : J ≃ K × I) :
    (F.tile e).Bounded :=
  h.mapScore _

theorem L2.tile (h : F.L2) (e : J ≃ K × I) :
    (F.tile e).L2 :=
  h.mapScore _

theorem InRange.replicate (h : F.InRange a b) (J : Type*) [Finite J] :
    (F.replicate J).InRange a b :=
  h.mapScore _

theorem Bounded.replicate (h : F.Bounded) (J : Type*) [Finite J] :
    (F.replicate J).Bounded :=
  h.mapScore _

theorem L2.replicate (h : F.L2) (J : Type*) [Finite J] :
    (F.replicate J).L2 :=
  h.mapScore _

theorem InRange.reindex (h : F.InRange a b) (e : I ≃ J) :
    (F.reindex e).InRange a b :=
  h.mapScore _

theorem Bounded.reindex (h : F.Bounded) (e : I ≃ J) :
    (F.reindex e).Bounded :=
  h.mapScore _

theorem L2.reindex (h : F.L2) (e : I ≃ J) :
    (F.reindex e).L2 :=
  h.mapScore _

theorem InRange.group (h : F.InRange a b) (e : I ≃ J × K) :
    (F.group e).InRange a b :=
  h.mapScore _

theorem Bounded.group (h : F.Bounded) (e : I ≃ J × K) :
    (F.group e).Bounded :=
  h.mapScore _

theorem L2.group (h : F.L2) (e : I ≃ J × K) :
    (F.group e).L2 :=
  h.mapScore _

variable [QLinear C]

theorem InRange.act (h : F.InRange a b) (g : MatIso I J) :
    (g.act F).InRange a b :=
  h.mapScore _

theorem Bounded.act (h : F.Bounded) (g : MatIso I J) :
    (g.act F).Bounded :=
  h.mapScore _

theorem L2.act (h : F.L2) (g : MatIso I J) :
    (g.act F).L2 :=
  h.mapScore _

variable (F)

/-- Normalized d₂ motion. -/
def moved2 (g : MatIso I I) : ℝ := F.nd2 (g.act F)

theorem moved2_nonneg (g : MatIso I I) : 0 ≤ F.moved2 g := nd2_nonneg ..

@[simp] theorem moved2_one : F.moved2 1 = 0 := by rw [moved2, MatIso.one_act, nd2_self]

@[simp] theorem moved2_symm (g : MatIso I I) : F.moved2 g.symm = F.moved2 g := by
  rw [moved2, ← g.nd2_act, MatIso.act_symm_act, nd2_comm]
  rfl

theorem moved2_scale (g : MatIso I I) (ha : 0 ≤ a) :
    (F.scale a).moved2 g = a * F.moved2 g := by
  rw [moved2, MatIso.act_scale, nd2_scale _ _ ha]
  rfl

theorem moved2_pull (e : I ≃ J) (g : MatIso J J) :
    F.moved2 (g.pull e e) = (F.reindex e).moved2 g := by
  rw [moved2, MatIso.pull_act, ← nd2_reindex _ _ e, ← reindex_trans, Equiv.symm_trans_self,
    reindex_refl]
  rfl

theorem moved2_iso (g : MatIso I J) (h : MatIso J J) :
    F.moved2 (g.trans (h.trans g.symm)) = (g.act F).moved2 h := by
  rw [moved2, MatIso.trans_act, MatIso.trans_act, ← g.nd2_act, MatIso.act_symm_act]
  rfl

theorem moved2_replicate [Nonempty J] (g : MatIso J J) (h : MatIso I I) :
    (F.replicate J).moved2 (g.kronecker h) = F.moved2 h := by
  rw [moved2, MatIso.kronecker_act_replicate, nd2_replicate]
  rfl

theorem moved2_tile [Nonempty K] (e : J ≃ K × I) (g : MatIso K K) (h : MatIso I I) :
    (F.tile e).moved2 ((g.kronecker h).pull e e) = F.moved2 h := by
  rw [moved2, MatIso.kronecker_act_tile, nd2_tile]
  rfl

theorem moved2_of_fixed (x g y : MatIso I I) (hx : x.act F = F) (hy : y.act F = F) :
    F.moved2 (x*g*y) = F.moved2 g := by
  rw [moved2, MatIso.mul_act, hy, MatIso.mul_act, moved2, ← x.nd2_act F (g.act F), hx]

variable {F}

theorem moved2_mul (hf : F.L2) (g h : MatIso I I) :
    F.moved2 (g * h) ≤ F.moved2 g + F.moved2 h := by
  rw [moved2, MatIso.mul_act]
  refine (nd2_triangle hf (hf.act g) ((hf.act h).act g)).trans_eq ?_
  rw [g.nd2_act]
  rfl

theorem moved2_left_le (hf : F.L2) (g h : MatIso I I) :
    F.moved2 g ≤ F.moved2 (g * h) + F.moved2 h := by
  simpa only [show g*h*h.symm = g from mul_inv_cancel_right g h, moved2_symm] using
    moved2_mul hf (g*h) h.symm

theorem abs_moved2_sub {G : Score (Sb (copies I E))}
    (hf : F.L2) (hg : G.L2) (x : MatIso I I) :
    |F.moved2 x - G.moved2 x| ≤ 2 * F.nd2 G := by
  have h {F G : Score (Sb (copies I E))} (hf : F.L2) (hg : G.L2) :
      F.moved2 x ≤ G.moved2 x + 2 * F.nd2 G := by
    have h₁ := nd2_triangle hf hg (hf.act x)
    have h₂ := nd2_triangle hg (hg.act x) (hf.act x)
    rw [x.nd2_act, nd2_comm G F] at h₂
    unfold moved2
    linarith
  rw [abs_le]
  constructor <;> linarith [h hf hg, h hg hf, nd2_comm G F]

theorem moved2_blocks {A : Type*} [Fintype A] (hf : F.L2) (g : A → MatIso I I) :
    (F.replicate A).moved2 (MatIso.blocksProd g) ^ 2 =
      (∑ i, F.moved2 (g i) ^ 2) / Nat.card A := by
  let e := Equiv.refl (A × I)
  have he : (MatIso.blocksProd g).pull e e = MatIso.blocksProd g := MatIso.ext rfl
  rw [← he, show F.replicate A = packProd (fun _ => F) e from (packProd_const ..).symm,
    moved2, MatIso.blocksProd_act_packProd]
  exact nd2_packProd_sq (fun _ => hf) (fun _ => hf.act _) _

end OAI.NumberTheory.Langlands.Score
