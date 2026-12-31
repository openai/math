module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.WT
public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Ideal
public import OAI.NumberTheory.Langlands.WireSys.Pull
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Quotient criterion by horizontal ideal kernels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac

open Supply Dust

variable {K N : Ac.{0}} [Tensor K] [Tensor N] {H : TFun K N} {T : WireSys N}
  {X Y Z : N}

variable {m : Mill K Badge} (g : Chart m H) {W : Badges}

/-- The base kernels. -/
abbrev core (T : WireSys N) (A : Badges) : (T.pull H).pred (m.b.v A) :=
  T.pre (g.π A) ⊥

structure BaseOK (T : WireSys N) (W : Badges) : Prop where
  split {A} : A ⊆ W → (g.base A).Split
  law : PageLaw m.b (T.pull H) W (core g T)

/-- The base kernels in N. -/
abbrev coreN (T : WireSys N) (A : Badges) : T.pred (H (m.b.v A)) :=
  T.pre (g.π A) ⊥

namespace BaseOK

variable {g} {A B C : Badges} (h : BaseOK g T W)
include h

theorem lawN : PageLaw (m.b.map H) T W (coreN g T) where
  empty := h.law.empty
  mul i j := by
    simp only [Book.map]
    rw [T.map_seq]
    exact h.law.mul i j
  sep i j d := h.law.sep i j d

theorem rank (i : A ⊆ W) :
    T.mass (g.base A).v = corank (coreN g T A) := by
  change _ = _ - rk (T.pre (g.π A) ⊥)
  rw [← cost_formula]
  have e : T.map (g.π A) ⊤ = ⊤ := by
    apply top_unique
    have r := T.map_mono (g.π A) (show T.map (g.base A).up ⊤ ≤ ⊤ from le_top)
    rwa [← T.map_seq, h.split i, T.map_aid] at r
  rw [weight]
  dsimp only
  rw [e]; rfl


theorem independent : g.Independent W (weight T).rank := by
  intro A B C i j d
  change T.mass _ = T.mass _ * T.mass _
  rw [h.rank j, h.rank (i.left.trans j), h.rank (i.right.trans j)]
  exact h.lawN.sep i j d

theorem quotient (ht : (weight T).Strict) (hm : m.b.Valid W) : g.Quotient W where
  split := h.split
  empty := by
    have es := h.split (Finset.empty_subset W)
    have r : T.pre (g.π ∅) ⊥ = ⊥ := h.lawN.empty
    exact ⟨(g.base ∅).up, by simpa using fix_left ht es (f := aid _) (r.le.trans bot_le), es⟩
  mul {A B C} i j := by
    let μ : Mor (H (m.b.v A) ⊗ₒ H (m.b.v B)) (H (m.b.v C)) := (m.b.map H).mul A B C
    let f := μ ≫ₐ g.π C
    have ea := h.split (i.left.trans j)
    have eb := h.split (i.right.trans j)
    have left : ((g.base A).proj ▷ₐ _) ≫ₐ f = f := by
      rw [Slice.proj, wr_seq]
      apply fix_left ht
      · rw [← wr_seq, ea]
        simp
      · rw [show (⊥ : T.pred ((g.base A).v ⊗ₒ _)) = T.ten.cyl _ ⊥ from
          (T.ten.cyl_bot _).symm]
        dsimp [f]
        rw [← T.ten.cyl_pre, T.pre_seq, ← T.map_le_iff]
        exact h.lawN.mul i j

    have right : (_ ◁ₐ (g.base B).proj) ≫ₐ f = f := by
      rw [Slice.proj, wl_seq]
      apply fix_left ht
      · rw [← wl_seq, eb]
        simp
      · rw [show (⊥ : T.pred (_ ⊗ₒ (g.base B).v)) = T.ten.lcyl _ ⊥ from
          (T.ten.lcyl_bot _).symm]
        dsimp [f]
        rw [← T.ten.lcyl_pre, T.pre_seq, ← T.map_le_iff]
        exact h.lawN.mul' (hm.map _) i j
    change f = (g.base A).down ⊗ₐ (g.base B).down ≫ₐ
      (g.base A).up ⊗ₐ (g.base B).up ≫ₐ f
    rw [← Mor.seq_assoc, ← tMap_seq, ← wr_seq_wl, Mor.seq_assoc]
    change f = (g.base A).proj ▷ₐ _ ≫ₐ _ ◁ₐ (g.base B).proj ≫ₐ f
    rw [right, left]

end BaseOK
end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
