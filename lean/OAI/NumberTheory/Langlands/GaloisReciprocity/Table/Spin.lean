module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Tune.Precision
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Tune.Audience

/-!
# Shear in zoom
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Zoom

variable {L : ℕ → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] (z : Zoom)

def turnBeam {M : Type} [CompleteLattice M] [Ranked M] (t : Turn M) : Beam M M where
  toFun := t
  rank' := t.rank
  map_sup' := map_sup t
  map_inf' := map_inf t
  map_top' := map_top t
  map_bot' := map_bot t

def twist (f : (i : ℕ) → Turn (L i)) : z.View L ≃o z.View L where
  toFun := z.beam (fun i => turnBeam (f i))
  invFun := z.beam (fun i => turnBeam (f i).symm)
  left_inv x := by
    obtain ⟨y,rfl⟩ := z.exists_rep x
    exact congrArg z.see (funext fun i => (f i).symm_apply _)
  right_inv x := by
    obtain ⟨y,rfl⟩ := z.exists_rep x
    exact congrArg z.see (funext fun i => (f i).apply_symm _)
  map_rel_iff' := z.beam_le _

end Zoom

def underCut {L : Type} [Preorder L] (e : L ≃o L) {x} (h : e x = x) :
    Set.Iic x ≃o Set.Iic x where
  toFun y := ⟨e y,(e.monotone y.2).trans_eq h⟩
  invFun y := ⟨e.symm y,e.symm_apply_le.mpr ((show y.val ≤ x from y.2).trans_eq h.symm)⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)
  map_rel_iff' := e.le_iff_le

open Filter

namespace Tune

variable {t : Terrain} {R : Type} [CommRing R] [Finite R] [Nontrivial R] {Q : Quest t R}
  (a : Tune Q)

variable (v : Q.Row)

def bend := a.zoom.twist (fun i => (a.cmd i v).run (a.slot i v))

lemma bend_full : a.bend v a.hall.full = a.hall.full := by
  rw [a.full_eq]
  refine a.zoom.see_eq.mpr (a.zoom_tol.mono (Eventually.of_forall fun i =>
    ⟨rdist_nonneg ..,(a.tight i v).hold⟩))

def K := underCut (a.bend v) (a.bend_full v)

variable {P : ℕ → Palette}
  (c : (i : ℕ) → (a.d i).F.Emb (P i)) (d : (i : ℕ) → (a.d i).S.Emb (P i))

def across := a.zoom.twist fun i => (a.cmd i v).act (a.slot i v) (c i)

abbrev ctrl := a.zoom.beam fun i => pb (c i)

abbrev tgt := a.zoom.beam fun i => pb (d i)

lemma across_ctrl (x) : a.across v c (a.ctrl c x) = a.ctrl c (a.bend v x) := by
  obtain ⟨y,rfl⟩ := a.zoom.exists_rep x
  exact congrArg a.zoom.see (funext fun i => (a.cmd i v).run_as ..)

lemma across_full :
    a.across v c (a.ctrl c a.hall.full) = a.ctrl c a.hall.full := by
  rw [across_ctrl,bend_full]

lemma audience_val (w) :
    (a.audience.atom w).val =
      a.zoom.see (fun i => a.strongPass i w) ⊓ a.hall.strong := by
  apply a.scene.z.beam_inj (fun i => pb (a.d i).sf)
  change (a.crowd.atom w).val = a.scene.sf (_ ⊓ _)
  rw [a.crowd_atom,map_inf a.scene.sf,a.hall.lift_strong]
  exact congrArg (· ⊓ _) (congrArg a.see (funext fun i => (a.sf_pass i w).symm))

lemma across_tgt
    (h : a.tgt d a.hall.strong = a.ctrl c a.hall.full)
    (z : (i : ℕ) → (P i).Single) (w) (u : R)
    (e : ∀ᶠ i in late, rdist ((a.cmd i v).act (a.slot i v) (c i)
      (d i (a.strongPass i w) ⊓ z i))
      (d i (a.strongPass i (w + u • v)) ⊓ z i) ≤ a.tol i) :
    a.across v c (a.tgt d (a.audience.atom w).val ⊓ a.zoom.see z) =
      a.tgt d (a.audience.atom (w + u • v)).val ⊓ a.zoom.see z := by
  simp only [a.audience_val,map_inf (a.tgt d),h]
  rw [inf_right_comm, InfHomClass.map_inf, across_full,
    inf_right_comm (a.tgt d _) (a.ctrl c _)]
  exact congrArg (· ⊓ _) (a.zoom.see_eq.mpr
    (a.zoom_tol.mono (e.mono fun _ hi => ⟨rdist_nonneg ..,hi⟩)))

end Tune

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
