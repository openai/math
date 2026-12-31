module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Command
import Mathlib.Tactic.Linarith

/-!
# Sector symmetry
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open ArithmeticIntersections.Packet
variable {t : Terrain} {d : Desk t} {A : Zone t}

def sendEvent {P Q : Palette} (e : P.Emb Q) (x : Event P.Single) :=
  x.map (e.hom Mat.one).toBoundedLatticeHom

namespace Bout
variable (b : Bout d A)

lemma rank_compl {x y c} (h : IsCompl x c) (k : IsCompl y c) :
    rk (b.zone x) = rk (b.zone y) := by
  have e z (hz : IsCompl z c) : rk (b.zone z) + rk (b.zone c) =
      rk (b.zone ⊤) + rk (b.zone ⊥) := by
    rw [← rk_sup_add_rk_inf, ← b.inf, ← b.sup,hz.sup_eq_top,hz.inf_eq_bot]
  linarith [e x h, e y k]

lemma gap_zone (x y) : gap (b.zone x) (b.zone y) ≤ gap x y := by
  have h := gap_sup_add_gap_inf (b.tgt x) b.z.yes (b.tgt y) b.z.yes
  rw [gap_self,add_zero] at h
  apply ((le_add_of_nonneg_left (gap_nonneg ..)).trans h).trans
  rw [gap,gap, ← b.tgt.app_inf, b.tgt.rk_app, b.tgt.rk_app]

lemma splits (e : Event b.p.Single) : e.Splits b.z.yes :=
  Event.Comm.symm_yes ⟨b.central _,b.central _⟩

lemma symm {e f : Event b.p.Single}
    (l : e.Splits (f.yes ⊓ b.z.yes))
    (r : e.Splits (f.no ⊓ b.z.yes)) : f.Splits (e.yes ⊓ b.z.yes) := by
  have h := l.distrib r
  rw [← (b.central _).distrib (b.central _),f.both.sup_eq_top, top_inf_eq] at h
  rw [Event.Splits, inf_comm e.yes]
  conv_rhs => rw [h]
  congr 1 <;> ac_rfl

lemma vs (e : Event d.F.Single) {x y} (c : IsCompl x y)
    (l : ∀ p i, A p i → d.Switch p i x y e.yes)
    (r : ∀ p i, A p i → d.Switch p i x y e.no) :
    (sendEvent b.ctrl e).Splits (b.zone x) := by
  let a := sendEvent b.tgt ⟨_,_,c⟩
  exact b.symm (e:=a) (b.rule c l) (b.rule c r)

/-- Target event is actually a controller event too (when horizontal). -/
lemma here (e : Event d.F.Single) {x} (h : d.Horiz e.yes) (k : d.Horiz e.no)
    (hs : e.Splits (d.sf x)) :
    (sendEvent b.ctrl e).Splits (b.zone x) := by
  apply Event.Splits.inf _ (b.splits _)
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  change b.tgt x ⊓ b.ctrl e.yes ⊔ b.tgt x ⊓ b.ctrl e.no = _
  rw [← hu, ← hv, ← b.hor, ← b.hor,
    ← b.tgt.app_inf, ← b.tgt.app_inf, ← b.tgt.app_sup]
  congr 1
  apply d.sf.injective
  rw [d.sf.app_sup,d.sf.app_inf,d.sf.app_inf]
  change d.sf x ⊓ d.hf u ⊔ d.sf x ⊓ d.hf v = _
  rw [hu,hv]
  exact hs

lemma cone {x y} {u v : d.F.Single} (hu : d.Horiz u) (hv : d.Horiz v)
    (h : d.sf x ⊓ u ≤ d.sf y ⊔ v) :
    b.zone x ⊓ b.ctrl u ≤ b.zone y ⊔ b.ctrl v := by
  have e : b.tgt x ⊓ b.ctrl u ≤ b.tgt y ⊔ b.ctrl v := by
    obtain ⟨a,rfl⟩ := hu
    obtain ⟨c,rfl⟩ := hv
    rw [← b.hor, ← b.hor, ← b.tgt.app_inf, ← b.tgt.app_sup]
    apply b.tgt.toHom.mono
    rw [← d.sf.app_le_app,d.sf.app_inf,d.sf.app_sup]
    exact h
  unfold zone
  rw [inf_right_comm]
  apply (inf_le_inf e le_rfl).trans
  rw [(b.central _).distrib (b.central _)]
  exact sup_le_sup le_rfl inf_le_left

end Bout

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
