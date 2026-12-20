/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rich.Mail
public import OAI.NumberTheory.RankCircuits.Backpost.Oversize
public import OAI.NumberTheory.RankCircuits.Backpost.Recall
public import OAI.NumberTheory.RankCircuits.Backpost.Express

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Backpost.Wrap

open Square Igneous NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

private theorem nick {z : Station} {A : z.mat} {s : Slot} {g : Scale}
    (_l : g ≤ z.G) (src : s.Good z.u) (p : z.price A ≺ₐ[g.v] s.mu) :
    z.Cheap A ∧ z.price A + 1/z.n ≤ s.mu ∧
    ∀ r : z.G.R, 0 ≤ r → r ≤ z.G.res (z.price A + 1/z.n) →
      g.Tiny (r / z.G.res s.mu).val := by
  refine ⟨by trop,by trop,fun r hr b => ?_⟩
  rtrop

variable {s t : Slot} (h : Wrap s t) (z : Archive)

def tube : Arena.Tube (z.stageView s) (z.stageView t) :=
  (h.embeds z).tube (h.postage z).regular

theorem tube_link (x) : (h.tube z).Link x (h.mail z x) :=
  (h.embeds z).tube_link (h.postage z).regular x

variable {A : z.main.mat} (p : z.main.price A ≺ₐ[gS.v] s.mu)
include p

/-- The stamps intertwine vertical actions up to negligible leakage. -/
theorem stamp_ver (i : h.countI) (u : (z.main.X s).Sub) :
    (z.stageView s).Tiny
      (((h.stamp z i).image ((z.main.ver s A).image u)).leak
        ((z.main.ver t A).image ((h.stamp z i).image u))) := by
  rw [stamp, Plates.runIn, z.main.ev_vx (h.live_tgt z) ((h.run z).pass i),
    ← Hom.image_comp,← Hom.image_comp, Hom.comp_assoc,
    ← Hom.comp_assoc (z.main.ver t A)]
  obtain ⟨pa,pp,w⟩ := nick (z := z.main) (by trop) h.src p
  rw [Params.natMat,z.main.ver_scalar_comm (h.live_tgt z) ((h.run z).pass i).cheap pa, Hom.comp_assoc,
    Hom.image_comp, Hom.image_comp (z.main.ver t _)]
  unfold Chart.Tiny Chart.rel
  rw [z.unit_stageView h.src]
  exact w _ (Sub.leak_nonneg ..) ((Hom.leak_image_le ..).trans
      (z.main.recall (h.live_src z) (h.live_tgt z) A pp u))

/-- Cheap vertical automorphisms couple. -/
theorem couples_ver {a : (z.main.X s).Aut} {b : (z.main.X t).Aut}
    (ha : a.hom = z.main.ver s A) (hb : b.hom = z.main.ver t A) :
    (h.tube z).Couples ((z.stageView s).act a) ((z.stageView t).act b) := by
  apply (h.embeds z).tube_couples (h.postage z).regular
  apply (h.postage z).mail_act
  intro i u
  have k := h.stamp_ver z p i u
  rw [← ha, ← hb] at k
  exact k

end OAI.NumberTheory.RankCircuits.Backpost.Wrap
