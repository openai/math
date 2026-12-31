module

public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralRelPic
public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.RelPicGauge
public import OAI.NumberTheory.Langlands.LatticeModifications.RelPicFr

/-! # Rate identities -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.IntegralRelPic

open AG hiding Near
open CategoryTheory GhostSystem GhostSystem.Lat

variable {p n : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {X : Space k} {G : GD X} {s t : GhostSystem p G n} {L M : s.Lat} (T : IntegralRelPic p k)

omit [PerfectRing k p] in
private lemma compare {A : Type*} [AddCommGroup A] (w : UnitWalk L M)
    (f g : s.Lat → s.Lat → A)
    (hf : ∀ {L M N}, Near L M → Near M N → f L M + f M N = f L N)
    (hg : ∀ {L M N}, Near L M → Near M N → g L M + g M N = g L N)
    (base : ∀ {L M}, Down 1 L M → f L M = g L M) : f L M = g L M := by
  have refl (L) : f L L = g L L := by
    have h := hf (.refl L) (.refl L)
    have k := hg (.refl L) (.refl L)
    simp at h k
    exact h.trans k.symm
  induction w with
  | down h => exact base h
  | refl => exact refl _
  | symm w ih =>
    apply add_left_cancel (a := f _ _)
    rw [hf w.near w.near.symm, ih, hg w.near w.near.symm, refl]
  | trans w v ih jh => rw [← hf w.near v.near, ih, jh, hg w.near v.near]

variable [PerfectLocal p X] [PerfectLocal p G.arr]

lemma self (L : s.Lat) : T.get L L = 0 := by simpa using T.add (.refl L) (.refl L)

lemma one (h : Down 1 L M) :
    T.get L M = (ELine.mk (L.quot _ h.le) h.hasRank).cls := by
  rw [T.down h, EQC.det_one]
  rfl

open scoped TensorProduct

lemma rational [RelPicAPI p k] (h : L.Near M) :
    (1 : ℚ) ⊗ₜ[ℤ] T.get L M = L.relPic M := by
  refine RelPicAPI.resolve h fun u w => ?_
  rw [EPic.pullQ_tmul, T.pull h u, h.pull_relPic u]
  refine compare w (fun L M => (1 : ℚ) ⊗ₜ[ℤ] T.get L M) relPic ?_ Near.relPic_add ?_
  · intro L M N h k; rw [← TensorProduct.tmul_add, T.add h k]
  · intro L M h; rw [T.down h, h.relPic]

variable [IntegralRelPicAPI p k]

lemma unique (S : IntegralRelPic p k) (h : L.Near M) : T.get L M = S.get L M := by
  refine IntegralRelPicAPI.resolve h fun u w => ?_
  rw [T.pull h u, S.pull h u]
  exact compare w T.get S.get T.add S.add fun d => by rw [T.down d, S.down d]

lemma gauge (h : L.Near M) (g : s.ReGauge t) :
    T.get (L.gauge g) (M.gauge g) = T.get L M := by
  refine IntegralRelPicAPI.resolve h fun u w => ?_
  rw [T.pull (h.gauge g) u, T.pull h u]
  refine compare w (fun L M => T.get (L.gauge (g.pull u)) (M.gauge (g.pull u))) T.get
    (fun h k => T.add (h.gauge _) (k.gauge _)) T.add ?_
  intro L M d
  rw [T.one (d.gauge _), T.one d]
  exact ELine.cls_eq (d.quot_gauge _).some.symm

lemma shrink (h : L.Near M) (i : ℤ) :
    T.get (L.shrink i) (M.shrink i) = T.get L M := by
  simpa only [gauge_scale] using T.gauge h (s.scaleGauge i)

omit [IntegralRelPicAPI p k] in
private lemma negFrame (d : ℕ) (L M : ELine G)
    (c : SemiCorr p (-d : ℤ) L.sheaf M.sheaf) :
    p^d • M.cls = L.cls := by
  obtain ⟨N, ⟨f⟩, e⟩ := c.extend d
  rw [neg_add_cancel] at f
  rw [← e]
  exact ELine.cls_eq (f.compare (SemiCorr.zero p _)).some

lemma negFr (h : L.Near M) (d : ℕ) :
    p^d • T.get (L.fr (-d : ℤ)) (M.fr (-d : ℤ)) = T.get L M := by
  refine IntegralRelPicAPI.resolve h fun u w => ?_
  rw [map_nsmul, T.pull (h.fr _) u, T.pull h u]
  refine compare w (fun L M => p^d • T.get (L.fr (-d : ℤ)) (M.fr (-d : ℤ))) T.get
    ?_ T.add ?_
  · intro L M N h k; rw [← smul_add, T.add (h.fr _) (k.fr _)]
  · intro L M k
    rw [T.one (k.fr _), T.one k]
    exact negFrame d _ _ (L.frCorr M _ k.le)

end OAI.NumberTheory.Langlands.LatticeModifications.IntegralRelPic
