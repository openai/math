module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Halo
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade.Bench
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ToolsClosure

/-!
# Lifting cut freeness from a narrow lamp

Unit closure criterion as in `PIT/Lamp/Free`, without powering hypothesis.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp
open scoped Ac
variable {B : Bench} {p q : Lamp B} {X Y Z : B.N}

section
variable (h : p.Bright) {A : p.Cut X}
include h

private theorem of_unit
    (ha : ∀ u : Mor (p.eval (tUnit B.N)) (p.eval (tUnit B.N)),
      (p.eye.active.wl X u).push (p.wr A _) ≤ p.wr A _) :
    p.Free A := by
  intro r hr
  obtain ⟨m,hm⟩ := hr
  obtain ⟨f,rfl⟩ := h.rich.range A
  refine ⟨B.s.move m f, ?_, (B.s.supports_move m f).mono hm⟩
  obtain ⟨s,hs,hf⟩ := B.s.exists_tiny f
  obtain ⟨k,-,-,-,hkm,hk⟩ := B.S.extend m hs
  obtain ⟨u,-,hu⟩ := p.eye.store.inner (hs.sup (hs.act m)) hk
  let a := p.eye.active.wlIso X u
  have fix : (p.eye.active.wl X u.hom).push (p.wr (p.eye.map f).range _) =
      p.wr (p.eye.map f).range _ := by
    refine le_antisymm (ha _) ?_
    have t : a.inv.push _ ≤ _ := ha u.inv
    simpa only [← Mor.seq_push,a.inv_hom,Mor.aid_push] using! a.hom.push_mono t
  have ep : (p.eye.active.wl X u.hom).range = ⊤ := a.hom_epic.range
  rw [h.wr_range, ← Mor.range_seq, hu, Mor.range_seq, ep, Mor.push_top,
    ← p.eye.map_move, ← h.wr_range, ← h.wr_range] at fix
  rw [← hf hkm]
  simpa only [h.wr_unit] using
    congrArg (p.eval.map (tRUnit X).hom).push fix

private theorem closed (ha : p.Free A) (g : Mor (p.eval Y) (p.eval Z)) :
    (p.eye.active.wl X g).push (p.wr A Y) ≤ p.wr A Z := by
  obtain ⟨r,hr,hg⟩ := p.eye.store.exists_tiny g
  obtain ⟨f,rfl,hf⟩ := ha _ (B.S.bank_top.sdiff hr)
  rw [h.wr_range,h.wr_range, ← Mor.range_seq,
    ((p.eye.supports_map hf).commute hg disjoint_sdiff_self_left).eq, Mor.range_seq]
  exact Mor.push_le_range ..

end

public theorem Shade.Matches.free {S : p.Shade q} (s : S.Sound)
    {A : p.Cut X} {a : q.Cut X} (m : S.Matches A a) (ha : q.Free a) :
    p.Free A := by
  have := shadeTools
  apply of_unit s.wide.bright
  intro f
  obtain ⟨g,rfl⟩ := s.wide.rich.onto f
  have mm := m.wr s (tUnit B.N)
  rw [← p.eye.map_wl]
  exact LE.le.trans (Mor.push_le_iff.mp
    (((mm.reduces s).push s (B.A.wl X g)).le.trans
      (S.incl.sub_mono (by rw [q.eye.map_wl]; exact closed s.narrow.bright ha _)))) mm.ge

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches
open Supply PIT Emission

variable {I : Type} {K : Ac.{0}} [Tensor K]
variable {T : Theme I} {x : Years K T} {p q : ∀ i, Lamp (x i).bench}
variable {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
variable {t : Torches x q} {u : ∀ i, (p i).Shade (q i)}

public theorem RootFree.wide (f : t.RootFree U F a m)
    (g : Flat (m.station U F) a (t.duo F a m))
    (s : ∀ᶠ i in U.f, (u i).Sound) :
    (t.wide u).RootFree U F a m := by
  intro w c l k A n mark
  filter_upwards [f w c l k A n mark,s,(wide_agrees t u g s).cuts c k] with i fi si matches'
  exact (matches' _).free si fi

public theorem LitUp.wideRootFree {d} (g : t.LitUp U F a m d)
    (s : ∀ᶠ i in U.f, (u i).Sound) :
    (t.wide u).RootFree U F a m :=
  RootFree.wide (fun w c l => (g.pledge.sales w c l false).free l) g.pledge.flat s

end OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches
