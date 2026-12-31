module

public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Socket
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Padding a hot tower

Padding can go directly on the battery, preserving ribbon.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Strings

open CategoryTheory.Langlands

open Needle Channels
open scoped Ac
open RotorSet

variable {N : Ac.{0}} [Tensor N] {A Y : N}

def switch (A Y D : N) : IsoA ((A ⊗ₒ Y) ⊗ₒ D) ((A ⊗ₒ D) ⊗ₒ Y) :=
  (tAssoc ..).trans (((tLeft A).map_isIso (tBraid Y D).hom_isIso).iso.trans (tAssoc ..).symm)

theorem carries_switch {P : N} (x : Mor A (P ⊗ₒ A)) (Y D : N) :
    Carries (switch A Y D).hom (pad (pad x Y) D) (pad (pad x D) Y) := by
  have h : Carries (tAssoc A D Y).inv (pad x (D ⊗ₒ Y)) (pad (pad x D) Y) :=
    (carries_assoc x D Y).cancel (tAssoc ..).hom_isIso (by rw [IsoA.hom_inv]; exact carries_aid _)
  exact (carries_assoc x Y D).seq (((carries_aid _).tensor _).seq h)

theorem switch_braid (A Y D : N) :
    (switch A Y D).hom ≫ₐ (tBraid _ _).hom =
    (tBraid A Y).hom ▷ₐ D ≫ₐ (tAssoc _ _ _).hom := by
  apply (tBraid Y (A ⊗ₒ D)).hom_isIso.cancel_right.mp
  apply (tAssoc A D Y).hom_isIso.cancel_right.mp
  simp only [Mor.seq_assoc, raₐ% tSymmetry, tHexagon]
  dsimp [switch]
  rw [← raₐ% wr_seq, tSymmetry, tMap_aid]
  simp only [Mor.seq_assoc, Mor.aid_seq, IsoA.inv_hom, Mor.seq_aid]
  rfl

def extra (v : Spigot Y) (D : N) : Spigot Y := ⟨_, pad v.val D⟩

theorem tower_extra {root top : Spigot Y} {n} {p} (h : root.Tower n top p) (D : N) :
    (extra root D).Tower n (extra top D) (p ▷ₐ D) := by
  induction h with
  | leaf => rw [tMap_aid]; exact .leaf
  | @fork n c t π p q _ s l r ih =>
    have s' : (bip.lift (p ▷ₐ D) (q ▷ₐ D)).IsIso := Spigot.split_map (tRight D) s
    apply Spigot.Tower.fork ih (Spigot.split_seq s' (switch ..).hom_isIso)
    · simp only [extra, RotorSet.pad, Mor.seq_assoc]
      rw [← tAssoc_nat₂, ← raₐ% wr_seq, l, add_tMap, Mor.add_seq, tBraid_nat]
      simp only [wr_seq, Mor.seq_assoc]
      rw [tBraid_nat, raₐ% switch_braid, ← tAssoc_nat₂]
      rfl
    · have g : Carries q t.val (pad c.val Y) := r.symm
      exact Eq.symm ((g.tensor (aid D)).seq (carries_switch ..))

theorem hot_extra {v : Spigot Y} (h : v.Hot) (D : N) : (extra v D).Hot := by
  obtain ⟨u,rfl,h⟩ := h
  exact ⟨fun i => extra (u i) D, rfl, fun i => ⟨_, tower_extra (h i).choose_spec _⟩⟩

namespace Packet

variable {r : ℕ+} {ρ : N → ℝ} {x y : Pin Y}
variable (p : Packet r Y)

/-- Pad the battery, keeping ribbon. -/
def stretch (D : N) : Packet r Y := { p with spout := extra p.spout D }

variable {p}

theorem Season.stretch (s : p.Season ρ) (b : Spigot.IsRank ρ) {D : N} (d : ρ D = 1) :
    (p.stretch D).Season ρ := by
  refine ⟨⟨hot_extra s.fresh.hot D, s.fresh.split⟩, ?_, s.ribbon⟩
  change ρ (p.spout.carrier ⊗ₒ D) = 1
  rw [b.tensor, d, s.small, mul_one]

theorem line_stretch (D : N) (i) :
    Carries (switch _ _ _).hom (RotorSet.pad (p.line i) D) ((p.stretch D).line i) := by
  dsimp [line, stretch, extra]
  rw [← pad_post]
  exact carries_switch ..

theorem Has.stretch (h : p.Has x) (D : N) : (p.stretch D).Has (x.pad D) := by
  obtain ⟨c,s,e⟩ := h
  refine ⟨(c.pad D).coreChange (switch ..), ?_, ?_⟩
  · unfold Shows
    dsimp [emitter, Pin.pad]
    rw [← pad_post, ← pad_post]
    exact (Channels.Code.pad s D).coreChange _ (line_stretch _)
  · erw [Channels.e_coreChange, Channels.e_pad, e]; rfl

theorem Season.reaches (s : p.Season ρ) (h : p.Has x)
    (b : Spigot.IsRank ρ) (a : Pin.Reaches ρ x y) :
    ∃ q : Packet r Y, q.ribbon = p.ribbon ∧ q.Season ρ ∧ q.Has y := by
  obtain ⟨D, e, d, m⟩ := a
  exact ⟨p.stretch D, rfl, s.stretch b d, (h.stretch _).carry e m⟩

variable (p)

/-- Tuple with the other sign convention. -/
def plus : Spigot (pipe r Y) := p.spout.post (bipro.lift p.read)

theorem plus_line (i) :
    RotorSet.pad (p.plus.val ≫ₐ bipro.proj _ i ▷ₐ _) p.ribbon = p.line i := by
  simp [line, plus, Spigot.post, ← wr_seq]

variable {p}

theorem read_split (h : p.Fresh) :
    ∃ g, g ≫ₐ bipro.lift p.read = aid _ := by
  obtain ⟨s,t⟩ := h.split
  refine ⟨bipro.desc s, ?_⟩
  apply bipro.ext_out
  intro i
  rw [bipro.incl_desc_seq, Mor.seq_aid]
  apply bipro.ext_in
  intro j
  rw [Mor.seq_assoc, bipro.lift_proj, t]
  by_cases e : i = j
  · subst j; rw [bipro.incl_proj, ite_eq_left rfl]
  · rw [bipro.incl_proj_ne _ e, ite_eq_right e]

theorem Season.openPlus (s : p.Season ρ) : Fire.Open ρ p.plus :=
  ⟨_, _, _, read_split s.fresh, ⟨s.fresh.hot, s.small⟩, rfl⟩

end Packet

end OAI.NumberTheory.Langlands.LatticeModifications.Strings
