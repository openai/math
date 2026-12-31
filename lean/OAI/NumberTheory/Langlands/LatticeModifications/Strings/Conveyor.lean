module

public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Channels.Fingerboard
public import OAI.NumberTheory.Langlands.Spigot.SpigotMap
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Packet transport

`Packet`: a hot spigot (fresh at all heights), independent readouts,
and a ribbon: a spectator that's carried through. One key throughout
is to remember the **same** packet after changes of carrier or base
(including quotient). This is stronger and more complex than just
tracking that some packet exists, but reflects our goal of fidelity
to the prescription of a tuple.

Here: a carried duo, equipped with channels and selector (channel
zero idempotent). How the criterion `Shows` moves. In addition,
several constructions preserve independence and heat (`Fresh`).
Rank requirement (`Small`) is separately transparent, as it's only
about the inner packet, ignoring ribbon and channels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Strings

open Channels
open RotorSet (Carries)
open scoped Ac
variable {N M : Ac.{0}} [Tensor N] [Tensor M] {Y Z : N} {r : ℕ+}
namespace Packet

variable (p : Packet r Y)

theorem ready {ρ} (f : p.Fresh) (s : p.Small ρ)
    {z c} (h : p.Shows z c) : Ready r ρ z := ⟨p, f, s, c, h⟩

def pad (D : N) : Packet r Y := { p with ribbon := p.ribbon ⊗ₒ D }

def post (q : Mor Y Z) : Packet r Z :=
  ⟨_, fun i => p.read i ≫ₐ q, p.spout, p.ribbon⟩

theorem line_post (q : Mor Y Z) : (p.post q).line = fun i => p.line i ≫ₐ q ▷ₐ _ := by
  funext i
  dsimp [post, line]
  rw [wr_seq, ← Mor.seq_assoc, pad_post]

def map (F : STFun N M) : Packet r (F Y) :=
  ⟨_, fun i => F.map (p.read i), p.spout.map F, F p.ribbon⟩

theorem carries_map (F : STFun N M) (i) :
    Carries (F.mul _ _).inv (tune F (p.line i)) ((p.map F).line i) := by
  have h := tune_pad F (p.spout.val ≫ₐ p.read i ▷ₐ _) p.ribbon
  rw [tune_post] at h
  exact h

variable {p}

theorem Fresh.pad (f : p.Fresh) (D : N) : (p.pad D).Fresh := ⟨f.hot, f.split⟩

theorem Fresh.map (f : p.Fresh) (F : STFun N M) : (p.map F).Fresh := by
  refine ⟨f.hot.map F, ?_⟩
  obtain ⟨s, h⟩ := f.split
  refine ⟨fun i => F.map (s i), fun i j => ?_⟩
  dsimp [Packet.map]
  rw [← F.map_seq, h]
  split <;> simp

theorem Fresh.post (f : p.Fresh) (q : Mor Y Z) (s : Mor Z Y) (e : s ≫ₐ q = aid _) :
    (p.post q).Fresh := by
  refine ⟨f.hot, ?_⟩
  obtain ⟨t, h⟩ := f.split
  refine ⟨fun i => s ≫ₐ t i, fun i j => ?_⟩
  dsimp [Packet.post]
  rw [Mor.seq_assoc, raₐ% h]
  split <;> simp [e]

variable {E : N}
variable (p)

def padChannels (c : Channels r p.core E) (D : N) :
    Channels r (p.pad D).core (E ⊗ₒ D) :=
  (c.pad D).coreChange (tAssoc _ _ _)

theorem e_padChannels (c : Channels r p.core E) (D : N) (i) :
    (p.padChannels c D).e i = c.e i ▷ₐ D := by
  erw [padChannels, e_coreChange, e_pad]

def mapChannels (c : Channels r p.core E) (F : STFun N M) :
    Channels r (p.map F).core (F E) :=
  (c.map F.toAF).coreChange (F.mul _ _).symm

theorem e_mapChannels (c : Channels r p.core E) (F : STFun N M) (i) :
    (p.mapChannels c F).e i = F.map (c.e i) := by
  erw [mapChannels, e_coreChange, e_map]

variable {p}
variable {z : Spigot (bip Y Y)} {c : Channels r p.core z.carrier}

theorem Shows.carry (h : p.Shows z c)
    {w : Spigot (bip Y Y)}
    (e : IsoA z.carrier w.carrier) (a : Carries e.hom z.val w.val) :
    p.Shows w (c.carry e) :=
  Code.carry h e (carries_post a _) (carries_post a _)

theorem Shows.pad (h : p.Shows z c) (D : N) :
    (p.pad D).Shows ⟨_, RotorSet.pad z.val D⟩ (p.padChannels c D) := by
  unfold Shows
  dsimp only
  rw [← pad_post, ← pad_post]
  exact (Code.pad h D).coreChange _ (fun i => RotorSet.carries_assoc ..)

theorem Shows.reach (h : p.Shows z c)
    {w : Spigot (bip Y Y)} {D : N}
    (e : IsoA (z.carrier ⊗ₒ D) w.carrier)
    (a : Carries e.hom (RotorSet.pad z.val D) w.val) :
    (p.pad D).Shows w ((p.padChannels c D).carry e) :=
  (h.pad D).carry e a

/-- The quotient chart prescription for one duo. -/
def zoom (z : Spigot (bip Y Y)) (F : STFun N M) {Z : M} (q : Mor (F Y) Z) :
    Spigot (bip Z Z) where
  carrier := F z.carrier
  val := F.map z.val ≫ₐ (F.mul _ _).inv ≫ₐ
    ((F.bipIso _ _).hom ≫ₐ bip.map q q) ▷ₐ _

theorem Shows.zoom (h : p.Shows z c) (F : STFun N M) {Z : M} (q : Mor (F Y) Z) :
    ((p.map F).post q).Shows (Packet.zoom z F q) (p.mapChannels c F) := by
  have g : Code (p.mapChannels c F)
      (tune F (z.val ≫ₐ bip.fst ▷ₐ _)) (tune F (z.val ≫ₐ bip.snd ▷ₐ _)) (p.map F).line :=
    (Code.map F h).coreChange (F.mul _ _).symm (p.carries_map F)
  rw [tune_post, tune_post] at g
  have g' := g.post q
  rw [Mor.seq_assoc, ← wr_seq, Mor.seq_assoc (tune F z.val), ← wr_seq] at g'
  unfold Shows
  rw [line_post]
  dsimp [Packet.zoom]
  simp only [Mor.seq_assoc, ← wr_seq]
  rw [bip.map_fst, bip.map_snd, raₐ% AF.bipIso_hom_fst, raₐ% AF.bipIso_hom_snd]
  simp only [tune, Mor.seq_assoc] at g'
  exact g'

end Packet

variable {E C : N} {u v : Mor E (Y ⊗ₒ E)} {x : Option (Fin r) → Mor C (Y ⊗ₒ C)}
variable {c : Channels r C E}

namespace Channels.Code

theorem base_proj (h : c.Code u v x) (i) : Carries (c.proj i) u (x none) := by
  apply c.ext_out
  intro j
  rw [raₐ% h.base, ← wl_seq, raₐ% c.inl_proj, c.inl_proj]
  split <;> simp

theorem sharp₀ (h : c.Code u v x) (i) : Carries (c.e i) u u :=
  (h.base_proj i).seq (h.base i)

theorem sharp₁ (h : c.Code u v x) : v ≫ₐ Y ◁ₐ c.e 0 = v := by
  apply c.ext_out
  intro i
  rw [raₐ% h.row, ← wl_seq, c.inl_self, h.row]

end Channels.Code

variable {z w : Spigot (bip Y Y)} {ρ : N → ℝ}

theorem Ready.reach (h : Ready r ρ z) {D : N} (e : IsoA (z.carrier ⊗ₒ D) w.carrier)
    (a : Carries e.hom (RotorSet.pad z.val D) w.val) : Ready r ρ w := by
  obtain ⟨p,f,s,c,h⟩ := h
  exact ⟨p.pad D, f.pad D, s, _, h.reach e a⟩

theorem Ready.zoom (h : Ready r ρ z) (F : STFun N M)
    {ρ' : M → ℝ} (rF : ∀ X, ρ' (F X) = ρ X)
    {Z : M} (q : Mor (F Y) Z) (d : Mor Z (F Y)) (e : d ≫ₐ q = aid _) :
    Ready r ρ' (Packet.zoom z F q) := by
  obtain ⟨p,f,s,c,h⟩ := h
  refine ⟨_, (f.map F).post q d e, ?_, _, h.zoom F q⟩
  exact (rF _).trans s

end OAI.NumberTheory.Langlands.LatticeModifications.Strings
