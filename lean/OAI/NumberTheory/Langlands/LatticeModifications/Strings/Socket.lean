module

public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Make
public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Key
public import OAI.NumberTheory.Langlands.LatticeModifications.Fire.Fire
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Tuples with ribbons, and pin certification

* `Packet.Season`: also specify ribbon rank.
* `Packet.tuple`: the actual recipe multipliers (including sign) on a
  **rank-one** battery, satisfying `Fire.Open` during the season.
* `Packet.Has`: encoding a Needle pin, tracking the selector too.
* `Certified`: Ready with these upgrades. Make a certified pin.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Strings

open Needle
open scoped Ac

variable {N M : Ac.{0}} [Tensor N] [Tensor M] {Y : N} {r : ℕ+}
variable {ρ : N → ℝ}

namespace Packet

open CategoryTheory.Langlands

/-- In season. -/
structure Season (p : Packet r Y) (ρ : N → ℝ) : Prop where
  fresh : p.Fresh
  small : p.Small ρ
  ribbon : (r : ℕ) * ρ p.ribbon = 1

variable (p : Packet r Y)

def voice : Mor p.source (pipe r Y) :=
  bipro.lift fun
    | none => p.read none
    | some i => -p.read (some i)

/-- The row multipliers jointly on their battery; ribbon **not** included. -/
def tuple : Spigot (pipe r Y) := p.spout.post p.voice

/-- Row entry with ribbon. -/
def listen (i : Option (Fin r)) : Mor p.core (Y ⊗ₒ p.core) :=
  RotorSet.pad (p.tuple.val ≫ₐ bipro.proj _ i ▷ₐ _) _

theorem listen_none : p.listen none = p.line none := by
  simp [listen, tuple, Spigot.post, line, ← wr_seq, voice]

theorem listen_some (i) : p.listen (some i) = -p.line (some i) := by
  simp [listen, tuple, Spigot.post, line, ← wr_seq, voice, RotorSet.pad, neg_tMap]

variable {p}

theorem voice_split (h : p.Fresh) : ∃ g, g ≫ₐ p.voice = aid _ := by
  obtain ⟨s, t⟩ := h.split
  refine ⟨bipro.desc (fun | none => s none | some i => -s (some i)), ?_⟩
  apply bipro.ext_out
  intro i
  rw [voice, bipro.incl_desc_seq, Mor.seq_aid]
  apply bipro.ext_in
  intro j
  rw [Mor.seq_assoc, bipro.lift_proj]
  by_cases e : i = j
  · subst j; rw [bipro.incl_proj]
    cases i <;> simp [t]
  · rw [bipro.incl_proj_ne _ e]
    cases i <;> cases j <;>
      simp only [Mor.neg_seq, Mor.seq_neg, t, ite_eq_right e, neg_zero]
    exact (e rfl).elim

/-- Rotor-projection freshness; thus in a full lamp all the homogeneous
tests (see Tokens). -/
theorem Season.openTuple (s : p.Season ρ) : Fire.Open ρ p.tuple :=
  ⟨_, _, _, voice_split s.fresh, ⟨s.fresh.hot, s.small⟩, rfl⟩

theorem Season.pad (s : p.Season ρ) (h : Spigot.IsRank ρ) {D : N} (e : ρ D = 1) :
    (p.pad D).Season ρ :=
  ⟨s.fresh.pad _, s.small, by
    change (r : ℕ) * ρ (p.ribbon ⊗ₒ D) = 1
    rw [h.tensor, e, mul_one, s.ribbon]⟩

theorem Season.map (s : p.Season ρ) (F : STFun N M)
    {ρ' : M → ℝ} (rF : ∀ X, ρ' (F X) = ρ X) : (p.map F).Season ρ' :=
  ⟨s.fresh.map F, (rF _).trans s.small,
    (congrArg (((r : ℕ) : ℝ) * ·) (rF _)).trans s.ribbon⟩

theorem Season.post (s : p.Season ρ) {Z : N} (q : Mor Y Z)
    (d) (e : d ≫ₐ q = aid _) : (p.post q).Season ρ :=
  ⟨s.fresh.post q d e, s.small, s.ribbon⟩

theorem season_unit (u : ρ (tUnit N) = 1) {z : Spigot (bip Y Y)}
    (h : z.Rotor ρ) : (unit z).Season ρ :=
  ⟨unit_fresh h.hot, h.rank, by simp [unit, u]⟩

theorem in_season (w : Spigot.Supply ρ) (d : ∃ D, (r : ℕ) * ρ D = 1) (Y : N) :
    ∃ q : Packet r Y, q.Season ρ := by
  obtain ⟨v, h⟩ := w (pipe r Y)
  obtain ⟨D, e⟩ := d
  exact ⟨wide r Y v D, wide_fresh h.hot D, h.rank, e⟩

end Packet

/-- Just the emitter. -/
def emitter (x : Pin Y) : Spigot (bip Y Y) := ⟨_, x.emit⟩

/-- Channels and matching selector. -/
def Packet.Has (p : Packet r Y) (x : Pin Y) : Prop :=
  ∃ c : Channels r p.core x.carrier, p.Shows (emitter x) c ∧ c.e 0 = x.e

/-- Ready and certified as a selected pin. -/
def Certified (r : ℕ+) (ρ : N → ℝ) (x : Pin Y) : Prop :=
  ∃ p : Packet r Y, p.Season ρ ∧ p.Has x

open Packet

variable {p : Packet r Y} {x y : Pin Y}

theorem Certified.ready (h : Certified r ρ x) : Ready r ρ (emitter x) := by
  obtain ⟨q, s, _, a, _⟩ := h
  exact q.ready s.fresh s.small a

theorem Packet.Has.sharp (h : p.Has x) : x.Sharp := by
  obtain ⟨c, s, e⟩ := h
  constructor <;> rw [← e]
  · exact Channels.Code.sharp₀ s _
  · exact Channels.Code.sharp₁ s

theorem Certified.sharp (h : Certified r ρ x) : x.Sharp :=
  h.choose_spec.2.sharp

theorem Certified.light (h : Certified r ρ x) (b : Spigot.IsRank ρ) :
    ρ x.carrier = 1 := by
  obtain ⟨q, s, c, _⟩ := h
  rw [c.rank b, core, b.tensor, s.small, one_mul, s.ribbon]

theorem Certified.unit (u : ρ (tUnit N) = 1) (h : (emitter x).Rotor ρ)
    (e : x.e = aid _) : Certified 1 ρ x :=
  ⟨_, season_unit u h, _, shows_unit _, (single_e _ _).trans e.symm⟩

def Packet.pin (p : Packet r Y) : Pin Y :=
  ⟨_, p.make.val, (Channels.canonical r p.core).e 0⟩

theorem Packet.has_pin (p : Packet r Y) : p.Has p.pin :=
  ⟨_, shows_make p, rfl⟩

theorem Packet.Season.certified (s : p.Season ρ) : Certified r ρ p.pin :=
  ⟨_, s, p.has_pin⟩

theorem Packet.Has.pad (h : p.Has x) (D : N) : (p.pad D).Has (x.pad D) := by
  obtain ⟨c, s, e⟩ := h
  exact ⟨_, s.pad D, (p.e_padChannels c D 0).trans (congrArg (· ▷ₐ D) e)⟩

theorem Packet.Has.carry (h : p.Has x) (e : IsoA x.carrier y.carrier)
    (a : x.Moves y e.hom) : p.Has y := by
  obtain ⟨c, s, j⟩ := h
  refine ⟨c.carry e, s.carry (w := emitter y) e a.emit, ?_⟩
  rw [c.e_carry, j, a.e, e.inv_hom_seq]

theorem Certified.reaches (h : Certified r ρ x) (b : Spigot.IsRank ρ)
    (a : Pin.Reaches ρ x y) : Certified r ρ y := by
  obtain ⟨_, s, t⟩ := h
  obtain ⟨_, e, d, m⟩ := a
  exact ⟨_, s.pad b d, (t.pad _).carry e m⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Strings
