module

public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Masks
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Same
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# The packed-price contest

Given an arbitrary challenger tuple of individual spigots, we can
have them play jointly through masks in binary format, with identical
individual prices. The result is beaten in every coupled price test
by the ready duo.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Strings

open Mirror Palet
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable {E Y : N} {r : ℕ+}

def RotorWins (G : Palet N C) : Prop :=
  ∀ {Y : N} {v w : Spigot Y}, v.Rotor G.rank → G.rank w.carrier = 1 → G.Beats v w

/-- Dispatch with matching prices to individual spigots. -/
def Played (G : Palet N C) (x : Option (Fin r) → Spigot Y)
    (m : Masks r E) (g : Mor E (bip Y Y ⊗ₒ E)) : Prop :=
  ∃ y, m.Dispatch g y ∧
    ∀ (i) {X Z} (f : Mor (X ⊗ₒ Y) Z), G.Same (plug (x i).val f) (plug (y i) f)

theorem Played.base {G : Palet N C} {x : Option (Fin r) → Spigot Y}
    {m : Masks r E} {g} (h : Played G x m g)
    {X Z} (f : Mor (X ⊗ₒ Y) Z) :
    G.Same (plug (x none).val f) (plug g (X ◁ₐ bip.fst ≫ₐ f)) := by
  obtain ⟨_, d, a⟩ := h
  rw [plug_proj, d.base]
  exact a _ _

variable {G : Palet N C} {p : Packet r Y} {z : Spigot (bip Y Y)}
open Channels

private theorem realize (h : p.Fresh) (y : Option (Fin r) → Mor E (Y ⊗ₒ E)) :
    ∃ v : Mor E (p.source ⊗ₒ E), ∀ i, v ≫ₐ p.read i ▷ₐ _ = y i := by
  obtain ⟨s,b⟩ := h.split
  refine ⟨∑ i, y i ≫ₐ s i ▷ₐ _, fun i => ?_⟩
  rw [Mor.sum_seq, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Mor.seq_assoc, ← wr_seq, b, ite_eq_left rfl, tMap_aid, Mor.seq_aid]
  · intro j _ n
    rw [Mor.seq_assoc, ← wr_seq, b, ite_eq_right n]
    simp

private theorem play [BoardKit] (h : p.Fresh)
    {D} (d : G.rank D = 1) (m : Masks r D)
    (x : Option (Fin r) → Spigot Y) (hx : ∀ i, G.rank (x i).carrier = 1) :
    ∃ w : Spigot p.source, G.rank w.carrier = 1 ∧
      Played G x (m.wl w.carrier) (Side.send (Side.load m p.read) w) := by
  have t := BoardKit.make_runs G.isRank G.unit_rank hx
  obtain ⟨v,e⟩ := realize h (Mixer.make x).send
  let w : Spigot p.source := ⟨_,v⟩
  refine ⟨w, t.one, _, Side.dispatch m p.read w, fun i _ _ f => ?_⟩
  change G.Same _ (plug (RotorSet.pad (v ≫ₐ p.read i ▷ₐ _) D) f)
  rw [e]
  exact (G.same_mixer t i f).trans (G.same_pad _ d f)

private theorem also {v w : Spigot (bip Y Y)} {c c'}
    (s : p.Shows z c) (t : p.Shows v c') (b : G.Beats v w) : G.Beats z w where
  rank := (G.isRank.iso (c.matchIso c')).trans b.rank
  rank' := b.rank'
  le A f B := (b.le A f B).trans (((G.same_carries _ (s.unique t) f).cost A B).symm.le)

theorem Ready.contest [BoardKit] (wins : RotorWins G)
    (h : Ready r G.rank z) (hz : G.rank z.carrier = 1)
    (x : Option (Fin r) → Spigot Y) (hx : ∀ i, G.rank (x i).carrier = 1) :
    ∃ w : Spigot (bip Y Y), G.Beats z w ∧ ∃ m, Played G x m w.val := by
  obtain ⟨q, f, small, c, s⟩ := h
  let u := canonical r q.ribbon
  have d : G.rank (carrier r q.ribbon) = 1 := by
    rw [← hz, c.rank G.isRank, Packet.core, G.isRank.tensor, small, one_mul,
      carrier_rank G.isRank]
  obtain ⟨w, r₁, a⟩ := play f d u.masks x hx
  have b : G.Beats q.spout w := wins ⟨f.hot, small⟩ r₁
  exact ⟨_, also s (q.shows_route u) (Side.beats_route b d _), _, a⟩

theorem Ready.false_beats [BoardKit] (wins : RotorWins G)
    (h : Ready r G.rank z) (hz : G.rank z.carrier = 1)
    {v : Spigot Y} (hv : G.rank v.carrier = 1) :
    G.Beats (z.post bip.fst) v where
  rank := hz
  rank' := hv
  le {X} _ A f B := by
    obtain ⟨w, b, _, a⟩ := h.contest wins hz (fun _ => v) (fun _ => hv)
    have g := b.le A (X ◁ₐ bip.fst ≫ₐ f) B
    rw [fee, fee, plug_proj z.val] at g
    exact ((a.base f).cost A B).le.trans g

/-! ### Playing on a mixer -/

variable {D H : N}
open RotorSet (Carries carries_carry carries_aid)

def Masks.follows (m : Masks r E) (e : IsoA H E) : Masks r H where
  mask i := e.hom ≫ₐ m.mask i ≫ₐ e.inv
  detect := by
    obtain ⟨a,s⟩ := m.detect
    have t := congrArg (fun f => e.hom ≫ₐ f ≫ₐ e.inv) s
    exact ⟨fun i => e.hom ≫ₐ a i ≫ₐ e.inv, by simpa [Mor.seq_sum, Mor.sum_seq] using t⟩

namespace Masks

open CategoryTheory.Langlands

variable (e : IsoA H (D ⊗ₒ E))

def lift (m : Masks r E) := (m.wl D).follows e

def ride (y : Mor E (Y ⊗ₒ E)) : Mor H (Y ⊗ₒ H) :=
  RotorSet.carry (Mixer.last y D) e.symm

private theorem ride_post (y : Mor E (Y ⊗ₒ E)) {Z : N} (f : Mor Y Z) :
    ride e y ≫ₐ f ▷ₐ _ = ride e (y ≫ₐ f ▷ₐ _) := by
  simp only [ride, Mixer.last, RotorSet.carry, RotorSet.pad]
  strings

private theorem ride_mask (m : Masks r E) (i) (y : Mor E (Y ⊗ₒ E)) :
    ride e (m.mask i ≫ₐ y) = (m.lift e).mask i ≫ₐ ride e y := by
  change _ = (e.hom ≫ₐ D ◁ₐ m.mask i ≫ₐ e.inv) ≫ₐ _
  rw [ride, ride, RotorSet.carry, RotorSet.carry]
  change _ = _ ≫ₐ e.hom ≫ₐ _
  rw [Mor.seq_assoc, Mor.seq_assoc, e.inv_hom_seq]
  simp only [Mixer.last, RotorSet.carry, RotorSet.pad]
  strings

private theorem ride_sum (y : Fin r → Mor E (Y ⊗ₒ E)) :
    ride e (∑ i, y i) = ∑ i, ride e (y i) := by
  simp only [ride, Mixer.last, RotorSet.carry, RotorSet.pad,
    sum_tMap, Mor.sum_seq, Mor.seq_sum]

theorem Dispatch.lift {m : Masks r E} {g : Mor E (bip Y Y ⊗ₒ E)}
    {y} (h : m.Dispatch g y) : (m.lift e).Dispatch (ride e g) (fun i => ride e (y i)) where
  base := by rw [ride_post, h.base]
  row := by rw [ride_post, h.row, ride_sum]; simp only [ride_mask]

end Masks

theorem Played.lift {x : Option (Fin r) → Spigot Y}
    {m : Masks r E} {g} (h : Played G x m g) {g' : Mor H (bip Y Y ⊗ₒ H)}
    (e : IsoA H (D ⊗ₒ E)) (d : G.rank D = 1)
    (a : Carries e.hom g' (Mixer.last g D)) : Played G x (m.lift e) g' := by
  have t : g' = Masks.ride e g :=
    (carries_inv a).unique e.inv_isIso (carries_carry _ e.symm)
  obtain ⟨y, yd, s⟩ := h
  rw [t]
  exact ⟨_, yd.lift e, fun i _ _ f =>
    (s i f).trans ((G.same_last _ d f).trans (G.same_carries e.symm (carries_carry ..) f))⟩

variable {α : Type} {T : α → N}
variable {n : Mixer (fun j => bip (T j) (T j))}

/-- Masks carried through other mixer components. -/
theorem Played.mixer {v : ∀ j, Spigot (bip (T j) (T j))} {j}
    {x : Option (Fin r) → Spigot (T j)}
    {m : Masks r (v j).carrier} (h : Played G x m (v j).val)
    (t : n.Runs G.rank v) :
    ∃ m', Played G x m' (n.send j) ∧
      ∀ i k, k ≠ j → Carries (m'.mask i) (n.send k) (n.send k) := by
  obtain ⟨B,e,a,b⟩ := t.split j
  have d := G.isRank.iso e.symm
  rw [G.isRank.tensor, t.single j, mul_one, t.one] at d
  refine ⟨_, h.lift e d a, fun i k ne => ?_⟩
  obtain ⟨w,k'⟩ := b k ne
  exact k'.seq (((carries_aid w).tensor (m.mask i)).seq (carries_inv k'))

end OAI.NumberTheory.Langlands.LatticeModifications.Strings
