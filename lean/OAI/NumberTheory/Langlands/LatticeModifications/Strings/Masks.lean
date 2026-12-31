module

public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Make
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts

/-!
# Masks and side circuits

For corner challengers in the proof of Oven.
We needn't transport entire packets with channels in such challenges;
the true arrow dispatches to a row through masks.
A circuit realizes duo packing as a transform of the input spigot,
with a side battery, preserving price dominance.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Strings

open Palet
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable {E D V X Y Z : N} {r : ℕ+}

/-- A family of masks, detecting all channels jointly. -/
structure Masks {N : Ac.{0}} (r : ℕ+) (E : N) where
  mask : Fin r → Mor E E
  detect : ∃ a : Fin r → Mor E E, ∑ i, mask i ≫ₐ a i = aid E

def Masks.map {K : Ac.{0}} (m : Masks r E) (F : AF N K) : Masks r (F E) where
  mask i := F.map (m.mask i)
  detect := by
    obtain ⟨a,e⟩ := m.detect
    exact ⟨fun i => F.map (a i), by simpa using congrArg F.map e⟩

def Masks.wl (m : Masks r D) (E : N) : Masks r (E ⊗ₒ D) := m.map (tLeft E)

/-- Dispatch formula. False packed arrow = base; true = sum of choices
operating after the input passes through the corresponding mask. -/
structure Masks.Dispatch (m : Masks r E) (g : Mor E (bip Y Y ⊗ₒ E))
    (x : Option (Fin r) → Mor E (Y ⊗ₒ E)) : Prop where
  base : g ≫ₐ bip.fst ▷ₐ E = x none
  row : g ≫ₐ bip.snd ▷ₐ E = ∑ i, m.mask i ≫ₐ x (some i)

def Channels.masks (c : Channels r D E) : Masks r E where
  mask i := c.proj i ≫ₐ c.inl 0
  detect := by
    refine ⟨fun i => c.proj 0 ≫ₐ c.inl i, ?_⟩
    simp [raₐ% (show c.inl 0 ≫ₐ c.proj 0 = aid _ from (c.inl_proj ..).trans (ite_eq_left rfl)),
      c.total]

namespace Side

open CategoryTheory.Langlands

open RotorSet (pad)

def send (f : Mor (V ⊗ₒ D) (Y ⊗ₒ D)) (v : Spigot V) :
    Mor (v.carrier ⊗ₒ D) (Y ⊗ₒ (v.carrier ⊗ₒ D)) := (tBraid ..).hom ≫ₐ
    plug v.val ((tBraid ..).hom ≫ₐ f) ≫ₐ (tAssoc ..).hom ≫ₐ Y ◁ₐ (tBraid ..).hom

def route (f : Mor (V ⊗ₒ D) (Y ⊗ₒ D)) (v : Spigot V) : Spigot Y := ⟨_, send f v⟩

theorem fee_route (G : Palet N C)
    (f : Mor (V ⊗ₒ D) (Y ⊗ₒ D)) (v : Spigot V)
    (A : G.Cut X) (g : Mor (X ⊗ₒ Y) Z) (B : G.Cut Z) :
    G.fee (route f v) A g B =
    G.fee v (G.wr A D) ((tAssoc ..).hom ≫ₐ plug ((tBraid ..).hom ≫ₐ f) g) (G.wr B D) := by
  symm
  have i := (tBraid D v.carrier).hom_isIso
  apply ((G.assoc_wr_wr A D v.carrier).seq (G.wl_wr A i)).cost
    ((G.assoc_wr_wr B ..).seq (G.wl_wr B i))
  simp only [route, send, plug]
  strings

theorem beats_route {G : Palet N C} {v w : Spigot V} (h : G.Beats v w)
    (d : G.rank D = 1) (f : Mor (V ⊗ₒ D) (Y ⊗ₒ D)) :
    G.Beats (route f v) (route f w) where
  rank := by simp [route, G.isRank.tensor, h.rank, d]
  rank' := by simp [route, G.isRank.tensor, h.rank', d]
  le A g B := by rw [fee_route, fee_route]; exact h.le ..

theorem route_post (f : Mor (V ⊗ₒ D) (Y ⊗ₒ D)) (v : Spigot V) (g : Mor Y Z) :
    send f v ≫ₐ g ▷ₐ _ = send (f ≫ₐ g ▷ₐ _) v := by
  simp only [send, plug]
  strings

theorem route_tensor (f : Mor V Y) (g : Mor D D) (v : Spigot V) :
    send (f ⊗ₐ g) v =
      v.carrier ◁ₐ g ≫ₐ pad (v.val ≫ₐ f ▷ₐ _) D := by
  simp only [send, plug, pad]
  strings

theorem route_sum (f : Fin r → Mor (V ⊗ₒ D) (Y ⊗ₒ D)) (v : Spigot V) :
    send (∑ i, f i) v = ∑ i, send (f i) v := by
  simp only [send, plug, Mor.seq_sum, Mor.sum_seq, sum_tMap]

variable (m : Masks r D) (read : Option (Fin r) → Mor V Y)

def load : Mor (V ⊗ₒ D) (bip Y Y ⊗ₒ D) :=
  read none ▷ₐ _ ≫ₐ bip.inl ▷ₐ _ +
  (∑ i, read (some i) ⊗ₐ m.mask i) ≫ₐ bip.inr ▷ₐ _

theorem load_fst : load m read ≫ₐ bip.fst ▷ₐ D = read none ▷ₐ D := by
  simp [load, Mor.add_seq, ← wr_seq]

theorem load_snd : load m read ≫ₐ bip.snd ▷ₐ D = ∑ i, read (some i) ⊗ₐ m.mask i := by
  simp [load, Mor.add_seq, ← wr_seq]

theorem dispatch (v : Spigot V) :
    (m.wl v.carrier).Dispatch
      (send (load m read) v) (fun i => pad (v.val ≫ₐ read i ▷ₐ _) D) where
  base := by rw [route_post, load_fst, route_tensor, tMap_aid, Mor.aid_seq]
  row := by
    rw [route_post, load_snd, route_sum]
    exact Finset.sum_congr rfl (fun _ _ => route_tensor ..)

end Side

namespace Channels

def wl (c : Channels r D E) (V : N) : Channels r (V ⊗ₒ D) (V ⊗ₒ E) :=
  c.map (tLeft V)

theorem inl_pad (c : Channels r D E) (i)
    (u : Mor V (Y ⊗ₒ V)) :
    (c.wl V).inl i ≫ₐ RotorSet.pad u E = RotorSet.pad u D ≫ₐ Y ◁ₐ (c.wl V).inl i := by
  change V ◁ₐ c.inl i ≫ₐ _ = _ ≫ₐ Y ◁ₐ (V ◁ₐ c.inl i)
  unfold RotorSet.pad
  strings

theorem mask_wl (c : Channels r D E) (V : N) (i) :
    (c.masks.wl V).mask i = (c.wl V).proj i ≫ₐ (c.wl V).inl 0 :=
  wl_seq ..

theorem dispatch_code (c : Channels r D E) {x : Option (Fin r) → Mor V (Y ⊗ₒ V)}
    {g : Mor (V ⊗ₒ E) (bip Y Y ⊗ₒ (V ⊗ₒ E))}
    (h : (c.masks.wl V).Dispatch g (fun i => RotorSet.pad (x i) E)) :
    (c.wl V).Code (g ≫ₐ bip.fst ▷ₐ _) (g ≫ₐ bip.snd ▷ₐ _) (fun i => RotorSet.pad (x i) D) where
  base i := by rw [h.base, inl_pad]
  row i := by
    rw [h.row, Mor.seq_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [mask_wl, Mor.seq_assoc, raₐ% inl_proj, ite_eq_left rfl, Mor.aid_seq, inl_pad]
    intro j _ n
    rw [mask_wl, Mor.seq_assoc, raₐ% inl_proj, ite_eq_right (Ne.symm n), Mor.zero_seq]

end Channels

/-- Packing as a side circuit (then unique up to carrying). -/
theorem Packet.shows_route (p : Packet r Y) (c : Channels r p.ribbon D) :
    p.Shows (Side.route (Side.load c.masks p.read) p.spout) (c.wl _) :=
  c.dispatch_code (Side.dispatch ..)

open RotorSet (Carries)

/-! ### Uniqueness -/

namespace Channels

variable (c : Channels r X D) (d : Channels r X E)

def matchIso : IsoA D E :=
  ⟨c.desc d.inl, d.desc c.inl,
    c.ext_out (fun _ => by rw [← Mor.seq_assoc, inl_desc, inl_desc, Mor.seq_aid]),
    d.ext_out (fun _ => by rw [← Mor.seq_assoc, inl_desc, inl_desc, Mor.seq_aid])⟩

omit [Tensor N] in
theorem inl_match (i) : c.inl i ≫ₐ (c.matchIso d).hom = d.inl i :=
  inl_desc ..

private theorem test_match {i j : Fin r} {x : Mor X (Y ⊗ₒ X)}
    {f : Mor D (Z ⊗ₒ D)} {g : Mor E (Z ⊗ₒ E)} {q : Mor Z Y}
    (u : c.inl i ≫ₐ f ≫ₐ q ▷ₐ _ = x ≫ₐ Y ◁ₐ c.inl j)
    (v : d.inl i ≫ₐ g ≫ₐ q ▷ₐ _ = x ≫ₐ Y ◁ₐ d.inl j) :
    (c.inl i ≫ₐ (c.matchIso d).hom ≫ₐ g) ≫ₐ q ▷ₐ _ =
      (c.inl i ≫ₐ f ≫ₐ Z ◁ₐ (c.matchIso d).hom) ≫ₐ q ▷ₐ _ := by
  simp only [Mor.seq_assoc]
  rw [raₐ% inl_match, v, wl_seq_wr, ← wr_seq_wl q, raₐ% u, ← wl_seq, inl_match]

private theorem joint {a b : Mor X (bip Y Y ⊗ₒ E)}
    (u : a ≫ₐ bip.fst ▷ₐ E = b ≫ₐ bip.fst ▷ₐ E)
    (v : a ≫ₐ bip.snd ▷ₐ E = b ≫ₐ bip.snd ▷ₐ E) : a = b := by
  apply ((tRight E).bipIso Y Y).hom_isIso.cancel_right.mp
  apply bip.ext_in
  · simp; exact u
  · simp; exact v

theorem carries_match {x : Option (Fin r) → Mor X (Y ⊗ₒ X)}
    {f : Mor D (bip Y Y ⊗ₒ D)} {g : Mor E (bip Y Y ⊗ₒ E)}
    (s : c.Code (f ≫ₐ bip.fst ▷ₐ _) (f ≫ₐ bip.snd ▷ₐ _) x)
    (t : d.Code (g ≫ₐ bip.fst ▷ₐ _) (g ≫ₐ bip.snd ▷ₐ _) x) :
    Carries (c.matchIso d).hom f g :=
  c.ext_out (fun i => joint (c.test_match d (s.base i) (t.base i))
    (c.test_match d (s.row i) (t.row i)))

end Channels

theorem Packet.Shows.unique {p : Packet r Y}
    {z z' : Spigot (bip Y Y)} {c c'}
    (s : p.Shows z c) (t : p.Shows z' c') :
    Carries (c.matchIso c').hom z.val z'.val :=
  c.carries_match c' s t

end OAI.NumberTheory.Langlands.LatticeModifications.Strings
