module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pier
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Split

/-!
# Glide tracks

First step at syntactical supply/packet level, without any positivity
hypotheses, width bounds or slot assumptions. Connect two packet batches
at common marker, reserving fresh word pairs of opposite widths, before
the marker. Corridor nodes use the bridge or an endpoint width, and
inherit the **exact weight function (eventually)** of one endpoint.

For unmarked use a marker with empty word.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply

variable {I : Type} {M : Machine I}

namespace Tow

variable (U : UFrame I) (r : Region M)

/-- Indexed not bundled so the same track can be used with
extra metadata about endpoints (in addition to `P`). -/
inductive Track (P : Batch M.N → (I → Qty) → Prop) :
    Batch M.N → (I → Qty) → Batch M.N → (I → Qty) → Prop where
  | step {a x b y} (f : Tape M a b) :
      P a x → P b y → (∀ᶠ i in U.f, x i ≤ y i) →
      f.Uses U r → f.Glides U → Track P a x b y
  | symm {a x b y} : Track P a x b y → Track P b y a x
  | trans {a x b y c z} : Track P a x b y → Track P b y c z → Track P a x c z

/-- Bridge ammo of width `z`, fresh against `S`. Info on ammo stock,
eligibility etc., if needed, must be given separately. -/
def Bridge (K : I → Kit) (m : I → Marker) (z : I → Qty) (S E : I → Tokens) :=
  ∀ᶠ i in U.f, Disjoint (E i) (S i) ∧
      ((m i).word ⊆ S i → (K i).Before (E i) (m i).word) ∧
    ∃ A B : Tokens, A ∪ B = E i ∧ Disjoint A B ∧ A.width = z i ∧ B.width = -z i

def Rides (K : I → Kit) (m : I → Marker) (a : Batch M.N) (x : I → Qty) :=
  ∀ᶠ i in U.f, Decked M i (a i) (K i) (x i) (m i)

variable {U r}
variable {P Q : Batch M.N → (I → Qty) → Prop}
  {K : I → Kit} {m : I → Marker} {E : I → Tokens}
  {a b : Batch M.N} {x y z : I → Qty}

/-- Condition `P` holds if the node came from a given endpoint
(same weight, inventory subset, width endpoint or bridge). -/
def Stable (U : UFrame I) (K : I → Kit) (m : I → Marker) (z : I → Qty) (E : I → Tokens)
    (P : Batch M.N → (I → Qty) → Prop) (a : Batch M.N) (x : I → Qty) :=
  ∀ c w, w = x ∨ w = z → Rides U K m c w →
    weight M c =ᶠ[U.f] weight M a →
    (∀ᶠ i in U.f, c.use i ⊆ a.use i ∪ E i) →
    P c w

theorem Stable.self (h : Stable U K m z E P a x) (ha : Rides U K m a x) : P a x :=
  h a x (.inl rfl) ha (.refl ..) (Eventually.of_forall fun _ => Finset.subset_union_left)

private theorem side (wealth : ∀ᶠ i in U.f, Spigot.Supply (M.bench i).rank)
    (hr : BankZone U r) (ha : Rides U K m a x) {A : I → Tokens}
    (ammo : ∀ᶠ i in U.f, Disjoint (E i) (a.use i) ∧
      ((m i).word ⊆ a.use i → (K i).Before (E i) (m i).word) ∧
      ∃ B, A i ∪ B = E i ∧ Disjoint (A i) B ∧ (A i).width = z i ∧ B.width = -z i)
    (le : ∀ᶠ i in U.f, z i ≤ x i) (h : Stable U K m z E P a x) :
    ∃ c, P c z ∧ Track U r P a x c z ∧
      ∀ᶠ i in U.f, ∀ j, ((c i).term j).g = deg (A i ∪ (m i).word) := by
  let ok (i) (d : Pier M i (a i)) :=
    Underlay (a i) d.high (E i) (K i) (m i) (x i) ∧
    Underlay (a i) d.back (E i) (K i) (m i) (z i) ∧
    (Gild M i d.rise ∧ Hands M i (r i) d.rise) ∧
    (Gild M i d.descend ∧ Hands M i (r i) d.descend) ∧
    ∀ j, (d.back.term j).g = deg (A i ∪ (m i).word)
  let : ∀ i, Nonempty (Pier M i (a i)) := fun i => ⟨⟨a i, a i, 0, 0⟩⟩
  let d i := Classical.epsilon (ok i)
  have t : ∀ᶠ i in U.f, ok i (d i) := by
    filter_upwards [ha, hr, ammo, wealth] with i ride bank slot sp
    apply Classical.epsilon_spec
    obtain ⟨fresh,bef,B,e,dis,w,v⟩ := slot
    dsimp only [ok]
    rw [← e] at fresh bef ⊢
    exact pier sp bank ride w v dis fresh
      (fun j => bef ((ride j).2.1.subset.trans (term_fuel _ j)))
  have p := h (fun i => (d i).high) x (.inl rfl)
    (t.mono fun _ g => g.1.1) (t.mono fun _ g => g.1.2.1) (t.mono fun _ g => g.1.2.2)
  have q := h (fun i => (d i).back) z (.inr rfl)
    (t.mono fun _ g => g.2.1.1) (t.mono fun _ g => g.2.1.2.1) (t.mono fun _ g => g.2.1.2.2)
  refine ⟨_,q,?_,t.mono fun _ g => g.2.2.2.2⟩
  exact .trans
    (.step (fun i => (d i).rise) (h.self ha) p (Eventually.of_forall fun _ => le_rfl)
      (t.mono fun _ g => g.2.2.1.2) (t.mono fun _ g => .inl g.2.2.1.1))
    (.symm (.step (fun i => (d i).descend) q p le
      (t.mono fun _ g => g.2.2.2.1.2) (t.mono fun _ g => .inl g.2.2.2.1.1)))

theorem Bridge.mono {S T} (h : Bridge U K m z S E) (t : ∀ᶠ i in U.f, T i ⊆ S i) :
    Bridge U K m z T E :=
  (h.and t).mono (fun _ k => ⟨k.1.1.mono_right k.2,
    (fun s => k.1.2.1 (s.trans k.2)),k.1.2.2⟩)

theorem Bridge.tow (h : Bridge U K m z (fun i => a.use i ∪ b.use i) E)
    (wealth : ∀ᶠ i in U.f, Spigot.Supply (M.bench i).rank)
    (hr : BankZone U r)
    (ha : Rides U K m a x) (hb : Rides U K m b y)
    (hx : ∀ᶠ i in U.f, z i ≤ x i) (hy : ∀ᶠ i in U.f, z i ≤ y i)
    (pa : Stable U K m z E P a x) (pb : Stable U K m z E P b y) :
    Track U r P a x b y := by
  let A i := Classical.epsilon (fun w : Tokens =>
    ∃ B, w ∪ B = E i ∧ Disjoint w B ∧ w.width = z i ∧ B.width = -z i)
  obtain ⟨c,pc,g,cg⟩ := side wealth hr ha (A := A)
    (Eventually.mono h fun _ q =>
      ⟨q.1.mono_right Finset.subset_union_left,
       (fun s => q.2.1 (s.trans Finset.subset_union_left)), Classical.epsilon_spec q.2.2⟩)
    hx pa
  obtain ⟨d,pd,t,dg⟩ := side wealth hr hb (A := A)
    (Eventually.mono h fun _ q =>
      ⟨q.1.mono_right Finset.subset_union_right,
       (fun s => q.2.1 (s.trans Finset.subset_union_right)), Classical.epsilon_spec q.2.2⟩)
    hy pb
  let f : Tape M c d := fun i => Classical.epsilon fun f => HalfIso M i f ∧ Hands M i (r i) f
  have hf : ∀ᶠ i in U.f, HalfIso M i (f.val i) ∧ Hands M i (r i) (f.val i) := by
    filter_upwards [cg,dg,hr] with i hc hd bank
    exact Classical.epsilon_spec (Straight.compare bank hc hd)
  exact g.trans (.trans (.step f pc pd (Eventually.of_forall fun _ => le_rfl)
    (hf.mono fun _ q => q.2) (hf.mono fun _ q => .inr q.1)) t.symm)

theorem Track.mono (g : Track U r P a x b y) (h : ∀ a x, P a x → Q a x) :
    Track U r Q a x b y := by
  induction g with
  | step f p q u s t => exact .step f (h _ _ p) (h _ _ q) u s t
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j

end Tow

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
