module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.YearProbe
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.WarmReflect
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period

/-!
# Unary annual earnings transfer to joint fees

`Almanac.Trip`: an occurrence on ordinary marks and a unary Annual movement
earning on them. Delivers and Reports results by stencil tests shifted
along the movement. Also Warm for a Period calendar.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter PIT Supply Pillar
open scoped Ac Topology
open Slots Epic.Crate Register

variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p}
variable {X : Type*} {Y : Type*} {Z : Type*}
variable {U : UFrame I} {book : Books h.gears}

open Holders

variable {s : Station I} {A B H : I → Tokens} {m : I → Marker}
variable {σ : Type} {O : Orchard σ}

theorem smallFee_valid (z : O.Sound) (n : ¬ O.credit) {d : O.Fee}
    (hd : O.Valid d) : SmallFee d := by
  obtain ⟨b, _, k⟩ := z.bounded hd.mem
  exact ⟨hd.nonneg n, max 0 b, le_max_left .., fun _ => (k _).trans (le_max_right ..)⟩

namespace Period

theorem Good.warm [PeriodKit] {q : Period s h O} (g : q.Good)
    (deep : h.Deep s.U) : h.Warm q.annual q.panel where
  sound := g.sound
  valid := (PeriodKit.sound g).valid
  whole := (PeriodKit.sound g).whole
  deep := deep
  tau := by
    filter_upwards [g.sleeve] with i hi
    rw [translate, mul_one]
    exact hi.alpha
  frame _ _ := frames (g.sleeve.mono fun _ => Sleeve.valid) (q.booklet.pin_sal _ _ _)

end Period

theorem later_cat (z : Annual.Later s A H B m) :
    ∀ᶠ i in s.U.f, CatWords (A i) (H i) (B i) := by
  filter_upwards [z.1.disj, z.2] with _ d k using ⟨d, k.symm⟩

theorem later_slots (z : Annual.Later s A H B m) {S}
    (k : ∀ᶠ i in s.U.f, (H i).onSlots S = H i) :
    Annual.Later (s.onSlots S) (words A S) H (words B S) (markers m S) := by
  refine ⟨z.1.onSlots S, ?_⟩
  filter_upwards [z.2, k] with i eq hi
  rw [words, eq, Slots.union, hi, words]

namespace Almanac

variable {G : Type} [AddCommGroup G]

/-- Trip on ordinary words from west. No heat needed on east. -/
structure Trip (v : Almanac h book O.S Y Z) (s : Station I) (e : s.U.Epoch)
    (q : Annual (s.onSlots v.S) p O G)
    (A B : I → Tokens) (m : I → Marker) (x : Button M H) (d : O.Fee) : Prop where
  gross : v.Gross s e
  pair : h.Paired s v.S v.T
  src : ∃ a, OrdMark s a A m
  tgt : ∃ b, OrdMark s b B m
  later : Annual.Later s A H B m
  west : ∀ᶠ i in s.U.f, (H i).onSlots v.S = H i
  warm : h.Warm q (v.west.panel e)
  valid : O.Valid d
  earns : q.Earns x 0 d

namespace Trip

variable {v : Almanac h book O.S Y Z} {e : s.U.Epoch}
    {q : Annual (s.onSlots v.S) p O G} {x : Button M H} {d : O.Fee}
    (k : v.Trip s e q A B m x d)
include k

theorem small : SmallFee d :=
  smallFee_valid k.warm.sound k.warm.whole.debit k.valid

theorem passage :
    v.Passage e A B H (h.cash s m)
      (h.cash (s.onSlots v.S) (markers m v.S)) (h.cash (s.onSlots v.T) (markers m v.T)) := by
  obtain ⟨_, a⟩ := k.src
  obtain ⟨_, b⟩ := k.tgt
  exact k.gross.passage k.pair a b (later_cat k.later) k.west

theorem post : q.Post 0 (words A v.S) (markers m v.S) := by
  obtain ⟨_, a⟩ := k.src
  exact k.warm.post (a.onSlots k.pair.knobs _)

theorem post' : q.Post 0 (words B v.S) (markers m v.S) := by
  obtain ⟨_, b⟩ := k.tgt
  exact k.warm.post (b.onSlots k.pair.knobs _)

variable {a b : Z → ℝ} {J : Type*} {t : J → Stencil O.S Y}

theorem delivers (ha : SmallFee a) (hb : SmallFee b)
    (ht : ∀ j, (t j).Good) (hw : ∀ j, O.Valid (t j).west)
    (ent : EntailsFee s.U (v.joint.cost e A) a (v.demands t))
    (sam : SamplesFee s.U (v.joint.cost e B) (v.demands (fun j => (t j).shift d)) b) :
    h.Delivers (h.cash s m) A B (mover x) (v.joint.panel e a) (v.joint.panel e b) :=
  k.passage.delivers k.earns.rank (k.passage.src.joint.panel ha)
    (k.passage.tgt.joint.panel hb) ht k.small ent sam
    (fun j => k.warm.delivers k.earns k.post k.post' (later_slots k.later k.west)
      (hw j) ((hw j).add k.valid))

theorem reports (ha : SmallFee a) (hb : SmallFee b)
    (ht : ∀ j, (t j).Good) (hw : ∀ j, O.Valid (t j).west)
    (det : q.Detects x 0 d)
    (sam : SamplesFee s.U (v.joint.cost e A) (v.demands t) a)
    (ent : EntailsFee s.U (v.joint.cost e B) (b ⊔ d ∘ v.l)
      (v.demands (fun j => (t j).shift d))) :
    h.Reports (h.cash s m) A B (mover x) (v.joint.panel e a) (v.joint.panel e b) :=
  k.passage.reports k.earns.rank (k.passage.src.joint.panel ha)
    (k.passage.tgt.joint.panel hb) ht k.small sam ent
    (k.warm.base k.earns k.post k.post' (later_slots k.later k.west) k.valid)
    (fun j => k.warm.listens k.earns.rank det k.post k.post' (later_slots k.later k.west)
      (hw j) ((hw j).add k.valid))

end Trip
end Almanac

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
