module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Pad.Basic
public import OAI.NumberTheory.Langlands.Slots
public import Mathlib.Data.Finset.Lattice.Fold

import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Pad.Glue
import OAI.NumberTheory.Langlands.Slots.SlotsPack
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Placing individual slots

Given arbitrary placements of the slots of the small store as factors at
disjoint charts, glue them coherently on all charts of the small store.
Trick: pack the ancillas in an auxiliary store so the battery joining
operations on both sides are already those of packs. Then use Glue.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Pad

open scoped Ac
open Slots PackOn

variable {κ : Type} {T : Store.{0}} {C : ChartBook T}

private theorem override {α β : Type} {P : β → Type} {f : α → β}
    (hf : Function.Injective f) (q : (b : β) → P b → Prop)
    (h : ∀ b, ∃ x, q b x) (d : ∀ a, P (f a)) (hd : ∀ a, q _ (d a)) :
    ∃ g : ∀ b, P b, (∀ b, q b (g b)) ∧ (∀ a, g (f a) = d a) := by
  have k (b) : ∃ x, q b x ∧ ∀ a (e : f a = b), x = (e ▸ d a) := by
    by_cases p : ∃ a, f a = b
    · obtain ⟨a, rfl⟩ := p
      exact ⟨d a, hd a, fun a' e => by obtain rfl := hf e; rfl⟩
    obtain ⟨x, hx⟩ := h b
    exact ⟨x, hx, fun a e => (p ⟨a, e⟩).elim⟩
  choose g hg eq using k
  exact ⟨g, hg, fun a => eq _ a rfl⟩

private theorem inj_single : Function.Injective (single (κ := κ)) :=
  fun _ _ h => Finset.singleton_inj.mp h

private theorem charts (c : Slot κ → C.Chart)
    (h : Pairwise (fun s t => Disjoint (C.loc (c s)) (C.loc (c t)))) :
    ∃ b : (book κ).Chart → C.Chart, b (book κ).empty = C.empty ∧
      (∀ {i j k}, (book κ).Split i j k → C.Split (b i) (b j) (b k)) ∧
      (fun s => b (single s)) = c ∧
      ∀ i : Finset (Slot κ), C.loc (b i) = i.sup (fun s => C.loc (c s)) := by
  classical
  let q (i : Finset (Slot κ)) (x : C.Chart) :=
    C.loc x = i.sup (fun s => C.loc (c s)) ∧ (i = ∅ → x = C.empty)
  have aux (i : Finset (Slot κ)) : ∃ x, q i x := by
    induction i using Finset.induction_on with
    | empty => exact ⟨C.empty, C.loc_empty.trans Finset.sup_empty.symm, fun _ => rfl⟩
    | @insert s i _ ih =>
        obtain ⟨x, hx, -⟩ := ih
        obtain ⟨y, hy⟩ := C.exists_loc ((C.tiny (c s)).sup (C.tiny x))
        rw [hx] at hy
        exact ⟨y, (by rw [Finset.sup_insert]; exact hy), fun e => (Finset.insert_ne_empty s i e).elim⟩
  obtain ⟨b, hb, h1⟩ := override (P := fun _ => C.Chart) inj_single q aux c
    (fun s => ⟨(by symm; exact Finset.sup_singleton ..), fun e => (Finset.singleton_ne_empty s e).elim⟩)
  have loc := fun i => (hb i).1
  refine ⟨b, (hb _).2 rfl, ?_, funext h1, loc⟩
  intro i j k hs
  change Finset (Slot κ) at i j k
  unfold ChartBook.Split
  rw [loc, loc, loc]
  obtain rfl : i ∪ j = k := Finset.coe_injective ((Finset.coe_union ..).trans hs.union)
  exact ⟨Finset.disjoint_sup_left.mpr (fun s hi =>
    Finset.disjoint_sup_right.mpr fun t hj => h (fun e => by
      subst t
      exact Set.disjoint_left.mp hs.disjoint hi hj)),
    Finset.sup_union.symm⟩

variable {N : Ac.{0}} [Tensor N]
  {K : PackOn (book κ) N} {J : PackOn C N}

@[expose] public section

/-- Assignment on slots. -/
structure Plan (K : PackOn (book κ) N) (J : PackOn C N) where
  chart : Slot κ → C.Chart
  factor : ∀ s, Factor (K.bat (single s)) (J.bat (chart s))

def Plan.DisjointSlots (p : Plan K J) : Prop :=
  Pairwise (fun s t => Disjoint (C.loc (p.chart s)) (C.loc (p.chart t)))

def SplitPlacement.plan (d : SplitPlacement K J) : Plan K J where
  chart s := d.chart (single s)
  factor s := d.factor (single s)

end

-- We can change ancillas up to isomorphism; in particular we can prescribe
-- the ancillas at single slots exactly rather than using the copies in a pack.
private theorem replace_slot (d : SplitPlacement K J)
    (f : ∀ s, Factor (K.bat (single s)) (J.bat (d.chart (single s))))
    (hf : ∀ s, (d.factor (single s)).Agree (f s)) :
    ∃ d' : SplitPlacement K J, d'.chart = d.chart ∧ d'.plan = ⟨fun s => d.chart (single s), f⟩ := by
  let q (i) := (d.factor i).Agree
  have ex (i) : ∃ a, q i a := ⟨d.factor i, .refl _, by strings⟩
  obtain ⟨b, hb, h1⟩ := override inj_single q ex f hf
  refine ⟨⟨d.chart, b, d.split, ?_⟩, rfl,
    congrArg (Plan.mk (fun s => d.chart (single s))) (funext h1)⟩
  intro i j k h
  obtain ⟨e, he⟩ := d.join h
  obtain ⟨r, hr⟩ := hb i
  obtain ⟨s, hs⟩ := hb j
  obtain ⟨t, ht⟩ := hb k
  let u := (r.tensor s).symm.trans (e.trans t)
  have hu : r.hom ⊗ₐ s.hom ≫ₐ u.hom = e.hom ≫ₐ t.hom := (r.tensor s).hom_inv_seq _
  refine ⟨u, ?_⟩
  apply ((r.tensor (.refl _)).tensor (s.tensor (.refl _))).hom_isIso.cancel_left.mp
  trans (d.factor i).iso.hom ⊗ₐ (d.factor j).iso.hom ≫ₐ (J.join (d.split h)).hom
  · rw [hr, hs]
    strings
  rw [he, ht]
  trans (loft ..).hom ≫ₐ (e.hom ≫ₐ t.hom) ⊗ₐ (K.join h).hom ≫ₐ (b k).iso.hom
  · strings
  rw [← hu]
  unfold loft
  strings

/-- Choose auxiliary slots with given ancillas as batteries (up to iso). -/
private theorem auxiliary (anc : Slot κ → N) :
    ∃ (L : PackOn (book (Slot κ)) N) (a : (book κ).Chart → (book (Slot κ)).Chart),
      a (book κ).empty = (book (Slot κ)).empty ∧
      (∀ {i j k}, (book κ).Split i j k → (book (Slot κ)).Split (a i) (a j) (a k)) ∧
      ∀ s, Nonempty (IsoA (L.bat (a (single s))) (anc s)) := by
  have := Slots.kit.{0,0}
  obtain ⟨L, hL⟩ := Slots.Kit.exists_pack anc
  obtain ⟨a, ha, sa, h1, -⟩ := charts (C := book (Slot κ)) (fun s => single (s, 0)) (by
    intro s t h
    change Disjoint (↑({(s,0)} : Finset (Slot (Slot κ))) : Set (Slot (Slot κ)))
      (↑({(t,0)} : Finset (Slot (Slot κ))) : Set (Slot (Slot κ)))
    rw [Finset.coe_singleton, Finset.coe_singleton]
    exact Set.disjoint_singleton.mpr (fun e => h (congrArg Prod.fst e)))
  refine ⟨L, a, ha, sa, fun s => ?_⟩
  rw [show a (single s) = single (s, 0) from congrFun h1 s]
  exact hL _

/-- Realize disjoint slot placements, literally at single slots; the support
of a chart is mapped to the union of the placements of its slots. -/
public theorem Plan.place (p : Plan K J) (h : p.DisjointSlots) :
    ∃ d : SplitPlacement K J, d.plan = p ∧
      ∀ i : Finset (Slot κ), C.loc (d.chart i) = i.sup (fun s => C.loc (p.chart s)) := by
  obtain ⟨c, f⟩ := p
  obtain ⟨b, hb, sb, rfl, loc⟩ := charts c h
  obtain ⟨L, a, ha, sa, slots⟩ := auxiliary (fun s => (f s).anc)
  let r := fun s => (slots s).some
  obtain ⟨g, h1, join⟩ := glue (L.tandem K) J (fun i => (a i, i)) b
    (Prod.ext ha rfl) hb (fun s => ChartBook.tandem_split.mpr ⟨sa s, s⟩) sb
    (fun s => ((r s).tensor (.refl _)).trans (f s).iso)
  let d : SplitPlacement K J := {
    chart := b
    factor := fun i => ⟨L.bat (a i), g i⟩
    split := sb
    join := fun s => ⟨L.join (sa s), join s⟩
  }
  obtain ⟨d', hb', hplan⟩ := replace_slot d f (fun s => ⟨r s, congrArg IsoA.hom (h1 s)⟩)
  exact ⟨d', hplan, fun i => by rw [hb']; exact loc i⟩

@[expose] public def Plan.Into (p : Plan K J) (r : Set (Slot κ)) (t : T.Region) : Prop :=
  ∀ s ∈ r, C.loc (p.chart s) ≤ t

/-- Place the slots; region criterion holds whenever it does on singletons. -/
public theorem Plan.place_into (p : Plan K J) (h : p.DisjointSlots) :
    ∃ d : SplitPlacement K J, d.plan = p ∧
      ∀ r t, p.Into r t → d.placement.Into r t := by
  obtain ⟨d, hd, hl⟩ := p.place h
  refine ⟨d, hd, ?_⟩
  intro _ _ e i hi
  exact (hl i).trans_le (Finset.sup_le fun s hs => e s (hi hs))

/-! ## If only the placements in one bank are given -/

variable (K J)

/-- A placement of slot `x`. -/
public abbrev Choice (x : Slot κ) :=
  Σ i : C.Chart, Factor (K.bat (single x)) (J.bat i)

variable {K J}

public abbrev Plan.choice (p : Plan K J) (x) : Choice K J x :=
  ⟨p.chart x, p.factor x⟩

variable {s : Set (Slot κ)} {t : T.Region} (hs : (store κ).Bank s) (ht : T.Bank t)
  (a : ∀ x : s, Choice K J x.1)
  (ha : Pairwise (fun x y => Disjoint (C.loc (a x).1) (C.loc (a y).1)))

include hs ht a ha

/-- Given disjoint slot placements on a bank `s`, by renaming
we can place the whole store into any target bank `t`. -/
private theorem plan_copy :
    ∃ p : Plan K J, p.DisjointSlots ∧ ∀ x, C.loc (p.chart x) ≤ t := by
  obtain ⟨m, hm⟩ := hs
  obtain ⟨n, hn⟩ := ht
  change Slots.Move κ at m
  let f (x : Slot κ) : s := ⟨m x, hm ⟨x, Set.mem_univ _, rfl⟩⟩
  have sends (x) : (book κ).Sends m (single x) (single (f x).1) := by
    change m '' (↑({x} : Finset _) : Set (Slot κ)) = ↑({m x} : Finset _)
    rw [Finset.coe_singleton, Set.image_singleton, Finset.coe_singleton]
  choose c hc using fun x => C.exists_sends n (a (f x)).1
  refine ⟨⟨c, fun x =>
    let b := (a (f x)).2
    ⟨b.anc, ((IsoA.refl _).tensor (K.ren (sends x))).trans (b.iso.trans (J.ren (hc x)))⟩⟩,
    ?_, fun x => (hc x).symm.trans_le ((T.act_le ..).trans hn)⟩
  intro x y h
  change Disjoint (C.loc (c x)) (C.loc (c y))
  rw [← hc x, ← hc y]
  exact T.act_disjoint n (ha (fun e => h (m.injective (congrArg Subtype.val e))))

/-- Extend a disjoint slot assignment on a bank `s`, placing
all remaining slots in a target bank `t` disjoint from that assignment. -/
public theorem plan_from_bank (h : ∀ x, C.loc (a x).1 ≤ tᶜ) :
    ∃ p : Plan K J, p.DisjointSlots ∧ p.Into s tᶜ ∧ p.Into sᶜ t ∧
      ∀ x : s, p.choice x.1 = a x := by
  classical
  obtain ⟨p, hp, into⟩ := plan_copy hs ht a ha
  let d (x) := if hx : x ∈ s then a ⟨x,hx⟩ else p.choice x
  refine ⟨⟨fun x => (d x).1, fun x => (d x).2⟩, ?_, ?_, ?_, fun x => dite_eq_left x.2⟩
  · intro x y hne
    change Disjoint (C.loc (d x).1) (C.loc (d y).1)
    unfold d
    split_ifs
    · exact ha (fun e => hne (congrArg Subtype.val e))
    · exact disjoint_compl_left.mono (h _) (into _)
    · exact disjoint_compl_right.mono (into _) (h _)
    · exact hp hne
  · intro x hx
    change C.loc (d x).1 ≤ _
    rw [show d x = a ⟨x,hx⟩ from dite_eq_left hx]
    exact h _
  · intro x hx
    change C.loc (d x).1 ≤ _
    rw [show d x = p.choice x from dite_eq_right hx]
    exact into _

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Pad
