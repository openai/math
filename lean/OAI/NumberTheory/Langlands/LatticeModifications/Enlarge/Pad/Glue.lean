module

public import OAI.NumberTheory.Langlands.Slots
import OAI.NumberTheory.Langlands.Tandem
import OAI.NumberTheory.Langlands.PackOn.Warp
import OAI.NumberTheory.Langlands.PackOn.Stitch

/-!
# Coherent isomorphism of split battery families

Two packs with chart families indexed by slots-charts, respecting splits
and empty chart.
Then any single-slot battery isomorphisms extend coherently, in the
sense of compatibility with battery joins. This does not require the
chart maps or the resulting battery isomorphisms to respect moves.

Method: lift packs to a tandem book, and use the join algebra of needles
there to fold over the slots. Fold argument adapts `PackOn.Warp`.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Pad

open scoped Ac
open Slots PackOn

variable {κ : Type}

-- Cf. PackOn.Warp for a related fold (there also respecting moves).
-- Here indices are slots rather than colors.
private structure Fold (A : (book κ).Chart → Type) where
  pair {i j k} (h : (book κ).Split i j k) : A i → A j → A k
  unit : A (book κ).empty
  left {i} (x : A i) : pair ((book κ).split_left i) unit x = x
  comm {i j k} (h : (book κ).Split i j k) (x y) : pair h x y = pair h.symm y x
  assoc {i j k ij jk m} (h : (book κ).Split i j ij) (g : (book κ).Split ij k m)
      (h' : (book κ).Split j k jk) (g' : (book κ).Split i jk m)
      (x y z) : pair g (pair h x y) z = pair g' x (pair h' y z)

namespace Fold

private theorem loc_single (s : Slot κ) :
    (book κ).loc (single s) = ({s} : Set (Slot κ)) := Finset.coe_singleton _

private theorem loc_inj : Function.Injective (book κ).loc := Finset.coe_injective

variable {A : (book κ).Chart → Type} (F : Fold A) (u : ∀ s, A (single s))

-- Products of the generators, in arbitrary order with one association.
private inductive Built : ∀ {i}, A i → Prop
  | empty : Built F.unit
  | cons {s i j} {x : A i} (h : (book κ).Split (single s) i j) (hx : Built x) :
      Built (F.pair h (u s) x)

private theorem build (i) : ∃ x : A i, F.Built u x := by
  classical
  change Finset (Slot κ) at i
  induction i using Finset.induction_on with
  | empty => exact ⟨_, .empty⟩
  | @insert s i hs ih =>
      have h : (book κ).Split (single s) i (insert s i : Finset _) := by
        change (store κ).Split ((book κ).loc (single s)) (↑i : Set (Slot κ))
          (↑(insert s i) : Set (Slot κ))
        rw [loc_single, Finset.coe_insert]
        exact ⟨Set.disjoint_singleton_left.mpr hs, Set.singleton_union⟩
      obtain ⟨x, hx⟩ := ih
      exact ⟨_, .cons h hx⟩

variable {F u} {i} {x : A i}

-- We can put any slot first, so the product is unique.
private theorem pluck (s) (hx : F.Built u x) :
    ∀ {k} (g : (book κ).Split (single s) k i), ∃ y, F.Built u y ∧ F.pair g (u s) y = x := by
  have hs : s ∈ (book κ).loc (single s) := by rw [loc_single]; exact rfl
  induction hx with
  | empty =>
      intro k g
      have : s ∈ (book κ).loc (book κ).empty := g.left_le hs
      rw [(book κ).loc_empty] at this
      exact False.elim this
  | @cons t i j x h hx ih =>
      intro k g
      have : s ∈ (book κ).loc j := g.left_le hs
      rw [← h.union, loc_single] at this
      rcases this with ht|hi
      · obtain rfl : s = t := Set.mem_singleton_iff.mp ht
        obtain rfl : i = k := loc_inj (h.symm.eq_diff.trans g.symm.eq_diff.symm)
        exact ⟨x, hx, rfl⟩
      · have le : (book κ).loc (single s) ≤ (book κ).loc i := by
          rw [loc_single]
          exact Set.singleton_subset_iff.mpr hi
        obtain ⟨a, ha⟩ := (book κ).exists_prefix le
        obtain ⟨z, hz, rfl⟩ := ih ha.symm
        obtain ⟨hd, hr⟩ := ha.symm.split_assoc h.symm
        have e : (book κ).Split a (single t) k :=
          ⟨hd.disjoint, hr.symm.eq_diff.trans g.symm.eq_diff.symm⟩
        refine ⟨_, .cons e.symm hz, ?_⟩
        rw [F.comm e.symm, ← F.assoc ha.symm h.symm e g, F.comm h.symm]

private theorem unique (hx : F.Built u x) : ∀ {y}, F.Built u y → x = y := by
  induction hx with
  | empty =>
      intro y hy
      cases hy with
      | empty => rfl
      | @cons s _ _ _ h =>
          have hs : s ∈ (book κ).loc (single s) := by rw [loc_single]; exact rfl
          have : s ∈ (book κ).loc (book κ).empty := h.left_le hs
          rw [(book κ).loc_empty] at this
          exact False.elim this
  | cons h _ ih =>
      intro y hy
      obtain ⟨z, hz, rfl⟩ := pluck _ hy h
      rw [ih hz]

private theorem merge {j} {y : A j} (hx : F.Built u x) (hy : F.Built u y) :
    ∀ {k} (g : (book κ).Split i j k), F.Built u (F.pair g x y) := by
  induction hx with
  | empty =>
      intro k g
      obtain rfl : j = k := loc_inj (by rw [← g.union, (book κ).loc_empty, bot_sup_eq])
      rwa [F.left]
  | @cons s i _ _ h _ ih =>
      intro k g
      obtain ⟨hd, hr⟩ := h.split_assoc g
      obtain ⟨a, ha⟩ := (book κ).exists_split hd.disjoint
      have e : (book κ).Split (single s) a k := by
        unfold ChartBook.Split
        rw [← ha.union]
        exact hr
      rw [F.assoc h g ha e]
      exact .cons e (ih ha)

variable (F u)

private theorem exists_fold :
    ∃ f : ∀ i, A i, (∀ s, f (single s) = u s) ∧
      ∀ {i j k} (h : (book κ).Split i j k), F.pair h (f i) (f j) = f k := by
  choose f hf using F.build u
  refine ⟨f, fun s => unique (hf _) ?_, fun h => unique (merge (hf _) (hf _) h) (hf _)⟩
  rw [← F.left (u s), F.comm]
  exact .cons _ .empty

end Fold

open ChartBook

variable {N : Ac.{0}} [Tensor N] {S T : Store} {B : ChartBook S} {C : ChartBook T}

private abbrev fst : (S.tandem T).Hom S :=
  ⟨Prod.fst, Prod.fst, rfl, fun _ _ => rfl, fun _ _ => rfl, fun h => h.1,
    rfl, fun _ _ => rfl, fun _ _ => rfl, fun h => (Store.tandem_agree.mp h).1⟩

private abbrev snd : (S.tandem T).Hom T :=
  ⟨Prod.snd, Prod.snd, rfl, fun _ _ => rfl, fun _ _ => rfl, fun h => h.2,
    rfl, fun _ _ => rfl, fun _ _ => rfl, fun h => (Store.tandem_agree.mp h).2⟩

private noncomputable abbrev firstPack (K : PackOn B N) : PackOn (B.tandem C) N :=
  K.before (ρ := fst) ⟨Prod.fst, fun _ => rfl⟩

private noncomputable abbrev secondPack (K : PackOn C N) : PackOn (B.tandem C) N :=
  K.before (ρ := snd) ⟨Prod.snd, fun _ => rfl⟩

-- If chosen empty chart isn't definitionally the canonical one, cast the hook.
private theorem hook' (K J : PackOn B N) (a : B.Chart) (h : a = B.empty) :
    ∃ u : K.Needle J a, ∀ i (g : B.Split a i i) x, stitch g u x = x := by
  subst a
  exact ⟨_, fun _ _ x => stitch_hook x⟩

/-- Glue single-slot battery isomorphisms. -/
public theorem glue (K : PackOn B N) (J : PackOn C N)
    (a : (book κ).Chart → B.Chart) (b : (book κ).Chart → C.Chart)
    (ha : a (book κ).empty = B.empty) (hb : b (book κ).empty = C.empty)
    (sa : ∀ {i j k}, (book κ).Split i j k → B.Split (a i) (a j) (a k))
    (sb : ∀ {i j k}, (book κ).Split i j k → C.Split (b i) (b j) (b k))
    (u : ∀ s, IsoA (K.bat (a (single s))) (J.bat (b (single s)))) :
    ∃ f : ∀ i, IsoA (K.bat (a i)) (J.bat (b i)), (∀ s, f (single s) = u s) ∧
      ∀ {i j k} (h : (book κ).Split i j k),
        (f i).hom ⊗ₐ (f j).hom ≫ₐ (J.join (sb h)).hom =
          (K.join (sa h)).hom ≫ₐ (f k).hom := by
  let p (i) : (B.tandem C).Chart := (a i, b i)
  have sp {i j k} (h : (book κ).Split i j k) :
      (B.tandem C).Split (p i) (p j) (p k) :=
    tandem_split.mpr ⟨sa h, sb h⟩
  obtain ⟨v, hv⟩ := hook' (firstPack K) (secondPack J) (p _)
    (show p (book κ).empty = _ from Prod.ext ha hb)
  let F : Fold (fun i => (firstPack K).Needle (secondPack J) (p i)) := {
    pair := fun h => stitch (sp h)
    unit := v
    left := fun x => hv _ _ x
    comm := fun h => stitch_comm (sp h)
    assoc := fun h g h' g' => stitch_assoc (sp h) (sp g) (sp h') (sp g')
  }
  obtain ⟨f, hs, hpair⟩ := F.exists_fold u
  refine ⟨f, hs, ?_⟩
  intro i j k h
  rw [← hpair h]
  exact (stitch_hom (sp h) (f i) (f j)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Pad
