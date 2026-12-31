module

public import OAI.NumberTheory.Langlands.PPDefs
import OAI.Logic.Langlands.Stage.StageRealize
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.CutsModel

/-!
# Equational criterion for predicate systems

An abstract lattice-and-image system is representable iff it satisfies
the laws below. They are equational (the Galois connection can be
expressed as two unconditional inclusions). See `RawPP.Valid` for the
general criterion by term identities.

We use stages as in P1 and P7: an abstract predicate itself gives
a stage with a generic element. One can refine the stage via surjections
to acquire witnesses.
-/

namespace OAI.NumberTheory.Langlands.RawPP

open scoped Ac
open bip

universe u

variable {C : Ac.{u}} {X Y Z : C}

public structure Laws (S : RawPP C) : Prop where
  adj {X Y : C} (f : Mor X Y) (p q) : S.map f p ≤ q ↔ p ≤ S.pre f q
  id {X : C} (p : S.pred X) : S.map (aid X) p = p
  seq {X Y Z : C} (f : Mor X Y) (g : Mor Y Z) (p) :
    S.map (f ≫ₐ g) p = S.map g (S.map f p)
  zero {X Y : C} (p) : S.map (0 : Mor X Y) p = ⊥
  sub {X Y : C} (f g : Mor X Y) (p) :
    S.map (f - g) p ≤ S.map f p ⊔ S.map g p
  lift {X Y Z : C} (a : Mor X Z) (f : Mor Y Z) (p q) :
    p ⊓ S.pre a (S.map f q) ≤
      S.map fst (S.pre fst p ⊓ S.pre snd q ⊓ S.pre (snd ≫ₐ f - fst ≫ₐ a) ⊥)

public theorem _root_.OAI.NumberTheory.Langlands.PP.laws (S : PP C) : S.Laws where
  adj := fun f p q => S.gc f p q
  id := S.map_aid
  seq := S.map_seq
  zero := S.map_zero
  sub f g p := by simpa [sub_eq_add_neg] using S.map_add_le f (-g) p
  lift a f p q := by
    simp only [pp_chase, sub_eq_zero]
    rintro x ⟨hx,y,hy,e⟩
    exact ⟨x,y,⟨⟨hx,hy⟩,e⟩,rfl⟩

public theorem Sound.laws {S : RawPP C} (hs : S.Sound) : S.Laws :=
  PP.laws ⟨S,hs⟩

namespace Laws

open Logic.Langlands

variable {S : RawPP C} (L : S.Laws)

def sends (p : S.pred X) (q : S.pred Y) : AddSubgroup (Mor X Y) :=
  AddSubgroup.ofSub {f | S.map f p ≤ q}
    ⟨0, show S.map 0 p ≤ q from (L.zero _).trans_le bot_le⟩
    (fun a ha b hb => by rw [← sub_eq_add_neg]; exact (L.sub a b p).trans (sup_le ha hb))

abbrev stage : Stage C where
  I := Σ X, S.pred X
  obj i := i.1
  nul i X := L.sends i.2 (⊥ : S.pred X)
  nul_seq {i _ _ a} f h := by
    change S.map (a ≫ₐ f) i.2 ≤ ⊥
    rw [L.seq, L.adj]
    exact le_trans h bot_le
  refines j i e := S.map e j.2 = i.2
  nul_refines {j i _} h {_} a := by
    change S.map (_ ≫ₐ a) j.2 ≤ ⊥ ↔ S.map a i.2 ≤ ⊥
    rw [L.seq, h]

def test (q : S.pred Y) : L.stage.Pred Y where
  sub i := L.sends i.2 q
  nul_le _ _ h := le_trans h bot_le
  refines {j i _} h a := by
    change S.map _ j.2 = i.2 at h
    change S.map (_ ≫ₐ a) j.2 ≤ q ↔ S.map a i.2 ≤ q
    rw [L.seq, h]

variable (M : L.stage.Model)

def eval (p : S.pred X) : AddSubgroup (M.El X) := M.pred (L.test p)

theorem le (p q : S.pred X) :
    p ≤ q ↔ ∀ x, x ∈ L.eval M p → x ∈ L.eval M q := by
  have e := M.map_iff (aid X) (L.test p) (L.test q)
  simp only [Mor.seq_aid, ModelA.act_aid] at e
  refine Iff.trans ?_ e.symm
  change p ≤ q ↔ ∀ i : Σ Y, S.pred Y, ∀ a, S.map a i.2 ≤ p → S.map a i.2 ≤ q
  constructor
  · exact fun h _ _ hp => hp.trans h
  · intro h
    simpa only [L.id] using h ⟨X,p⟩ (aid X) ((L.id p).le)

theorem inf (p q : S.pred X) (x) :
    x ∈ L.eval M (p ⊓ q) ↔ x ∈ L.eval M p ∧ x ∈ L.eval M q :=
  M.mem_inf (L.test p) (L.test q) (L.test (p ⊓ q)) (fun i a =>
    le_inf_iff (c := S.map a i.2) (a := p) (b := q)) _

theorem pre (f : Mor X Y) (q) (x) :
    x ∈ L.eval M (S.pre f q) ↔ M.act f x ∈ L.eval M q :=
  M.mem_pre _ _ _ (fun i a => by
    change S.map a i.2 ≤ S.pre f q ↔ S.map (a ≫ₐ f) i.2 ≤ q
    rw [L.seq, L.adj f]) _

theorem map (f : Mor X Y) (p) (y) :
    y ∈ L.eval M (S.map f p) ↔ ∃ x ∈ L.eval M p, M.act f x = y := by
  constructor
  · apply M.lifts f (L.test p) (L.test (S.map f p))
    rintro ⟨Z,r⟩ a ha
    change Mor Z Y at a
    change S.map a r ≤ S.map f p at ha
    let s := S.pre fst r ⊓ S.pre snd p ⊓ S.pre (snd ≫ₐ f - fst ≫ₐ a) ⊥
    refine ⟨⟨bip Z X, s⟩, fst, snd, ?_, ?_, ?_⟩
    · change S.map fst s = r
      exact le_antisymm
        ((L.adj ..).mpr (le_trans inf_le_left inf_le_left))
        ((le_inf le_rfl ((L.adj ..).mp ha)).trans (L.lift a f r p))
    · change S.map snd s ≤ p
      exact (L.adj ..).mpr (le_trans inf_le_left inf_le_right)
    · change S.map (snd ≫ₐ f - fst ≫ₐ a) s ≤ ⊥
      exact (L.adj ..).mpr inf_le_right
  · rintro ⟨x,hx,rfl⟩
    rw [← L.pre]
    exact (L.le M _ _).mp ((L.adj ..).mp le_rfl) _ hx


theorem sup (p q : S.pred X) (x) :
    x ∈ L.eval M (p ⊔ q) ↔
      ∃ y z, y ∈ L.eval M p ∧ z ∈ L.eval M q ∧ y + z = x := by
  let r := S.map (desc (aid X) (aid X)) (S.pre fst p ⊓ S.pre snd q)
  have hr (t) : t ∈ L.eval M r ↔
      ∃ y z, y ∈ L.eval M p ∧ z ∈ L.eval M q ∧ y + z = t := by
    simp [r, L.map, L.inf, L.pre, pp_chase, and_assoc]
  constructor
  · have : p ⊔ q ≤ r := by
      rw [sup_le_iff, L.le M, L.le M]
      exact ⟨fun t ht => (hr t).mpr ⟨_,0,ht,AddSubgroup.zero_mem _,add_zero _⟩,
        fun t ht => (hr t).mpr ⟨0,_,AddSubgroup.zero_mem _,ht,zero_add _⟩⟩
    exact fun h => (hr x).mp ((L.le M ..).mp this x h)
  · rintro ⟨y,z,hy,hz,rfl⟩
    exact AddSubgroup.add_mem _
      ((L.le M p _).mp le_sup_left y hy)
      ((L.le M q _).mp le_sup_right z hz)

def model : S.Model where
  toModelA := M.toModelA
  mem p x := x ∈ L.eval M p
  le_iff := L.le M
  mem_top := M.mem_top (L.test ⊤) (fun i a => show S.map a i.2 ≤ ⊤ from le_top)
  mem_bot := M.mem_bot (L.test ⊥) (fun _ _ h => h)
  mem_inf := L.inf M
  mem_sup := L.sup M
  mem_map := L.map M
  mem_pre := L.pre M
  mem_neg _ _ := AddSubgroup.neg_mem_iff _

include L in
public theorem sound : S.Sound :=
  (Stage.Realization.exists_model L.stage).elim fun M => ⟨L.model M⟩

end Laws

public theorem sound_iff_laws (S : RawPP C) : S.Sound ↔ S.Laws :=
  ⟨Sound.laws, Laws.sound⟩

end OAI.NumberTheory.Langlands.RawPP
