module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import OAI.NumberTheory.Langlands.Active.ActiveBasic
public import OAI.NumberTheory.Langlands.ATBasic
public import OAI.NumberTheory.Langlands.BiproDefs
public import OAI.NumberTheory.Langlands.Stored.Active

/-!
# Pocket actives

Category of active arrows supported in a fixed region. For comparing
across tiles and accelerating, use naturality on this category.

When the unit additively generates (every object is a retract of a
finite sum of units), extend transformations from the single object.
So the unit test on seeds and scalar arrows is enough. Furthermore
a comparison natural on this pocket must read on every spectator
by whiskering what it reads at the unit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

section Generator

variable {C D : Ac.{0}} {X U : C}

/-- Retract of a finite sum. -/
structure Keys (U X : C) where
  n : ℕ
  inMap : Fin n → Mor X U
  outMap : Fin n → Mor U X
  total : ∑ i, (inMap i ≫ₐ outMap i) = aid X

def Generates (U : C) : Prop :=
  ∀ X, Nonempty (Keys U X)

def Keys.map (k : Keys U X) (F : AF C D) : Keys (F U) (F X) :=
  ⟨k.n, fun i => F.map (k.inMap i), fun i => F.map (k.outMap i), by
    simp only [← F.map_seq, ← F.map_sum, k.total, F.map_aid]⟩

theorem Keys.ext {Y : C} (k : Keys U X) {f g : Mor X Y}
    (e : ∀ i, k.outMap i ≫ₐ f = k.outMap i ≫ₐ g) :
    f = g := by
  rw [← Mor.aid_seq f, ← Mor.aid_seq g, ← k.total]
  simp only [Mor.sum_seq, Mor.seq_assoc, e]

namespace Generates

variable {F G : AF C D}

theorem ext (k : Generates U) {Y : D} {f g : Mor (F X) Y}
    (e : ∀ p : Mor U X, F.map p ≫ₐ f = F.map p ≫ₐ g) :
    f = g :=
  ((k X).some.map F).ext (fun _ => e _)

theorem extAT (k : Generates U) {f g : AT F G}
    (e : f.app U = g.app U) : f = g := by
  ext X
  exact k.ext fun p => by rw [f.natural, g.natural, e]

theorem extend (k : Generates U) (h : Mor (F U) (G U))
    (nat : ∀ p, F.map p ≫ₐ h = h ≫ₐ G.map p) :
    ∃ f : AT F G, f.app U = h := by
  have app (X : C) : ∃ f, ∀ p : Mor U X, F.map p ≫ₐ f = h ≫ₐ G.map p := by
    obtain ⟨m⟩ := k X
    refine ⟨∑ i, (F.map (m.inMap i) ≫ₐ h ≫ₐ G.map (m.outMap i)), fun p => ?_⟩
    rw [Mor.seq_sum]
    simp_rw [← Mor.seq_assoc _ (F.map _), ← F.map_seq,
      ← Mor.seq_assoc _ h, nat, Mor.seq_assoc, ← G.map_seq]
    simp only [Mor.seq_assoc, ← Mor.seq_sum, ← G.map_sum, m.total, Mor.seq_aid]
  choose f hf using app
  refine ⟨⟨f, fun {X Y} g => k.ext fun p => ?_⟩, ?_⟩
  · rw [← Mor.seq_assoc, ← F.map_seq, hf, G.map_seq]
    rw [← Mor.seq_assoc _ (f X), hf, Mor.seq_assoc]
  · simpa using hf U (aid _)

theorem extendIso (k : Generates U) (h : IsoA (F U) (G U))
    (nat : ∀ p, F.map p ≫ₐ h.hom = h.hom ≫ₐ G.map p) :
    ∃ f : AI F G, f.app U = h := by
  obtain ⟨f, hf⟩ := k.extend h.hom nat
  obtain ⟨g, hg⟩ := k.extend (F := G) (G := F) h.inv fun p => by
    symm
    apply h.hom_isIso.cancel_left.mp
    rw [h.hom_inv_seq, ← Mor.seq_assoc, ← nat, Mor.seq_assoc]
    simp
  have e : f.seq g = AT.id F := k.extAT (by simp [hf,hg])
  have e' : g.seq f = AT.id G := k.extAT (by simp [hf,hg])
  exact ⟨⟨fun X => ⟨f.app X, g.app X, congrArg (·.app X) e, congrArg (·.app X) e'⟩,
    fun p => f.natural p⟩, IsoA.ext hf⟩

end Generates
end Generator

variable {S E : Ac.{0}} [Tensor S] {F : AF S E} {A : Active F}
variable {T : Store.{0}} (d : Stored T A) (r : T.Region)

def Pocket.arr (X Y : S) : AddSubgroup (Mor (F X) (F Y)) where
  carrier := {f | d.Supports r f}
  zero_mem' := d.supports_zero ..
  add_mem' := fun h h' => Stored.Supports.add h h'
  neg_mem' := Stored.Supports.neg

def Pocket.val {X Y : S} (f : Mor X Y) : arr d r X Y :=
  ⟨F.map f, d.supports_passive ..⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Active category in a given region. -/
def Pocket : Ac where
  Carrier := S
  Hom X Y := Pocket.arr d r X Y
  id X := ⟨aid _, d.supports_aid ..⟩
  seq f g := ⟨f.val ≫ₐ g.val, Stored.Supports.seq f.property g.property⟩
  id_seq _ := Subtype.ext (Mor.aid_seq _)
  seq_id _ := Subtype.ext (Mor.seq_aid _)
  seq_assoc _ _ _ := Subtype.ext (Mor.seq_assoc ..)
  add_seq _ _ _ := Subtype.ext (Mor.add_seq ..)
  seq_add _ _ _ := Subtype.ext (Mor.seq_add ..)
  zero := S.zero
  id_zero := Subtype.ext (show aid (F S.zero) = 0 by
    rw [← F.map_aid, show aid (S.zero : S) = 0 from S.id_zero, F.map_zero])
  plus := bip
  fst := Pocket.val d r bip.fst
  snd := Pocket.val d r bip.snd
  inl := Pocket.val d r bip.inl
  inr := Pocket.val d r bip.inr
  inl_fst X Y := Subtype.ext ((F.map_seq ..).symm.trans (
    (congrArg F.map (bip.inl_fst X Y)).trans (F.map_aid ..)))
  inl_snd X Y := Subtype.ext ((F.map_seq ..).symm.trans (
    (congrArg F.map (bip.inl_snd X Y)).trans (F.map_zero ..)))
  inr_fst X Y := Subtype.ext ((F.map_seq ..).symm.trans (
    (congrArg F.map (bip.inr_fst X Y)).trans (F.map_zero ..)))
  inr_snd X Y := Subtype.ext ((F.map_seq ..).symm.trans (
    (congrArg F.map (bip.inr_snd X Y)).trans (F.map_aid ..)))
  total X Y := Subtype.ext (F.map_bip_total X Y)

namespace Pocket

def wire (X : Pocket d r) : S := X

def passive : AF S (Pocket d r) where
  obj X := X
  map := val d r
  map_aid X := Subtype.ext (F.map_aid X)
  map_seq f g := Subtype.ext (F.map_seq f g)
  map_add f g := Subtype.ext (F.map_add f g)

abbrev unit : Pocket d r := passive d r (tUnit S)

def forget : AF (Pocket d r) E where
  obj X := F (wire d r X)
  map f := f.1
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

theorem forget_inj {X Y : Pocket d r} {f g : Mor X Y}
    (h : (forget d r).map f = (forget d r).map g) : f = g := Subtype.ext h

def left (U : S) : AF (Pocket d r) E where
  obj X := F (U ⊗ₒ wire d r X)
  map f := A.wl U f.1
  map_aid _ := A.wl_aid ..
  map_seq _ _ := A.wl_seq ..
  map_add _ _ := A.wl_add ..

/-- More restrictive supports into pocket. -/
def ofLE {r s : T.Region} (h : r ≤ s) : AF (Pocket d r) (Pocket d s) where
  obj X := X
  map f := ⟨f.1, Stored.Supports.mono f.2 h⟩
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

/-- If the real unit generates the coefficient category, so too in the pocket. -/
theorem generates (br : T.Bank r) (g : Generates (F (tUnit S))) :
    Generates (unit d r) := by
  intro X
  obtain ⟨m, hm⟩ := br
  obtain ⟨k⟩ := g (F (wire d r X))
  refine ⟨⟨k.n, fun i => ⟨d.move m (k.inMap i), (d.supports_move ..).mono hm⟩,
    fun i => ⟨d.move m (k.outMap i), (d.supports_move ..).mono hm⟩, ?_⟩⟩
  apply forget_inj
  rw [AF.map_sum]
  change (∑ i, (d.move m (k.inMap i) ≫ₐ d.move m (k.outMap i))) = aid _
  simp_rw [← d.move_seq]
  change (∑ i, (d.moveAdd m _ _) (k.inMap i ≫ₐ k.outMap i)) = aid _
  rw [← map_sum, k.total]
  exact d.move_aid ..

variable {U V : S} {C : Ac.{0}} {one : C} {j : AF C (Pocket d r)}

/-- Criterion: summand presentations may be chosen fresh. -/
def DenseAt (j : AF C (Pocket d r)) (one : C) : Prop :=
  ∀ (X : C) (s : T.Region), T.Tiny s →
    ∃ k : Keys one X, ∀ i, d.Supports sᶜ ((forget d r).map (j.map (k.outMap i)))

/-- A comparison reading as δ on the unit reads via whiskering with δ. -/
theorem whisk (g : DenseAt d r j one)
    (t : AT (j.seq (left d r U)) (j.seq (left d r V)))
    (δ : Mor (F U) (F V))
    (h : t.app one = A.wr δ (wire d r (j one))) (X : C) :
    t.app X = A.wr δ (wire d r (j X)) := by
  obtain ⟨s, hs, sup⟩ := d.exists_tiny δ
  obtain ⟨k, hk⟩ := g X s hs
  apply (k.map (j.seq (left d r U))).ext
  intro i
  change (j.seq (left d r U)).map (k.outMap i) ≫ₐ _ = _
  rw [t.natural, h]
  exact sup.commute (hk i) disjoint_compl_right

variable {S' E' : Ac.{0}} [Tensor S'] {F' : AF S' E'} {A' : Active F'}
  {d' : Stored T A'} {r' : T.Region}

/-- Sufficient: generators and preservation of supports on a common store. -/
theorem dense (j : AF (Pocket d' r') (Pocket d r))
    (br : T.Bank r') (g : Generates (F' (tUnit S')))
    (sup : ∀ {X Y} (f : Mor X Y) s,
      d'.Supports s ((forget d' r').map f) → d.Supports s ((forget d r).map (j.map f))) :
    DenseAt d r j (unit d' r') := by
  intro X s hs
  obtain ⟨k⟩ := generates d' _ (br.sdiff hs) g X
  exact ⟨k.map (ofLE d' sdiff_le),
    fun i => sup _ _ (Stored.Supports.mono (k.outMap i).2 (by rw [sdiff_eq]; exact inf_le_right))⟩

/-- Passive identification for readings extended to pocket-active spectra. -/
def compare (X : S) :
    AI ((tLeft X).seq F) ((passive d r).seq (left d r X)) where
  app _ := IsoA.refl _
  natural f := by
    change F.map (aid X ⊗ₐ f) ≫ₐ aid _ = aid _ ≫ₐ A.wl X (F.map f)
    rw [Mor.aid_seq, Mor.seq_aid]
    exact (A.wl_passive X f).symm

/-- Usual δ chosen by reading t at unit. -/
def atUnit (t : AT (left d r U) (left d r V)) : Mor (F U) (F V) :=
  F.map (tRUnit U).inv ≫ₐ t.app (unit d r) ≫ₐ F.map (tRUnit V).hom

theorem whisk_id (br : T.Bank r) (g : Generates (F (tUnit S)))
    (t : AT (left d r U) (left d r V)) (X : Pocket d r) :
    t.app X = A.wr (atUnit d r t) (wire d r X) := by
  apply whisk d r (dense d r (AF.id _) br g (by intros; assumption))
    t _ _ X
  symm
  apply (F.iso (tRUnit V)).hom_isIso.cancel_right.mp
  change A.wr _ (tUnit S) ≫ₐ F.map _ = _
  rw [A.wr_unit, atUnit, ← Mor.seq_assoc, ← F.map_seq, IsoA.hom_inv, AF.map_aid,
    Mor.aid_seq]
  rfl

end Pocket
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
