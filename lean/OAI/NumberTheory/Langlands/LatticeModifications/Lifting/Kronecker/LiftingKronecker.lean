module

public import OAI.NumberTheory.Langlands.Law.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Prod
import OAI.NumberTheory.Langlands.AcBasic

/-!
# The category of parallel arrow formats
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

open Law (Fmt)

namespace Kronecker

variable {C : Ac.{0}} {ι : Type}

def pairs (p q : Fmt C ι) : AddSubgroup (Mor p.src q.src × Mor p.tgt q.tgt) where
  carrier := {u | ∀ i, p.arr i ≫ₐ u.2 = u.1 ≫ₐ q.arr i}
  zero_mem' := fun _ => by simp
  add_mem' := fun ha hb i => by
    rw [Prod.snd_add, Prod.fst_add, Mor.seq_add, Mor.add_seq, ha, hb]
  neg_mem' := fun h i => by
    rw [Prod.snd_neg, Prod.fst_neg, Mor.seq_neg, Mor.neg_seq, h]

def cat (C : Ac.{0}) (ι : Type) : Ac where
  Carrier := Fmt C ι
  Hom p q := pairs p q
  id _ := ⟨(aid _, aid _), fun _ => by simp⟩
  seq u v := ⟨(u.1.1 ≫ₐ v.1.1, u.1.2 ≫ₐ v.1.2), fun i => by
    dsimp only
    rw [← Mor.seq_assoc, u.2 i, Mor.seq_assoc, v.2 i, Mor.seq_assoc]⟩
  zero := ⟨0, 0, fun _ => 0⟩
  plus p q := ⟨bip p.src q.src, bip p.tgt q.tgt, fun i => bip.map (p.arr i) (q.arr i)⟩
  fst := ⟨(bip.fst, bip.fst), fun _ => by simp⟩
  snd := ⟨(bip.snd, bip.snd), fun _ => by simp⟩
  inl := ⟨(bip.inl, bip.inl), fun _ => by simp⟩
  inr := ⟨(bip.inr, bip.inr), fun _ => by simp⟩
  id_seq _ := by apply Subtype.ext; apply Prod.ext <;> apply Mor.aid_seq
  seq_id _ := by apply Subtype.ext; apply Prod.ext <;> apply Mor.seq_aid
  seq_assoc _ _ _ := by apply Subtype.ext; apply Prod.ext <;> apply Mor.seq_assoc
  add_seq _ _ _ := by apply Subtype.ext; apply Prod.ext <;> apply Mor.add_seq
  seq_add _ _ _ := by apply Subtype.ext; apply Prod.ext <;> apply Mor.seq_add
  id_zero := by apply Subtype.ext; apply Prod.ext <;> apply Mor.aid_zero
  inl_fst _ _ := by apply Subtype.ext; apply Prod.ext <;> apply bip.inl_fst
  inl_snd _ _ := by apply Subtype.ext; apply Prod.ext <;> apply bip.inl_snd
  inr_fst _ _ := by apply Subtype.ext; apply Prod.ext <;> apply bip.inr_fst
  inr_snd _ _ := by apply Subtype.ext; apply Prod.ext <;> apply bip.inr_snd
  total _ _ := by apply Subtype.ext; apply Prod.ext <;> apply bip.total

@[instance_reducible]
def src : AF (cat C ι) C :=
  ⟨Fmt.src, fun u => u.1.1, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

@[instance_reducible]
def tgt : AF (cat C ι) C :=
  ⟨Fmt.tgt, fun u => u.1.2, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def edge (p : cat C ι) (i : ι) : Mor (src p) (tgt p) := Fmt.arr p i

variable {p q : cat C ι}

theorem ext {u v : Mor p q} (s : src.map u = src.map v) (t : tgt.map u = tgt.map v) :
    u = v :=
  Subtype.ext (Prod.ext s t)

theorem comm (u : Mor p q) (i : ι) :
    edge p i ≫ₐ tgt.map u = src.map u ≫ₐ edge q i :=
  u.2 i

def mk (s : Mor (src p) (src q)) (t : Mor (tgt p) (tgt q))
    (h : ∀ i, edge p i ≫ₐ t = s ≫ₐ edge q i) : Mor p q :=
  ⟨(s, t), h⟩

def iso (s : IsoA (src p) (src q)) (t : IsoA (tgt p) (tgt q))
    (h : ∀ i, edge p i ≫ₐ t.hom = s.hom ≫ₐ edge q i) : IsoA p q where
  hom := mk _ _ h
  inv := mk s.inv t.inv fun i => by
    rw [← s.inv_hom_seq (edge q i), ← h, Mor.seq_assoc, Mor.seq_assoc, t.hom_inv, Mor.seq_aid]
  hom_inv := ext s.hom_inv t.hom_inv
  inv_hom := ext s.inv_hom t.inv_hom

variable {A : Ac.{0}} [Tensor A]

@[instance_reducible]
def act (S : ActionA C A) : BiAF (cat C ι) A (cat C ι) where
  obj p a := ⟨S (src p) a, S (tgt p) a, fun i => S.map (edge p i) (aid a)⟩
  map {p q a b} u f := mk (S.map (src.map u) f) (S.map (tgt.map u) f) fun i => by
    change S.map (edge p i) _ ≫ₐ _ = _ ≫ₐ S.map (edge q i) _
    rw [← S.map_seq, ← S.map_seq, comm, Mor.aid_seq, Mor.seq_aid]
  map_aid p a := ext (S.map_aid _ _) (S.map_aid _ _)
  map_seq _ _ _ _ := ext (S.map_seq _ _ _ _) (S.map_seq _ _ _ _)
  add_map _ _ _ := ext (S.add_map _ _ _) (S.add_map _ _ _)
  map_add _ _ _ := ext (S.map_add _ _ _) (S.map_add _ _ _)

@[instance_reducible]
def action (S : ActionA C A) : ActionA (cat C ι) A where
  toBiAF := act S
  unit p := iso (S.unit (src p)) (S.unit (tgt p)) (fun i => S.unit_nat (edge p i))
  assoc p a b := iso (S.assoc (src p) a b) (S.assoc (tgt p) a b) fun i => by
    have e := S.assoc_nat (edge p i) (aid a) (aid b)
    rw [tMap_aid] at e
    exact e
  unit_nat u := ext (S.unit_nat (src.map u)) (S.unit_nat (tgt.map u))
  assoc_nat u f g := ext (S.assoc_nat (src.map u) f g) (S.assoc_nat (tgt.map u) f g)

theorem coherent {S : ActionA C A} (h : S.Coherent) :
    (action (ι := ι) S).Coherent where
  pentagon p a b c := ext (h.pentagon (src p) a b c) (h.pentagon (tgt p) a b c)
  triangle p b := ext (h.triangle (src p) b) (h.triangle (tgt p) b)

end Kronecker
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
