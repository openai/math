module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mission
public import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-!
# Packing horizontal cuts

Working syntax for a mission: tensor and gate steps, and a
chosen finite iteration for a collective pack. No coherence theorems
here on the **remote** system; the syntax is meant purely for specialization.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Lab
open scoped Ac

namespace Backdrop

variable (b : Backdrop) (W : WireSys b.N)

abbrev Post (A : Lab b.K) := W.pred (b.rep.wire A)

variable {A B : Lab b.K}

/-- Binary packet on a product label. -/
def parcel (p : b.Post W A) (q : b.Post W B) : b.Post W (A.prod B) :=
  W.map (b.rep.tensIso A B).hom (W.ten.rect p q)

def send (e : Gate A B) : b.Post W A → b.Post W B :=
  W.map (b.rep.gate e).hom


variable {ι : Type} {f : ι → Lab b.K}

def boxPlan (x : ∀ i, b.Post W (f i)) :
    ∀ {s A h}, Weaver.Plan f s A h → b.Post W A
  | _, _, _, .nil => ⊤
  | _, _, _, .cons i _ p => b.parcel W (x i) (boxPlan x p)
  | _, _, _, .via e p => b.send W e (boxPlan x p)

def box [Fintype ι] (p : Parts A f) (x : ∀ i, b.Post W (f i)) : b.Post W A :=
  b.boxPlan W x (Weaver.plan p)

def crate (x : ∀ i, b.Post W (f i)) (s : Finset ι) : b.Post W (stack f s) :=
  b.box W (.pack (branch f s)) (fun i => x i)

end Backdrop

variable [GenericKit.{0}] {b : Backdrop}

namespace Outpost

variable (o : Outpost b)

abbrev parcelMap (A B : Lab b.K) : Mor (o.fiber (b.rep.wire A) ⊗ₒ o.fiber (b.rep.wire B))
    (o.fiber (b.rep.wire (A.prod B))) :=
  (o.rep.fiber.tensIso A B).hom


lemma parcelMap_eq (A B : Lab b.K) : o.parcelMap A B =
    (o.fiber.mul ..).hom ≫ₐ o.fiber.map (b.rep.tensIso A B).hom := by
  let a := (o.cast.mul (b.rep.wire A) (b.rep.wire B)).hom
  let d := ((genT o.C).mul (o.rep.wire A) (o.rep.wire B)).hom
  let g := o.cast.map (b.rep.tensIso A B).hom
  change d ≫ₐ (genT o.C).map (a ≫ₐ g) =
    (d ≫ₐ (genT o.C).map a) ≫ₐ (genT o.C).map g
  rw [AF.map_seq]
  exact (Ac.seq_assoc ..).symm

variable {A B : Lab b.K}

lemma parcel_eq (p : b.Post o.sys A) (q : b.Post o.sys B) :
    b.parcel o.sys p q = o.rep.fiber.sub.mul p q := by
  change (o.fiber.map (b.rep.tensIso A B).hom).push
      (o.fiber.wireSys.ten.rect p q) = (o.parcelMap A B).push (Sb.tensor p q)
  rw [TFun.wireSys_rect, parcelMap_eq, Mor.seq_push]

end Outpost

namespace Mission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {o : Outpost b} {W : WireSys b.N}
  {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {A B : Lab b.K}

abbrev Receives (m : Mission W o l y) (p : b.Post W A)
    (x : m.I → b.Post o.sys A) : Prop :=
  m.crossing.rel p x

namespace Valid

variable {m : Mission W o l y} (h : m.Valid)
include h

variable {p : b.Post W A} {x : m.I → b.Post o.sys A}

lemma parcel {q : b.Post W B} {z} (hp : m.Receives p x) (hq : m.Receives q z) :
    m.Receives (b.parcel W p q) (fun i => o.rep.fiber.sub.mul (x i) (z i)) := by
  simp_rw [← o.parcel_eq]
  exact h.map _ (h.rect hp hq)

lemma send (e : Gate A B) (hp : m.Receives p x) :
    m.Receives (b.send W e p) (fun i => o.rep.fiber.sub.act e (x i)) :=
  h.map _ hp

variable {ι : Type} {f : ι → Lab b.K} {P : ∀ i, b.Post W (f i)}
  {X : m.I → ∀ i, b.Post o.sys (f i)}

lemma boxPlan {s g} (d : Weaver.Plan f s A g)
    (hx : ∀ i, m.Receives (P i) (fun j => X j i)) :
    m.Receives (b.boxPlan W P d) (fun j => o.rep.fiber.sub.run (X j) d) := by
  induction d <;> simp only [Backdrop.boxPlan, Weaver.run]
  · rw [KitRep.sub_unit]
    exact h.top
  · exact h.parcel (hx _) ‹_›
  · exact h.send _ ‹_›

lemma box [Fintype ι] (d : Parts A f)
    (hx : ∀ i, m.Receives (P i) (fun j => X j i)) :
    m.Receives (b.box W d P) (fun j => o.rep.fiber.sub.weave d (X j)) :=
  h.boxPlan _ hx

lemma crate (s : Finset ι)
    (hx : ∀ i ∈ s, m.Receives (P i) (fun j => X j i)) :
    m.Receives (b.crate W P s) (fun j => o.rep.fiber.sub.tuck (X j) s) := by
  exact h.box (X := fun j i => X j i.val) (.pack (branch f s)) (fun i => hx i i.2)

end Valid

end Mission
end OAI.NumberTheory.Langlands.LatticeModifications
