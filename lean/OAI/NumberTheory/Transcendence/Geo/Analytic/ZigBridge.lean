module

public import OAI.NumberTheory.Transcendence.Geo.Betti.RelativePairing
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohNat
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-!
# Cochain-level bridge for comparison

Suppose we have the diagram

```
 F -a-> S <-b- B
 i      g      ∥
 v      v      ∥
 T -c-> M <-d- B
```

in complexes, with horizontal arrows quasi-isomorphisms. Then i is too,
and on cohomology computed by composing the other way around. In particular,
if a, b, c, d respect products, then so too does i, at least on cohomology.

We will use this for functors. A trick: the bridge g only needs to be defined
on a full subcategory (given by an object property), and only there do we
require quasi-isomorphisms. This induces similar bridges on relative
cohomology or cells with the corresponding support.

In the intended application i is integration, F de Rham, T smooth singular cochains;
S and M are the Godement versions; B Godement cochains for the constant sheaf.
Use the full subcategory of manifolds.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence

namespace Cell

open ZArrow

variable {D : Type*} [Category* D] {P : Dᵒᵖ ⥤ Cx} {Q : Dᵒᵖ ⥤ Cx}
  (A : Cell D) (α : ∀ i, P.obj (op (A.X i)) ⟶ₖ Q.obj (op (A.X i)))
  (h : ∀ i j (f : A.X i ⟶ A.X j),
    (Q.map f.op).comp (α j) = (α i).comp (P.map f.op))

/-- Like `cohNat` with a transformation only on the support. -/
def cohNatAt : A.coh P ⟶ₖ A.coh Q where
  f n :=
    { toFun x :=
        ⟨fun i q => (α i).f q (x.val i q),
          fun i q e => by rw [x.supp i q e, map_zero]⟩
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  comm e x := by
    have nat i j (f : A.X i ⟶ℤ A.X j) q (y : (P.obj (op (A.X j))).E q) :
        (act Q f).f q ((α j).f q y) = (α i).f q ((act P f).f q y) := by
      induction f using FreeAbelianGroup.induction_on <;> simp [*] <;>
        exact congrArg (fun g => g.f q y) (h i j _)
    ext; simp [val_d, nat]

@[simp] lemma val_cohNatAt {n} (x : (A.coh P).E n) (i q) :
    ((A.cohNatAt α h).f n x).val i q = (α i).f q (x.val i q) := rfl

end Cell

namespace Cx

section

variable {F S B T M : Cx}
  (a : F ⟶ₖ S) (b : B ⟶ₖ S) (c : T ⟶ₖ M) (d : B ⟶ₖ M)
  (i : F ⟶ₖ T)

/-- A comparison diagram with a bridge; see module doc. -/
structure ZigBridge : Prop where
  qa : a.Qiso
  qb : b.Qiso
  qc : c.Qiso
  qd : d.Qiso
  bridge : ∃ g : S ⟶ₖ M, g.comp a = c.comp i ∧ g.comp b = d

variable {a b c d i}

namespace ZigBridge

lemma qiso (z : ZigBridge a b c d i) : i.Qiso := by
  obtain ⟨g,h,h'⟩ := z.bridge
  have q : g.Qiso := z.qb.cancel_right (h'.symm ▸ z.qd)
  exact z.qc.cancel_left (h ▸ q.comp z.qa)

lemma agrees (z : ZigBridge a b c d i) {n} (x : F.H n) (y : B.H n) :
    a.H n x = b.H n y ↔ c.H n (i.H n x) = d.H n y := by
  obtain ⟨g,h,h'⟩ := z.bridge
  have q : g.Qiso := z.qb.cancel_right (h'.symm ▸ z.qd)
  rw [← (q n).1.eq_iff, ← h', Hom.comp_H, ← AddMonoidHom.comp_apply,
    ← Hom.comp_H, h, Hom.comp_H]
  rfl

/-- If two comparison diagrams are equipped with compatible module actions,
the actions are intertwined by the comparison isomorphisms on cohomology. -/
lemma pairing {F' S' B' T' M' : Cx}
    {a' : F' ⟶ₖ S'} {b' : B' ⟶ₖ S'} {c' : T' ⟶ₖ M'} {d' : B' ⟶ₖ M'}
    {i' : F' ⟶ₖ T'}
    (z : ZigBridge a b c d i) (z' : ZigBridge a' b' c' d' i')
    {pF : Pairing F F' F} {pS : Pairing S S' S} {pB : Pairing B B' B}
    {pT : Pairing T T' T} {pM : Pairing M M' M}
    (ha : pF.Maps pS a a' a) (hb : pB.Maps pS b b' b)
    (hc : pT.Maps pM c c' c) (hd : pB.Maps pM d d' d)
    {m n k : ℤ} (e : m+n=k) (x : F.H m) (y : F'.H n) :
    i.H k (pF.H e x y) = pT.H e (i.H m x) (i'.H n y) := by
  obtain ⟨u,hu⟩ := (z.qb m).2 (a.H m x)
  obtain ⟨v,hv⟩ := (z'.qb n).2 (a'.H n y)
  apply (z.qc k).1
  rw [hc.H, (z.agrees ..).mp hu.symm, (z'.agrees ..).mp hv.symm,
    ← hd.H, ← z.agrees, ha.H, hb.H, hu, hv]

end ZigBridge

end

variable {D : Type*} [Category* D] (P : ObjectProperty D)
  {F : Dᵒᵖ ⥤ Cx} {S : Dᵒᵖ ⥤ Cx} {B : Dᵒᵖ ⥤ Cx} {T : Dᵒᵖ ⥤ Cx} {M : Dᵒᵖ ⥤ Cx}
  (a : NatX F S) (b : NatX B S) (c : NatX T M) (d : NatX B M) (i : NatX F T)

/-- Natural bridge on a full subcategory. -/
structure ZigBridgeOn : Prop where
  qa (x : D) : P x → (a.app (op x)).Qiso
  qb (x : D) : P x → (b.app (op x)).Qiso
  qc (x : D) : P x → (c.app (op x)).Qiso
  qd (x : D) : P x → (d.app (op x)).Qiso
  bridge : ∃ g : NatX (P.ι.op ⋙ S) (P.ι.op ⋙ M),
    g.comp (a.whisker _) = (c.comp i).whisker _ ∧
    g.comp (b.whisker _) = d.whisker _

namespace ZigBridgeOn


variable {P a b c d i} {x y : D}

lemma app (z : ZigBridgeOn P a b c d i) (hx : P x) :
    ZigBridge (a.app (op x)) (b.app (op x)) (c.app (op x)) (d.app (op x)) (i.app (op x)) := by
  obtain ⟨g,h,h'⟩ := z.bridge
  exact ⟨z.qa _ hx, z.qb _ hx, z.qc _ hx, z.qd _ hx, _, congrArg (·.app (op ⟨x,hx⟩)) h,
    congrArg (·.app (op ⟨x,hx⟩)) h'⟩

abbrev relApp (p : NatX F S) (f : x ⟶ y) :
    fiber (F.map f.op) ⟶ₖ fiber (S.map f.op) :=
  fiber.map _ _ (p.naturality f.op)

lemma relApp_comp (q : NatX S M) (p : NatX F S) (f : x ⟶ y) :
    relApp (q.comp p) f = (relApp q f).comp (relApp p f) := rfl

lemma rel (z : ZigBridgeOn P a b c d i) (f : x ⟶ y) (hx : P x) (hy : P y) :
    ZigBridge (relApp a f) (relApp b f) (relApp c f) (relApp d f) (relApp i f) where
  qa := fiber.qiso_map _ (z.qa _ hy) (z.qa _ hx)
  qb := fiber.qiso_map _ (z.qb _ hy) (z.qb _ hx)
  qc := fiber.qiso_map _ (z.qc _ hy) (z.qc _ hx)
  qd := fiber.qiso_map _ (z.qd _ hy) (z.qd _ hx)
  bridge := by
    obtain ⟨g,h,h'⟩ := z.bridge
    let f' : (⟨x,hx⟩ : P.FullSubcategory) ⟶ ⟨y,hy⟩ := ObjectProperty.homMk f
    exact ⟨relApp g f', congrArg (relApp · f') h, congrArg (relApp · f') h'⟩

abbrev relPair (p : PairingF F F F) (f : x ⟶ y) :
    Pairing (fiber (F.map f.op)) (F.obj (op y)) (fiber (F.map f.op)) :=
  (p.naturality f.op).relLeft

lemma relPair_maps {p : PairingF F F F} {q : PairingF S S S} (h : p.Maps q a a a) (f : x ⟶ y) :
    (relPair p f).Maps (relPair q f) (relApp a f) (a.app (op y)) (relApp a f) :=
  (p.naturality f.op).maps_relLeft (q.naturality f.op) (h _) (h _)
    (a.naturality f.op) (a.naturality f.op) (a.naturality f.op)

section

variable (z : ZigBridgeOn P a b c d i)
  {pF : PairingF F F F} {pS : PairingF S S S} {pB : PairingF B B B}
  {pT : PairingF T T T} {pM : PairingF M M M}
  (ha : pF.Maps pS a a a) (hb : pB.Maps pS b b b)
  (hc : pT.Maps pM c c c) (hd : pB.Maps pM d d d)
  {m n k : ℤ}
include z ha hb hc hd

lemma app_pairing (hx : P x) (e : m+n=k) (u : (F.obj (op x)).H m) (v : (F.obj (op x)).H n) :
    (i.app (op x)).H k ((pF.app (op x)).H e u v) =
      (pT.app (op x)).H e ((i.app (op x)).H m u) ((i.app (op x)).H n v) :=
  (z.app hx).pairing (z.app hx) (ha _) (hb _) (hc _) (hd _) e u v

lemma rel_pairing (f : x ⟶ y) (hx : P x) (hy : P y) (e : m+n=k)
    (u : (fiber (F.map f.op)).H m) (v : (F.obj (op y)).H n) :
    (relApp i f).H k ((relPair pF f).H e u v) =
      (relPair pT f).H e ((relApp i f).H m u) ((i.app (op y)).H n v) :=
  (z.rel f hx hy).pairing (z.app hy) (relPair_maps ha f) (relPair_maps hb f)
    (relPair_maps hc f) (relPair_maps hd f) e u v

end

variable {C : Type*} [Category* C]

lemma cell (z : ZigBridgeOn P a b c d i) (A : Cell C) (L : C ⥤ D)
    (hp : ∀ j, P (L.obj (A.X j))) :
    ZigBridge (A.cohNat (a.whisker L.op)) (A.cohNat (b.whisker L.op))
      (A.cohNat (c.whisker L.op)) (A.cohNat (d.whisker L.op)) (A.cohNat (i.whisker L.op)) where
  qa := A.qiso_cohNat (fun j => z.qa _ (hp j))
  qb := A.qiso_cohNat (fun j => z.qb _ (hp j))
  qc := A.qiso_cohNat (fun j => z.qc _ (hp j))
  qd := A.qiso_cohNat (fun j => z.qd _ (hp j))
  bridge := by
    obtain ⟨g,h,h'⟩ := z.bridge
    let X (j) : P.FullSubcategory := ⟨_,hp j⟩
    refine ⟨A.cohNatAt (fun j => g.app (op (X j))) (fun j k f =>
      g.naturality (ObjectProperty.homMk (L.map f) : X j ⟶ X k).op), ?_, ?_⟩
    · ext n t j q
      exact congrArg (fun p => (p.app (op (X j))).f q (t.val j q)) h
    · ext n t j q
      exact congrArg (fun p => (p.app (op (X j))).f q (t.val j q)) h'

end ZigBridgeOn
end Cx
end OAI.NumberTheory.Transcendence
