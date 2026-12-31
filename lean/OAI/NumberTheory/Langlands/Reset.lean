module

public import OAI.NumberTheory.Langlands.TFun.TransposeLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleTI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionStrict
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Iso.IsoOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.AFExact

/-!
# Changing objects of an arithmetic map
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C D : Ac}

namespace AF

variable (F : AF C D) (P : C → D) (e : ∀ X, IsoA (P X) (F X))

@[instance_reducible]
def reset : AF C D where
  obj := P
  map f := (e _).hom ≫ₐ F.map f ≫ₐ (e _).inv
  map_aid _ := by simp
  map_seq _ _ := by simp
  map_add _ _ := by simp [Mor.add_seq,Mor.seq_add]

@[instance_reducible]
def resetAI : AI (reset F P e) F where
  app := e
  natural f := by simp [reset]

end AF

variable [Tensor C] [Tensor D]

namespace TFun

variable (F : TFun C D) (P : C → D) (e : ∀ X, IsoA (P X) (F X))

@[instance_reducible]
def reset : TFun C D :=
  (Lift.monoidal (.id D) (F.toAF.reset P e) F
    (fun _ _ f => ⟨f,rfl⟩) (fun _ _ _ _ h => h)
    (F.toAF.resetAI P e)).promote

@[instance_reducible]
def resetTI : TI (F.reset P e) F :=
  (Lift.iso (.id D) (F.toAF.reset P e) F
    (fun _ _ f => ⟨f,rfl⟩) (fun _ _ _ _ h => h)
    (F.toAF.resetAI P e)).copyEnds (seq_id _) rfl

end TFun

namespace ArithmeticIntersections.Arith

variable {R S T : Arith}

namespace Map

variable (m : Map R S) {F : TFun R.C S.C} {G : TFun R.G S.G}
    (c : TI F m.cT) (g : TI G m.gT)

@[instance_reducible]
def byFiber : TI (F.seq S.ηT) (R.ηT.seq G) :=
  (c.post S.ηT).trans (m.fiberTI.trans (g.symm.pre R.ηT))

@[instance_reducible]
def byTI : Map R S where
  c := F.toAF
  g := G.toAF
  fiber := (m.byFiber c g).toAI
  exactC := m.exactC.of_iso c.symm.toAI
  exactG := m.exactG.of_iso g.symm.toAI
  isBundle := fun {X} _ => IsBundle.of_iso (Y := m.c X) (c.app X)
  tc := F.monoidal
  tg := G.monoidal
  fiber_mul X Y := by rw [← Mor.seq_assoc]; exact (m.byFiber c g).mul X Y
  fiber_unit := by rw [← Mor.seq_assoc]; exact (m.byFiber c g).unit
  rank_eq X := (S.rank_iso (g.app X)).trans (m.rank_eq _)
  deg_eq X := (S.deg_iso (c.app X)).trans (m.deg_eq _)

@[instance_reducible]
def byIso : MapIso (m.byTI c g) m where
  c := c
  g := g
  fiber X := by
    change _ = (_ ≫ₐ (m.fiber.app _).hom ≫ₐ (g.app _).inv) ≫ₐ (g.app _).hom
    erw [Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
    rfl

variable (A : R.C → S.C) (B : R.G → S.G)
  (i : ∀ X, IsoA (A X) (m.c X)) (j : ∀ X, IsoA (B X) (m.g X))

@[instance_reducible]
def reset : Map R S :=
  m.byTI (m.cT.resetTI A i) (m.gT.resetTI B j)

@[instance_reducible]
def resetIso : MapIso (m.reset A B i j) m :=
  m.byIso _ _
end Map
end ArithmeticIntersections.Arith

/-- If the components are identity arrows. -/
def IsoA.IsEq {X Y : C} (e : IsoA X Y) : Prop :=
  ∃ h : X = Y, e = .ofEq h

section
omit [Tensor C] [Tensor D]

theorem IsoA.IsEq.id {X : C} {e : IsoA X X} (h : e.IsEq) : e.hom = aid X := by
  obtain ⟨_,rfl⟩ := h; rfl

theorem AI.strict {F G : AF C D} (i : AI F G)
    (h : ∀ X, (i.app X).IsEq) : F = G := by
  have : F.obj = G.obj := funext fun X => (h X).choose
  cases F; cases G; cases this
  congr
  funext X Y f
  have k := i.natural f
  erw [(h X).id, (h Y).id, Mor.seq_aid, Mor.aid_seq] at k
  exact k
end

theorem AF.Monoidal.strict {F : AF C D} {m n : F.Monoidal}
    (i : TI m.promote n.promote) (h : ∀ X, (i.app X).IsEq) :
    m = n := by
  have a : m.mul = n.mul := funext fun X => funext fun Y => IsoA.ext <| by
    have k := i.mul X Y
    erw [(h _).id, (h _).id, (h _).id, tMap_aid, Mor.seq_aid, Mor.aid_seq] at k
    exact k
  have b : m.unit = n.unit := IsoA.ext <| by
    have k := i.unit
    erw [(h _).id, Mor.seq_aid] at k
    exact k
  obtain ⟨⟨⟩⟩ := m
  obtain ⟨⟨⟩⟩ := n
  cases a; cases b; rfl

namespace ArithmeticIntersections.Arith

variable {R S T : Arith}

theorem MapIso.strict {m n : Map R S} (i : MapIso m n)
    (c : ∀ X, (i.c.app X).IsEq) (g : ∀ X, (i.g.app X).IsEq) : m = n := by
  have a : m.c = n.c := i.c.toAI.strict c
  have b : m.g = n.g := i.g.toAI.strict g
  obtain ⟨⟨⟨_,_,u,_,_,_⟩,_,_,_,_⟩,_,_⟩ := m
  obtain ⟨⟨⟨_,_,v,_,_,_⟩,_,_,_,_⟩,_,_⟩ := n
  cases a; cases b
  cases AF.Monoidal.strict i.c c
  cases AF.Monoidal.strict i.g g
  have : v = u := AI.ext fun X => by
    have k := i.fiber X
    erw [(c _).id, (g _).id, AF.map_aid, Mor.aid_seq, Mor.seq_aid] at k
    exact k
  cases this; rfl

end ArithmeticIntersections.Arith

def AF.IsoLift (F : AF C D) : Prop :=
  ∀ {X : C} {Y : D} (e : IsoA (F X) Y), ∃ (Z : C) (p : IsoA Z X),
    ((F.iso p).trans e).IsEq

omit [Tensor C] [Tensor D] in
theorem AF.isoLift {F : AF C D} (h : F.IsEquiv) (s : Function.Surjective F.obj) :
    F.IsoLift := by
  intro X Y e
  obtain ⟨Z,rfl⟩ := s Y
  refine ⟨Z,h.full.preimageIso h.faithful e.symm,rfl,IsoA.ext ?_⟩
  rw [IsoA.trans_hom]
  change F.map (h.full.preimage e.inv) ≫ₐ _ = aid _
  rw [h.full.map_preimage, IsoA.inv_hom]

namespace ArithmeticIntersections.Arith

variable {R S T : Arith}

theorem Map.strict_lift {s : Map S T} (c : s.c.IsoLift) (g : s.g.IsoLift)
    {m : Map R T} {n : Map R S} (q : MapIso (n.seq s) m) :
    ∃ k : Map R S, k.seq s = m := by
  choose A i hi using fun X => c (X := n.c X) (q.c.app X)
  choose B j hj using fun X => g (X := n.g X) (q.g.app X)
  exact ⟨n.reset A B i j,
    MapIso.strict (((n.resetIso A B i j).post s.toTMap).trans q) hi hj⟩

end ArithmeticIntersections.Arith
end OAI.NumberTheory.Langlands
