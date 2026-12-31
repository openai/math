module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Wk.Basic
public import OAI.NumberTheory.Langlands.AFExact
public import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Pointwise kernels and cokernels in Wk
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

open ActionA

variable {A C D E : Ac.{0}} [Tensor A]
variable {S : ActionA C A} {T : ActionA D A} {U : ActionA E A}

section
variable [Abel D] {X Y X' Y' : D} {f : Mor X Y} {g : Mor X' Y'}

structure Fork (f : Mor X Y) where
  obj : D
  i : Mor obj X
  mono : i.Monic
  ker : ExactA i f

namespace Fork

def std (f : Mor X Y) : Fork f :=
  ⟨_, f.ker.incl, f.ker.incl_monic, f.exact_ker⟩

variable (K : Fork f) (L : Fork g)

@[instance_reducible]
def map [Abel E] (I : AF D E) (he : I.Exact) : Fork (I.map f) :=
  ⟨_, I.map K.i, he.map_monic K.mono, he.map_exact K.ker⟩

def push {u : Mor X X'} {v : Mor Y Y'} (h : f ≫ₐ v = u ≫ₐ g) : Mor K.obj L.obj :=
  L.ker.lift L.mono (K.i ≫ₐ u) (by
    rw [Mor.seq_assoc, ← h, ← Mor.seq_assoc, K.ker.seq_eq_zero, Mor.zero_seq])

theorem push_i {u : Mor X X'} {v : Mor Y Y'} (h : f ≫ₐ v = u ≫ₐ g) :
    K.push L h ≫ₐ L.i = K.i ≫ₐ u :=
  L.ker.lift_seq ..

def iso (u : IsoA X X') (v : IsoA Y Y') (h : f ≫ₐ v.hom = u.hom ≫ₐ g) :
    IsoA K.obj L.obj where
  hom := K.push L h
  inv := L.push K (IsoA.inv_natural h)
  hom_inv := K.mono.cancel.mp (by
    rw [Mor.seq_assoc, push_i, ← Mor.seq_assoc, push_i, Mor.seq_assoc, u.hom_inv,
      Mor.seq_aid, Mor.aid_seq])
  inv_hom := L.mono.cancel.mp (by
    rw [Mor.seq_assoc, push_i, ← Mor.seq_assoc, push_i, Mor.seq_assoc, u.inv_hom,
      Mor.seq_aid, Mor.aid_seq])

end Fork

structure CoFork (f : Mor X Y) where
  obj : D
  p : Mor Y obj
  epi : p.Epic
  coker : ExactA f p

namespace CoFork

def std (f : Mor X Y) : CoFork f :=
  ⟨_, f.range.proj, f.range.proj_epic, f.exact_range⟩

variable (K : CoFork f) (L : CoFork g)

@[instance_reducible]
def map [Abel E] (I : AF D E) (he : I.Exact) : CoFork (I.map f) :=
  ⟨_, I.map K.p, he.map_epic K.epi, he.map_exact K.coker⟩

def push {u : Mor X X'} {v : Mor Y Y'} (h : f ≫ₐ v = u ≫ₐ g) : Mor K.obj L.obj :=
  K.coker.desc K.epi (v ≫ₐ L.p) (by
    rw [← Mor.seq_assoc, h, Mor.seq_assoc, L.coker.seq_eq_zero, Mor.seq_zero])

theorem p_push {u : Mor X X'} {v : Mor Y Y'} (h : f ≫ₐ v = u ≫ₐ g) :
    K.p ≫ₐ K.push L h = v ≫ₐ L.p :=
  K.coker.seq_desc ..

def iso (u : IsoA X X') (v : IsoA Y Y') (h : f ≫ₐ v.hom = u.hom ≫ₐ g) :
    IsoA K.obj L.obj where
  hom := K.push L h
  inv := L.push K (IsoA.inv_natural h)
  hom_inv := K.epi.cancel.mp (by
    rw [← Mor.seq_assoc, p_push, Mor.seq_assoc, p_push, v.hom_inv_seq, Mor.seq_aid])
  inv_hom := L.epi.cancel.mp (by
    rw [← Mor.seq_assoc, p_push, Mor.seq_assoc, p_push, v.inv_hom_seq, Mor.seq_aid])

end CoFork
end

namespace Wk

variable [Abel D]

/-- Exactness of tensoring by coefficients. -/
def Flat (T : ActionA D A) : Prop := ∀ a, (T.right a).Exact

variable {F G : Wk S T} {t : Mor F G}

structure Ker (t : Mor F G) where
  atX (X : C) : Fork (app t X)

namespace Ker

variable (K : Ker t)

def std (t : Mor F G) : Ker t := ⟨fun _ => .std _⟩

def mv (h : Flat T) (X : C) (a : A) :
    IsoA (T (K.atX X).obj a) (K.atX (S X a)).obj :=
  ((K.atX X).map _ (h a)).iso _ (move F X a) (move G X a) (over t X a)

theorem mv_i (h : Flat T) (X : C) (a : A) :
    (K.mv h X a).hom ≫ₐ (K.atX _).i =
      T.map (K.atX X).i (aid a) ≫ₐ (move F X a).hom :=
  Fork.push_i _ _ (over t X a)

@[instance_reducible]
def obj (h : Flat T) : Wk S T := {
  obj X := (K.atX X).obj
  map f := (K.atX _).push (K.atX _) (nat t f).symm
  map_aid X := (K.atX X).mono.cancel.mp (by
    rw [Fork.push_i, AF.map_aid, Mor.aid_seq, Mor.seq_aid])
  map_seq _ _ := (K.atX _).mono.cancel.mp (by
    rw [Fork.push_i, Mor.seq_assoc, Fork.push_i, ← Mor.seq_assoc _ (Fork.i _), Fork.push_i,
      Mor.seq_assoc, AF.map_seq])
  map_add _ _ := (K.atX _).mono.cancel.mp (by
    rw [Fork.push_i, AF.map_add, Mor.add_seq, Fork.push_i, Fork.push_i, Mor.seq_add])
  move := K.mv h
  square {X Y a b} f g := by
    apply (K.atX (S Y b)).mono.cancel.mp
    have e := T.map_seq (K.atX X).i ((af F).map f) (aid a) g
    rw [Mor.aid_seq] at e
    rw [Mor.seq_assoc, K.mv_i, ← Mor.seq_assoc, ← T.map_seq, Mor.seq_aid, Fork.push_i, e,
      Mor.seq_assoc, square, Mor.seq_assoc, Fork.push_i, ← Mor.seq_assoc _ (Fork.i _), K.mv_i,
      Mor.seq_assoc]
}

def incl (h : Flat T) : Mor (K.obj h) F :=
  Wk.mk (fun X => (K.atX X).i) (fun f => Fork.push_i _ _ (nat t f).symm)
    (fun _ _ => (K.mv_i h ..).symm)

end Ker

structure Coker (t : Mor F G) where
  atX (X : C) : CoFork (app t X)

namespace Coker

variable (K : Coker t)

def std (t : Mor F G) : Coker t := ⟨fun _ => .std _⟩

def mv (h : Flat T) (X : C) (a : A) :
    IsoA (T (K.atX X).obj a) (K.atX (S X a)).obj :=
  ((K.atX X).map _ (h a)).iso _ (move F X a) (move G X a) (over t X a)

theorem p_mv (h : Flat T) (X : C) (a : A) :
    T.map (K.atX X).p (aid a) ≫ₐ (K.mv h X a).hom =
      (move G X a).hom ≫ₐ (K.atX _).p :=
  CoFork.p_push ((K.atX X).map _ (h a)) _ (over t X a)

@[instance_reducible]
def obj (h : Flat T) : Wk S T := {
  obj X := (K.atX X).obj
  map f := (K.atX _).push (K.atX _) (nat t f).symm
  map_aid X := (K.atX X).epi.cancel.mp (by
    rw [CoFork.p_push, AF.map_aid, Mor.aid_seq, Mor.seq_aid])
  map_seq _ _ := (K.atX _).epi.cancel.mp (by
    rw [CoFork.p_push, ← Mor.seq_assoc, CoFork.p_push, Mor.seq_assoc, CoFork.p_push,
      AF.map_seq, Mor.seq_assoc])
  map_add _ _ := (K.atX _).epi.cancel.mp (by
    rw [CoFork.p_push, AF.map_add, Mor.seq_add, CoFork.p_push, CoFork.p_push, Mor.add_seq])
  move := K.mv h
  square {X Y a b} f g := by
    have ep : (T.map (K.atX X).p (aid a)).Epic := (h a).map_epic (K.atX X).epi
    apply ep.cancel.mp
    have e := T.map_seq ((af G).map f) (K.atX Y).p g (aid b)
    rw [Mor.seq_aid] at e
    rw [← Mor.seq_assoc, ← T.map_seq, Mor.aid_seq, CoFork.p_push, e, Mor.seq_assoc, p_mv,
      ← Mor.seq_assoc, square, Mor.seq_assoc]
    rw [← Mor.seq_assoc _ (IsoA.hom _), p_mv, Mor.seq_assoc, CoFork.p_push]
}

def proj (h : Flat T) : Mor G (K.obj h) :=
  Wk.mk (fun X => (K.atX X).p) (fun f => (CoFork.p_push _ _ (nat t f).symm).symm)
    (K.p_mv h)

end Coker
end Wk
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
