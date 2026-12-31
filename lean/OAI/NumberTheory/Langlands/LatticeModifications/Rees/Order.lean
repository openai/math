module
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.AdditiveTensorCategories

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees
open PIT
open scoped Ac

section

variable {N : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G] {p q p' q' : Pkt N G}

def reverse (d : PktPerm p q) : PktPerm q p where
  reindex := d.reindex.symm
  degree i := by rw [d.degree, d.reindex.apply_symm_apply]
  iso i := by
    have a := (d.iso (d.reindex.symm i)).symm
    rwa [d.reindex.apply_symm_apply] at a

def link (d : PktPerm p q) (e : PktPerm q p') : PktPerm p p' where
  reindex := d.reindex.trans e.reindex
  degree i := (d.degree i).trans (e.degree _)
  iso i := (d.iso i).trans (e.iso _)

def weld (d : PktPerm p q) (e : PktPerm p' q') : PktPerm (p.mul p') (q.mul q') where
  reindex := d.reindex.prodCongr e.reindex
  degree i := congrArg₂ _ (d.degree i.1) (e.degree i.2)
  iso i := (d.iso i.1).tensor (e.iso i.2)

end

variable {I : Type} {M : Machine I} {p q r s : Batch M.N}

/-- Parallel witnesses for a reordering: termwise (to track
eligibility), and centrally by matrices (to track naturality). -/
structure Lacing (p q : Batch M.N) where
  perm : Rib p q
  hom : MX M p q
  inv : MX M q p
  pos : hom.seq inv = MX.id _ _
  neg : inv.seq hom = MX.id _ _
  low (U) : hom.Uses U (fun _ => ⊥)
  back (U) : inv.Uses U (fun _ => ⊥)


namespace Lacing

variable (l : Lacing p q)

def of (d : Rib p q) : Lacing p q :=
  ⟨d, d.hom, d.inv, d.hom_inv, d.inv_hom, fun _ => d.uses_hom, fun _ => d.uses_inv⟩

def symm : Lacing q p :=
  ⟨fun i => reverse (l.perm i), l.inv, l.hom, l.neg, l.pos, l.back, l.low⟩

def trans (k : Lacing q r) : Lacing p r where
  perm i := link (l.perm i) (k.perm i)
  hom := l.hom.seq k.hom
  inv := k.inv.seq l.inv
  pos := by rw [MX.assoc, ← MX.assoc _ k.inv, k.pos, MX.id_seq, l.pos]
  neg := by rw [MX.assoc, ← MX.assoc _ l.hom, l.neg, MX.id_seq, k.neg]
  low U := (l.low U).seq (k.low U)
  back U := (k.back U).seq (l.back U)

def head (r) : Lacing (p.mul r) (q.mul r) where
  perm i := weld (l.perm i) (.refl _)
  hom := l.hom.wr r
  inv := l.inv.wr r
  pos := by rw [← MX.wr_seq, l.pos, MX.wr_id]
  neg := by rw [← MX.wr_seq, l.neg, MX.wr_id]
  low U := (l.low U).wr r
  back U := (l.back U).wr r

def tail (r : Batch M.N) : Lacing (r.mul p) (r.mul q) where
  perm i := weld (.refl _) (l.perm i)
  hom := l.hom.wl r
  inv := l.inv.wl r
  pos := by rw [← MX.wl_seq, l.pos, MX.wl_id]
  neg := by rw [← MX.wl_seq, l.neg, MX.wl_id]
  low U := (l.low U).wl r
  back U := (l.back U).wl r

private lemma top (U : UFrame I) (f : MX M r s) :
    f.Uses U (fun _ => ⊤) :=
  .of_forall fun i _ _ _ => (M.bench i).s.supports_top _

private lemma literal {f g : MX M r s} (e : ∀ U, f.Same U g) : f = g :=
  MX.ext fun i => e ⟨pure i⟩

lemma past (f : MX M r s) :
    (l.hom.wr r).seq (f.wl q) = (f.wl p).seq (l.hom.wr s) :=
  literal fun U => (l.low U).interchange (top U f) (.of_forall fun _ => disjoint_bot_left)

lemma before (f : MX M r s) :
    (f.wr p).seq (l.hom.wl s) = (l.hom.wl r).seq (f.wr q) :=
  literal fun U => (top U f).interchange (l.low U) (.of_forall fun _ => disjoint_bot_right)

end Lacing

variable {V : Type*}

/-- Diagram of batches. -/
structure LoomNet (M : Machine I) (E : V → V → Type*) where
  ob : V → Batch M.N
  run {u v} : E u v → MX M (ob u) (ob v)

namespace LoomNet

variable {E : V → V → Type*}
local notation "L" => LoomNet M E

structure Ribbon (A B : LoomNet M E) where
  side (u) : Lacing (A.ob u) (B.ob u)
  comm {u v} (e : E u v) :
    (side u).hom.seq (B.run e) = (A.run e).seq (side v).hom

/-- Left run first. -/
@[instance_reducible]
def joint (A B : L) : L where
  ob u := (A.ob u).mul (B.ob u)
  run e := ((A.run e).wr _).seq ((B.run e).wl _)

@[instance_reducible]
def still (p : Batch M.N) : L where
  ob _ := p
  run _ := MX.id _ _

variable {A B C : LoomNet M E}

def Ribbon.symm (l : Ribbon A B) : Ribbon B A where
  side u := (l.side u).symm
  comm {u v} e := by
    change (l.side u).inv.seq _ = (B.run e).seq (l.side v).inv
    conv_lhs => rw [← MX.seq_id (A.run e), ← (l.side v).pos]
    rw [← MX.assoc (A.run e), ← l.comm, MX.assoc _ (B.run e), ← MX.assoc,
      (l.side u).neg, MX.id_seq]

def Ribbon.trans (l : Ribbon A B) (k : Ribbon B C) : Ribbon A C where
  side u := (l.side u).trans (k.side u)
  comm e := by
    dsimp only [Lacing.trans]
    rw [MX.assoc, k.comm, ← MX.assoc, l.comm, MX.assoc]

def Ribbon.head (l : Ribbon A B) (C : LoomNet M E) :
    Ribbon (A.joint C) (B.joint C) where
  side u := (l.side u).head _
  comm e := by
    dsimp only [joint,Lacing.head]
    rw [← MX.assoc, ← MX.wr_seq, l.comm, MX.wr_seq, MX.assoc, Lacing.past, MX.assoc]

def Ribbon.tail (l : Ribbon A B) (C : LoomNet M E) :
    Ribbon (C.joint A) (C.joint B) where
  side u := (l.side u).tail _
  comm e := by
    dsimp only [joint,Lacing.tail]
    rw [← MX.assoc, ← Lacing.before, MX.assoc, ← MX.wl_seq, l.comm, MX.wl_seq, MX.assoc]

def twist (A : L) (q) :
    Ribbon (A.joint (still q)) ((still q).joint A) where
  side _ := .of (.braid _ _)
  comm e := by
    dsimp only [Lacing.of,joint,still]
    rw [MX.wl_id, MX.wr_id, MX.id_seq, MX.seq_id, Rib.braid_left]

def fold (p q r) (d : Rib (Batch.mul p q) r) :
    Ribbon (joint (still p) (still q)) (still r : L) where
  side _ := .of d
  comm e := by
    dsimp only [joint,still]
    rw [MX.wl_id, MX.wr_id, MX.seq_id, MX.id_seq, MX.id_seq]


def rot (A B C : L) :
    Ribbon ((A.joint B).joint C) (A.joint (B.joint C)) where
  side _ := .of (.assoc _ _ _)
  comm e := by
    dsimp only [joint,Lacing.of]
    rw [← MX.assoc, Rib.assoc_left, MX.wl_seq, MX.wr_seq, MX.assoc, ← MX.assoc _ ((B.run e).wr _ |>.wl _),
      Rib.assoc_mid, MX.assoc _ (Rib.hom _), Rib.assoc_right]
    simp only [MX.assoc]


local infixl:70 "⋆" => joint

def zip (A B : L) (k) (C : L) :
    Ribbon (A⋆B ⋆ (still k⋆C)) (A⋆still k ⋆ (B⋆C)) :=
  (rot A B _).trans <|
  ((rot B (still k) C).symm.tail A).trans <|
  (((twist B k).head C).tail A).trans <|
  ((rot (still k) B C).tail A).trans
  (rot _ _ _).symm

def reflow (a b c u) (d : Rib (Batch.mul a b) c)
    (S X Y : L) :
    Ribbon ((still a⋆S)⋆X ⋆ ((still b⋆still u)⋆Y))
      (still c⋆(S⋆still u) ⋆ (X⋆Y)) :=
  ((rot (still a) S X).head _).trans <|
  ((rot (still b) (still u) Y).tail _).trans <|
  (zip _ _ b _).trans <|
  ((fold a b c d).head _).trans <|
  ((zip S X u Y).tail (still c)).trans
  (rot _ _ _).symm

end LoomNet
end OAI.NumberTheory.Langlands.LatticeModifications.Rees
