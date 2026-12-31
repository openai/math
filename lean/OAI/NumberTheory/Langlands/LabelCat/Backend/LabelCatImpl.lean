module

public import OAI.NumberTheory.Langlands.LabelCat.Backend.Packet.LabelCatPacket

/-!
# Labelled category implementation

Embed atoms as singletons; induct on purity to construct packets, i.e.
canonical isomorphisms to singletons (over different shapes).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LabelCat.Backend

universe u v w
open scoped Ac SG


variable {C : Ac} [Tensor C] {G : SG}

def emb (A : C) (s : G) : Mat.cat C G :=
  Dot.obj ⟨.atom, ⟨A, s⟩⟩

def shape {A s} (a : Expr C G A s) : UnitShape :=
  Expr.rec (motive := fun _ _ _ => UnitShape) .atom .atom
    (fun _ _ => .atom) (fun _ _ _ _ => .atom) (fun _ _ => UnitShape.prod) a

def dot {A s} (a : Expr C G A s) : Dot C G :=
  ⟨shape a, ⟨A,s⟩⟩

def normalize {A s} (a : Expr C G A s) : a.IsPure → IsoA (a.eval emb) (dot a).obj :=
  Expr.rec (motive := fun _ _ x => x.IsPure → IsoA (x.eval emb) (dot x).obj)
    (fun h => by simp [Expr.IsPure] at h)
    (fun _ => .refl _)
    (fun _ _ _ => .refl _)
    (fun x y f g h => by
      rw [Expr.IsPure] at h
      exact (bip.iso (f h.1) (g h.2.1)).trans (Dot.pack (dot x) (dot y) (.link h.2.2)))
    (fun _ _ f g h => by
      rw [Expr.IsPure] at h
      exact (f h.1).tensor (g h.2)) a

def packet {A s} (a : Expr C G A s) (h : a.IsPure) : Packet C G :=
  ⟨_, _, normalize a h⟩

def impl (C : Ac) [Tensor C] (G : SG) : LabelCat C G where
  D := Mat.cat C G
  emb := emb
  decodeAux a b ha hb := Packet.dec (packet a ha) (packet b hb)


local notation "L" => impl C G

def norm (X : (L).cat) (h : (L).Pure X) : Packet C G := packet X.expr h

instance : (L).Law where
  aid_eq {X} h := Packet.s_id (norm X h)
  single_seq {X Y Z} hx hy hz g f g' f' :=
    Packet.s_seq (norm X hx) (norm Y hy) (norm Z hz) g f g' f'
  single_tensor {X X' Y Y'} hx hx' hy hy' g f g' f' :=
    Packet.s_mul (norm X hx) (norm X' hx') (norm Y hy) (norm Y' hy') g f g' f'
  assoc_eq {X Y Z} hx hy hz := Packet.s_assoc (norm X hx) (norm Y hy) (norm Z hz)
  braid_eq {X Y} hx hy := Packet.s_braid (norm X hx) (norm Y hy)
  lunit_eq {X} hx := Packet.s_lUnit (norm X hx)
  runit_eq {X} hx := Packet.s_rUnit (norm X hx)
  fst_eq {X Y} hx hy h := Packet.s_fst (norm X hx) (norm Y hy) (.link h)
  snd_eq {X Y} hx hy h := Packet.s_snd (norm X hx) (norm Y hy) (.link h)
  inl_eq {X Y} hx hy h := Packet.s_inl (norm X hx) (norm Y hy) (.link h)
  inr_eq {X Y} hx hy h := by
    rw [← GA.inv_link h]
    exact Packet.s_inr (norm X hx) (norm Y hy) (.link h)

end OAI.NumberTheory.Langlands.LabelCat.Backend
