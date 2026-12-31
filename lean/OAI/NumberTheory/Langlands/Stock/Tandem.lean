module

public import OAI.NumberTheory.Langlands.Stock.Wired
public import OAI.NumberTheory.Langlands.BiAF
import OAI.NumberTheory.Langlands.Active.ActiveMore

/-!
Exterior tensor after routing into disjoint reserves.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Stock

open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} (W : Stock K S)

@[ext]
structure Tandem (S : Store) where
  l : S.Move
  r : S.Move
  apart : Disjoint (S.act l ⊤) (S.act r ⊤)

namespace Tandem

def flip (p : Tandem S) : Tandem S := ⟨p.r,p.l,p.apart.symm⟩

structure Diamond (p q r s : Tandem S) : Prop where
  left : q.l * p.l = s.l
  center : q.l * p.r = s.r * r.l
  right : q.r = s.r * r.r

end Tandem

variable {X X' X'' Y Y' Y'' Z Z' : K}

/-- Routed product, active arrow version. -/
def join (p : Tandem S) (f : W.arr X X') (g : W.arr Y Y') :
    W.arr (X ⊗ₒ Y) (X' ⊗ₒ Y') :=
  W.A.map (W.stored.move p.l f) (W.stored.move p.r g)

theorem join_seq (p) (f : W.arr X X') (f' : W.arr X' X'')
    (g : W.arr Y Y') (g' : W.arr Y' Y'') :
    W.join p (f ≫ₐ f') (g ≫ₐ g') = W.join p f g ≫ₐ W.join p f' g' := by
  unfold join
  rw [Stored.move_seq,Stored.move_seq,W.A.map_seq]
  exact W.stored.commute_move p.apart ..

theorem add_join (p) (f f' : W.arr X X') (g : W.arr Y Y') :
    W.join p (f + f') g = W.join p f g + W.join p f' g := by
  simp only [join,Stored.move_add,Active.map,Active.wr_add,Mor.add_seq]

theorem join_add (p) (f : W.arr X X') (g g' : W.arr Y Y') :
    W.join p f (g + g') = W.join p f g + W.join p f g' := by
  simp only [join,Stored.move_add,Active.map,Active.wl_add,Mor.seq_add]

theorem join_passive (p) (f : Mor X X') (g : Mor Y Y') :
    W.join p (W.F.map f) (W.F.map g) = W.F.map (f ⊗ₐ g) := by
  rw [join,Stored.move_passive,Stored.move_passive,W.A.map_passive]

theorem join_aid (p) (f : W.arr X X') (Y) :
    W.join p f (aid (W.F Y)) = W.A.wr (W.stored.move p.l f) Y := by
  rw [join,Stored.move_aid,W.A.map_aid]

theorem aid_join (p) (X) (g : W.arr Y Y') :
    W.join p (aid (W.F X)) g = W.A.wl X (W.stored.move p.r g) := by
  rw [join,Stored.move_aid,W.A.aid_map]

theorem join_braid (p) (f : W.arr X X') (g : W.arr Y Y') :
    W.join p f g ≫ₐ W.F.map (tBraid _ _).hom =
    W.F.map (tBraid _ _).hom ≫ₐ W.join p.flip g f :=
  (W.stored.commute_move p.apart f g).braid

theorem join_assoc {p q r s} (d : Tandem.Diamond p q r s)
    (f : W.arr X X') (g : W.arr Y Y') (h : W.arr Z Z') :
    W.join q (W.join p f g) h ≫ₐ W.F.map (tAssoc _ _ _).hom =
    W.F.map (tAssoc _ _ _).hom ≫ₐ W.join s f (W.join r g h) := by
  unfold join
  rw [Stored.move_map,Stored.move_map,W.A.map_assoc]
  simp only [← Stored.move_mul,d.left,d.center,d.right]

theorem join_id (p) (X Y) : W.join p (aid (W.F X)) (aid (W.F Y)) = aid _ := by
  rw [join_aid,Stored.move_aid,W.A.wr_aid]

/-- Routed tensor bifunctor. -/
@[instance_reducible]
def pair (p : Tandem S) : BiAF W.wired W.wired W.wired where
  obj X Y := W.on (W.off X ⊗ₒ W.off Y)
  map f g := W.join p (W.realize.map f) (W.realize.map g)
  map_aid X Y := W.join_id p (W.off X) (W.off Y)
  map_seq f f' g g' :=
    W.join_seq p (W.realize.map f) (W.realize.map f') (W.realize.map g) (W.realize.map g')
  add_map f f' g := W.add_join p (W.realize.map f) (W.realize.map f') (W.realize.map g)
  map_add f g g' := W.join_add p (W.realize.map f) (W.realize.map g) (W.realize.map g')

theorem pair_passive (p) (f : Mor X X') (g : Mor Y Y') :
    (W.pair p).map (W.on.map f) (W.on.map g) = W.on.map (f ⊗ₐ g) :=
  W.join_passive p f g

variable [W.Sound]

theorem len_pair (p) (X Y : W.wired) :
    len _ (W.pair p X Y) = len _ X * len _ Y := by
  rw [W.len_wired,W.len_wired,W.len_wired]
  exact W.port.rank_tensor (W.off X) (W.off Y)

theorem pair_left_scales (p) (X : W.wired) : ((W.pair p).left X).Scales (len _ X) :=
  ⟨W.exact_wired _, W.len_pair p X, (len _).nonneg X⟩

theorem pair_right_scales (p) (Y : W.wired) : ((W.pair p).right Y).Scales (len _ Y) :=
  ⟨W.exact_wired _, fun X => (W.len_pair p X Y).trans (mul_comm ..), (len _).nonneg Y⟩

end OAI.NumberTheory.Langlands.Stock
