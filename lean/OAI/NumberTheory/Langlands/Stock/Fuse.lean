module

public import OAI.NumberTheory.Langlands.Stock.Wired

/-!
# Maps between active categories with common wires

No assumption about storage compatibility.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Stock

open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} (W : Stock K S)

variable {U : Store} (V : Stock K U)

/-- An extension across reserves (or just a renaming). -/
@[ext]
structure Fuse where
  map {X Y} : W.arr X Y → V.arr X Y
  map_seq {X Y Z} (f : W.arr X Y) (g : W.arr Y Z) :
    map (f ≫ₐ g) = map f ≫ₐ map g
  map_add {X Y} (f g : W.arr X Y) :
    map (f + g) = map f + map g
  passive {X Y} (f : Mor X Y) : map (W.F.map f) = V.F.map f
  map_wr {X Y} (f : W.arr X Y) Z : map (W.A.wr f Z) = V.A.wr (map f) Z
  rank (X) : W.rank X = V.rank X

def moving (m : S.Move) : W.Fuse W where
  map := W.stored.move m
  map_seq := W.stored.move_seq m
  map_add := W.stored.move_add m
  passive := W.stored.move_passive m
  map_wr := W.stored.move_wr m
  rank _ := rfl

namespace Fuse

def id : W.Fuse W := ⟨fun f => f, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
  fun _ _ => rfl, fun _ => rfl⟩

variable {W V} (σ : W.Fuse V) {X X' Y Y' : K}

attribute [simp] map_add map_seq passive map_wr

def seq {U' : Store} {V' : Stock K U'} (τ : V.Fuse V') : W.Fuse V' where
  map f := τ.map (σ.map f)
  map_seq := by simp
  map_add := by simp
  passive := by simp
  map_wr := by simp
  rank X := (σ.rank X).trans (τ.rank X)

theorem seq_map {U' : Store} {V' : Stock K U'} (τ : V.Fuse V') (f : W.arr X Y) :
    (σ.seq τ).map f = τ.map (σ.map f) := rfl

@[simp] theorem map_wl (X) (g : W.arr Y Y') :
    σ.map (W.A.wl X g) = V.A.wl X (σ.map g) := by
  simp only [Active.wl,map_seq,passive,map_wr]

theorem map_map (f : W.arr X X') (g : W.arr Y Y') :
    σ.map (W.A.map f g) = V.A.map (σ.map f) (σ.map g) := by
  simp only [Active.map,map_seq,map_wl,map_wr]

@[simp] theorem map_aid (X) : σ.map (aid (W.F X)) = aid _ := by
  rw [← W.F.map_aid, passive, V.F.map_aid]

@[instance_reducible] def act : AF W.wired V.wired where
  obj X := V.on (W.off X)
  map f := σ.map (W.realize.map f)
  map_aid X := σ.map_aid (W.off X)
  map_seq f g := σ.map_seq (W.realize.map f) (W.realize.map g)
  map_add f g := σ.map_add (W.realize.map f) (W.realize.map g)

theorem scales [W.Sound] [V.Sound] : σ.act.Scales 1 :=
  AF.scales_one_iff.mpr ⟨W.exact_wired _, fun X => by
    rw [len_wired,len_wired]; exact (σ.rank (W.off X)).symm⟩

theorem act_passive (f : Mor X Y) : σ.act.map (W.on.map f) = V.on.map f := σ.passive f

def ofEmb (e : W.port.Emb V.port) : W.Fuse V where
  map := e.map
  map_add := e.hom.mapWire_add
  map_seq := e.map_seq
  passive := e.map_map
  map_wr := e.map_wr
  rank := e.asSpec.rank_eq

end Fuse
end OAI.NumberTheory.Langlands.Stock
