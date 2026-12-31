module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Row
public import OAI.NumberTheory.Langlands.DG.PostWhisk
public import OAI.NumberTheory.Langlands.DG.DMapH

/-!
# Enhanced Rows
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

open CategoryTheory DG

/-- An enhanced row or coupon. -/
abbrev Nick (M : Type) (X Y : DGCat.{0}) := Row M (Enh X Y)

variable {M : Type} {X Y Z X' Y' : DGCat.{0}}

namespace Nick

@[instance_reducible]
def pre (a : Nick M X Y) (f : Enh Z X) : Nick M Z Y :=
  ⟨a.src.comp f, a.tgt.comp f, fun m => preMap f (a.cash m)⟩

@[instance_reducible]
def post (a : Nick M X Y) (f : Enh Y Z) : Nick M X Z :=
  ⟨f.comp a.src, f.comp a.tgt, fun m => postMap f (a.cash m)⟩

@[instance_reducible]
def eval (a : Nick M X Y) (v : X.Obj) : Row M Y.Obj :=
  ⟨a.src.ob v, a.tgt.ob v, fun m => atV (a.cash m) v⟩

@[instance_reducible]
def amplify (a : Nick M X Y) (K : Shape) : Nick M (K ⤇ X) (K ⤇ Y) :=
  ⟨a.src.post K, a.tgt.post K, fun m => post2 K (a.cash m)⟩

/-- Enhanced commutation with DMaps. -/
def Square (a : Nick M X Y) (b : Nick M X' Y') (f : X ⟶ X') (g : Y ⟶ Y') : Prop :=
  Nonempty (a.post g.rep ≅ b.pre f.rep)

end Nick

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
