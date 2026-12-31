module

public import OAI.NumberTheory.Langlands.Recording.Console.Patch
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Pairwise tensoring in chosen coordinates. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

variable {I : Type} {C : Ac.{0}} [Tensor C]
    {A B D E W V : Room I C}

abbrev Row (A B : Room I C) := (i : I) → Mor (A.left i) (B.left i)
abbrev Col (A B : Room I C) := (j : I) → Mor (A.right j) (B.right j)

def knot (A B : Room I C) (l : Row A B) (r : Col A B) : A.Arr B :=
  fun i j => l i ⊗ₐ r j

theorem knot_chain (l : Row A B) (r : Col A B) (l' : Row B D) (r' : Col B D) :
    knot A B l r ≫ₛ knot B D l' r' =
      knot A D (fun i => l i ≫ₐ l' i) (fun j => r j ≫ₐ r' j) :=
  funext fun _ => funext fun _ => tMap_seq_tMap ..

theorem knot_id (A : Room I C) :
    knot A A (fun _ => aid _) (fun _ => aid _) = A.id :=
  funext fun _ => funext fun _ => tMap_aid ..

structure Plug (A W B : Room I C) where
  left : ∀ i, IsoA (B.left i) (A.left i ⊗ₒ W.left i)
  right : ∀ i, IsoA (B.right i) (A.right i ⊗ₒ W.right i)

def plug (b : A.Boost) : Plug A b.extra b.target := ⟨b.left,b.right⟩

def blank (I : Type) (C : Ac.{0}) [Tensor C] : Room I C :=
  ⟨fun _ => tUnit _, fun _ => tUnit _⟩

def join (A W : Room I C) : Room I C :=
  ⟨fun i => A.left i ⊗ₒ W.left i, fun i => A.right i ⊗ₒ W.right i⟩

def fuse {X Y Z X' Y' Z' : C} (e : IsoA Z (X ⊗ₒ Y)) (e' : IsoA Z' (X' ⊗ₒ Y'))
    (f : Mor X X') (g : Mor Y Y') : Mor Z Z' :=
  e.hom ≫ₐ f ⊗ₐ g ≫ₐ e'.inv

@[simp] theorem fuse_id {X Y Z : C} (e : IsoA Z (X ⊗ₒ Y)) :
    fuse e e (aid X) (aid Y) = aid Z := by simp [fuse]

theorem fuse_seq {X Y Z X' Y' Z' X'' Y'' Z'' : C}
    (e : IsoA Z (X ⊗ₒ Y)) (e' : IsoA Z' (X' ⊗ₒ Y')) (e'' : IsoA Z'' (X'' ⊗ₒ Y''))
    (f g f' g') :
    fuse e e' f g ≫ₐ fuse e' e'' f' g' = fuse e e'' (f ≫ₐ f') (g ≫ₐ g') := by
  simp [fuse, ← tMap_seq_tMap]

namespace Plug

variable (p : Plug A W B) (q : Plug D V E)

def dry (A : Room I C) : Plug A (blank I C) A :=
  ⟨fun _ => (tRUnit _).symm, fun _ => (tRUnit _).symm⟩

def cast (A W : Room I C) : Plug A W (join A W) :=
  ⟨fun _ => .refl _,fun _ => .refl _⟩

def boost : A.Boost := ⟨B,W,p.left,p.right⟩

def pair (i j) : IsoA (B.pair i j) (A.pair i j ⊗ₒ W.pair i j) := p.boost.pairIso ..

def send (f : A.Arr D) (g : W.Arr V) : B.Arr E :=
  fun i j => fuse (p.pair i j) (q.pair i j) (f i j) (g i j)

@[simp] theorem send_id : p.send p A.id W.id = B.id :=
  funext fun _ => funext fun _ => fuse_id _

theorem send_chain {H U F} (r : Plug H U F) (f g f' g') :
    p.send q f g ≫ₛ q.send r f' g' = p.send r (f ≫ₛ f') (g ≫ₛ g') :=
  funext fun _ => funext fun _ => fuse_seq ..

theorem send_knot (a r a' r') :
    p.send q (knot _ _ a r) (knot _ _ a' r') = knot _ _
      (fun i => fuse (p.left i) (q.left i) (a i) (a' i))
      (fun j => fuse (p.right j) (q.right j) (r j) (r' j)) := by
  funext i j
  unfold send knot pair fuse Room.Boost.pairIso boost tInterchange
  dsimp only
  strings

def patch (q : Plug D W E) (f : A.Arr D) : B.Arr E := p.send q f W.id

theorem dry_patch (f : A.Arr D) : (dry A).patch (dry D) f = f := by
  funext i j
  unfold patch send pair Room.id fuse Room.Boost.pairIso boost tInterchange dry
  dsimp only
  strings

@[simp] theorem patch_id : p.patch p A.id = B.id := p.send_id

theorem patch_chain {H F} (q : Plug D W E) (r : Plug H W F) (f g) :
    p.patch q f ≫ₛ q.patch r g = p.patch r (f ≫ₛ g) := by
  simp [patch,send_chain]

theorem patch_knot (q : Plug D W E) (a r) :
    p.patch q (knot A D a r) =
      knot _ _ (fun i => fuse (p.left i) (q.left i) (a i) (aid _))
        (fun j => fuse (p.right j) (q.right j) (r j) (aid _)) := by
  rw [patch, ← knot_id, send_knot]

theorem patch_add (q : Plug D W E) (f g) :
    p.patch q (f + g) = p.patch q f + p.patch q g := by
  funext i j
  simp [patch,send,fuse,add_tMap,Mor.seq_add,Mor.add_seq]

theorem patch_sum {J : Type} (q : Plug D W E) (s : Finset J) (f : J → A.Arr D) :
    p.patch q (∑ j ∈ s, f j) = ∑ j ∈ s, p.patch q (f j) :=
  map_sum (AddMonoidHom.mk' _ (p.patch_add q)) f s

include p in
theorem pos [Abel C] [Measured C] [TensorMeasured C] (h : A.Pos) (hw : W.Pos) : B.Pos := by
  constructor
  · intro i
    rw [(len C).iso (p.left i), len_tObj]
    exact mul_pos (h.1 i) (hw.1 i)
  · intro i
    rw [(len C).iso (p.right i), len_tObj]
    exact mul_pos (h.2 i) (hw.2 i)

end Plug

end OAI.NumberTheory.Langlands.Recording.Console
