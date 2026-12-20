module
public import OAI.NumberTheory.RankCircuits.HX.Image

/-!
# Finite rows (for rectangular mask prices)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.SaleRow

open NSA HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ} {w : κ.Wire}
  {n : ℕ} {X Y Z : C.Obj}

/-- Tuples of arity n+1. -/
def cord (w : κ.Wire) : ℕ → κ.Wire
  | 0 => w
  | n+1 => Knobs.prod w (cord w n)

def zips (U : C.Zone w) : ∀ n, C.Zone (cord w n)
  | 0 => U
  | n+1 => U.prod (zips U n)

theorem zips_mono {U V : C.Zone w} (h : U ≤ V) :
    ∀ n, zips U n ≤ zips V n
  | 0 => h
  | n+1 => by
    intro _ _ hmem
    obtain ⟨a,b⟩ := Zone.mem_prod.mp hmem
    exact Zone.mem_prod.mpr ⟨h a,zips_mono h n b⟩

def tuple (n : ℕ) (X : C.Obj) : C.Obj where
  wire := cord X.wire n
  num := zips X.num n
  den := zips X.den n
  le := zips_mono X.le n

theorem tuple_zero : tuple 0 X = X := rfl

theorem tuple_succ : tuple (n+1) X = (X ×ₕ tuple n X) := rfl

def cut (n : ℕ) (U : X.Sub) : (tuple n X).Sub where
  zone := zips U.zone n
  lo := zips_mono U.lo n
  hi := zips_mono U.hi n

/-- Horizontal row of maps. -/
def stripe : {n : ℕ} → (Fin (n+1) → (X ⟶ₕ Y)) → (tuple n X ⟶ₕ Y)
  | 0, f => f 0
  | _+1, f => (f 0).copair (stripe (fun i => f i.succ))

def block : (n : ℕ) → (X ⟶ₕ Y) → (tuple n X ⟶ₕ tuple n Y)
  | 0, f => f
  | n+1, f => f.prod (block n f)

theorem comp_stripe (g : Y ⟶ₕ Z) (f : Fin (n+1) → (X ⟶ₕ Y)) :
    g.comp (stripe f) = stripe (fun i => g.comp (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change g.comp ((f 0).copair (stripe (fun i => f i.succ))) =
      (g.comp (f 0)).copair (stripe (fun i => g.comp (f i.succ)))
    rw [← ih]
    ext; simp

theorem stripe_block (g : Fin (n+1) → (Y ⟶ₕ Z)) (f : X ⟶ₕ Y) :
    (stripe g).comp (block n f) = stripe (fun i => (g i).comp f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((g 0).copair (stripe (fun i => g i.succ))).comp (f.prod (block n f)) =
      ((g 0).comp f).copair (stripe (fun i => (g i.succ).comp f))
    rw [← ih]
    ext; simp

end OAI.NumberTheory.RankCircuits.Square.SaleRow
