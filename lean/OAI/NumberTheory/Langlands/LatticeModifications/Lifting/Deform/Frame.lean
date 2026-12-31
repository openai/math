module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Deform.Push
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cell.CellBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Kernel

/-!
# From a differential to the Kronecker frame
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

namespace Deform

open ActionA Wk Kronecker

variable {A H : Ac.{0}} [Tensor A] {T : ActionA H A} {ι : Type}

variable {C : Ac.{0}} {S : ActionA C A}

def toBiAI (V : Wk S T) : BiAI (T.pre (af V) (AF.id A)) (S.post (af V)) :=
  ⟨move V, square V⟩

variable [Abel H]

/-- A pair and differential. -/
structure Input (S : ActionA C A) (T : ActionA H A) where
  V : Wk S T
  W : Wk S T
  d : Differential (af V) (af W)
  respects : d.Respects S T (toBiAI V) (toBiAI W)

namespace Input

variable (r : Input S T)

section
variable {D : Ac.{0}} {U : ActionA D A} {F G : Wk U S} (m : Mor F G)

/-- Presentations on the restrictions to a diagram m. -/
@[instance_reducible]
def ker : Ker ((post r.V).map m) where
  atX X :=
    let c := r.d.app (app m X)
    ⟨c.K, c.i, c.mono, c.ker⟩

@[instance_reducible]
def coker : Coker ((post r.W).map m) where
  atX X :=
    let c := r.d.app (app m X)
    ⟨c.Q, c.p, c.epi, c.coker⟩

theorem spec (X : D) (a : A)
    {P : H} {x y} (h : (r.d.app (app m X)).Spec (P := P) x y) :
    (r.d.app (app m (U X a))).Spec
      (T.map x (aid a) ≫ₐ (move (post r.V F) X a).hom)
      (T.map y (aid a) ≫ₐ (move (post r.W G) X a).hom) := by
  have e := r.d.natural (over m X a) (r.respects a _ h)
  rw [Mor.seq_assoc, Mor.seq_assoc] at e
  exact e

/-- The differential on restrictions is a map of weak functors. -/
def edgeDiff (b : Flat T) :
    Mor ((r.ker m).obj b) ((r.coker m).obj b) :=
  Wk.mk (fun X => (r.d.app (app m X)).d)
    (fun f => (Cell.natural _ _
      (fun e => r.d.natural (nat m f).symm e)
      (nat ((r.ker m).incl b) f) (nat ((r.coker m).proj b) f).symm).symm)
    (fun X a => Cell.natural_map _ _ (T.right a) (fun _ => (b a).map_epic)
      (fun e => r.spec m X a e)
      (over ((r.ker m).incl b) X a).symm (over ((r.coker m).proj b) X a))

end

variable [Fintype ι] {X : Strict S}

def frame (b : Flat T) (a : ι → Mor X X) : Frame ι T where
  F := post r.V X
  G := post r.W X
  f i := (post r.V).map (a i)
  g i := (post r.W).map (a i)
  P := (r.ker (pencil a)).obj b
  Q := (r.coker (pencil a)).obj b
  i := (r.ker (pencil a)).incl b
  q := (r.coker (pencil a)).proj b
  mono D := (r.d.app (app (pencil a) D)).mono
  epi D := (r.d.app (app (pencil a) D)).epi
  ker D := by rw [pencil_post]; exact (r.d.app (app (pencil a) D)).ker
  coker D := by rw [pencil_post]; exact (r.d.app (app (pencil a) D)).coker
  d := r.edgeDiff (pencil a) b

theorem rk_frame [Measured H] (b : Flat T) (a : ι → Mor X X) (D) :
    (r.frame b a).rk D = r.d.rank (app (pencil a) D) := by
  dsimp only [frame, Frame.rk]
  rw [pencil_post, pencil_post]
  rfl

end Input

end Deform
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
