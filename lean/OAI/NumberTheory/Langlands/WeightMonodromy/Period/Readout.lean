module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Vision
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Army
import OAI.NumberTheory.Langlands.EN.Patchbay.Chart

/-!
# Reading true page dyads
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open EN Sight
open BTProb Patchbay

variable {r : Run}

namespace Dyad
variable {M : ℕ → Type} (q : Dyad r M)

abbrev labLeft {X Y Z : Type} [Nonempty X] [Finite X] (e : X ≃ Y × Z) : Lab finiteKit :=
  letI : Nonempty Z := ⟨(e Classical.ofNonempty).2⟩
  letI : Nonempty Y := ⟨(e Classical.ofNonempty).1⟩
  letI : Finite Y := Finite.of_surjective _ (Prod.fst_surjective.comp e.surjective)
  Lab.ofFinite Y

abbrev leftLab (i) (m : M i) := labLeft (q.read i m)

def piece (i) (m : M i) : Piece (Lab.ofFinite (r.Page i)) (q.leftLab i m) :=
  ⟨labLeft ((q.read i m).trans (.prodComm ..)), ⟨q.read i m, trivial⟩⟩

end Dyad

namespace Bay.Vision

open Langlands

variable [Env] {b : Bay r} {A : r.Patrol}
  (v : b.Vision A) (s : b.Routing A.passive)

def chart (a : Polarity) (q : Dyad r b.Mark) : Train b A :=
  fun i m => ⟨fun t => readLine _ (q.piece i m) (a.time t), (A i).solid.isBTRay a _⟩

variable [SortTheorem] [UltraResults] [CutRepAPI] [PatchTheorem] [PigmentTheorem]

theorem pay_chart (a) (q : Dyad r b.Mark) (k : Spool)
    (h : IsIdempotentElem (q.mat ((v.story s).post k))) :
    v.Paid k a (q.mat ((v.story s).post k)) (chart a q) := by
  apply pay _ _ _ _ h.vreg
  intro p t ht
  have w := (v.page k).writes_square b.Mark v.path p (1 - q.sq)
  rw [map_sub, Postal.square_one, map_sub, map_one] at w
  exact rep_poles_chart _ (v.page k).Y (C := fun i => q.leftLab i (p i))
    (fun i => q.piece i (p i)) (h.map ((v.page k).watch b.Mark p))
    ((v.page k).writes_square b.Mark v.path p q.sq) w
    (.of_forall fun _ => q.left _ _) (.of_forall fun _ => q.right _ _) a ht

theorem verse {R : b.Radio} (hr : Hears A s R) : (v.story s).Verse R where
  dyad k θ hd q h := by
    constructor
    · exact (v.read s k θ .pos _).trans (hr .pos hd q.piece _ (v.pay_chart s .pos q k h))
    · exact (v.read s k θ .neg _).trans (hr .neg hd q.piece _ (v.pay_chart s .neg q k h))

end Bay.Vision
end OAI.NumberTheory.Langlands.WeightMonodromy.Period
