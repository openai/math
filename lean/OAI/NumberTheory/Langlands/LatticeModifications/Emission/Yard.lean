module

public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Patch.Fare
public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionCanopy
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Walk
public import OAI.NumberTheory.Langlands.LatticeModifications.Crossing

/-!
# A comparison yard

Drawing two cuts eliminates the need to compare noncanonical accelerations
at the two poses. Ratios needn't be one.
-/

@[expose] public noncomputable section
open CategoryTheory Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open Supply Travel
open scoped Ac

variable {K : Ac.{0}} [Tensor K] 
variable {I : Type} {U : UFrame I} {β : TempoBand U} {S T : Theme I}
variable {x : Years K S} {p : x.Buttons} {y : Years K T} {q : y.Buttons}
  {s : ℕ → ℕ} {g F : Face} {A : S.Patch} {B B' : T.Patch}


open scoped Classical

abbrev drawn (w : S.Records → T.Records) (i : S.Pad U) : T.Pad U :=
  ⟨i.pal, i.tempo, i.name, w i.data⟩


structure Cut (x : Years K S) (y : Years K T) (β : TempoBand U)
    (p : x.Buttons) (q : y.Buttons) (s : ℕ → ℕ) (A : S.Patch) (B : T.Patch) (g F : Face)
    (w : S.Records → T.Records) : Prop where
  base : x.Ground β p s A g F
  ground : y.Ground β q s B g F
  ok {d m} : β.Over d F → A.OK d m → B.OK d (w m)
  same {d : Deck U} {m n} : d.Valid → Theme.Agree d m n → Theme.Agree d (w m) (w n)

structure Yard (x : Years K S) (y : Years K T) (β : TempoBand U)
    (p : x.Buttons) (q : y.Buttons) (s : ℕ → ℕ)
    (A : S.Patch) (B B' : T.Patch) (g F : Face)
    (w w' : S.Records → T.Records) (r : ℝ) : Prop where
  left : Cut x y β p q s A B g F w
  right : Cut x y β p q s A B' g F w'
  match_up (d : Deck U) (m) : Theme.Agree d (w m) (w' m)
  fare : B.Fare B' U g r

variable {w w' : S.Records → T.Records} {i j : S.Pad U} {r : ℝ}

lemma Years.Ground.pair {m} (h : x.Ground β p s A g F) (t : A.Tile β g F i j m) :
    β.Over {i.card,j.card} F :=
  (h.era.under t.station.toLayout).mono t.tgt.pal.2

namespace Cut
variable (h : Cut x y β p q s A B g F w)
include h

lemma fits (hi : A.Fits β g F i) : B.Fits β g F (drawn w i) :=
  Theme.Patch.fits hi.pal hi.in_time (h.ok (h.base.over hi) hi.works)

lemma tile [Theme.GrowLaw] {m} (t : A.Tile β g F i j m) :
    B.Tile β g F (drawn w i) (drawn w j) (w m) :=
  let l : ((B.sector U g F).zone β).Link (drawn w i) (drawn w j) :=
    ⟨h.fits t.src,h.fits t.tgt,t.step,t.pal,t.ne⟩
  ⟨l,⟨h.ground.era.valid.pair_layout l,h.ok (h.base.pair t) t.station.works⟩,
    h.same t.src.valid t.agree₁,
    h.same t.tgt.valid t.agree₂⟩

end Cut

namespace Yard
variable (h : Yard x y β p q s A B B' g F w w' r)
include h

lemma aug {d m} (v : β.Over d F) (k : A.OK d m) :
    Theme.Records.Augment U g (w m) g (w' m) r :=
  (h.left.ok v k).augments (h.right.ok v k) v.valid (fun _ a => a) rfl (fun _ a => a)
    (h.match_up d m) h.fare.pos (h.fare.rate d)

lemma incl (hi : A.Fits β g F i) :
    y.Incl U q s g (w i.data) (w' i.data) r :=
  ⟨h.left.ground.grown (h.left.fits hi), h.right.ground.grown (h.right.fits hi),
    h.aug (h.left.base.over hi) hi.works⟩

end Yard
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
