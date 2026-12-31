module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Bay
public import OAI.NumberTheory.Langlands.AG.Cup.Tether.TetherComp
public import OAI.NumberTheory.Langlands.AG.MiniEtale.MiniEtaleTether
public import OAI.NumberTheory.Langlands.AG.AbsBox
public import OAI.NumberTheory.Langlands.LatticeModifications.Residual
import OAI.NumberTheory.Langlands.SpacePullback

/-!
# Layer geometry from raw strand geometry
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Brooke

class Sound (R : Roster) : Prop extends Bay R where
  point : DimLE (pt R.k) 0
  line_dim : DimLE R.line 1
  raw_dim (S : Shape R) (l : ℕ) [NeZero l] :
    DimLE (S.atlas l) (S.overhead l + S.dim)
  rect_dim {X Y W : Space R.k} {a : W ⟶ X} {b : W ⟶ Y}
    (s : Rect a b) (hx : Charted X) (hy : Charted Y)
    {n m : ℤ} (dx : DimLE X n) (dy : DimLE Y m) :
    DimLE W (n + m)
  room (S : Shape R) {l m : ℕ} [NeZero l] [NeZero m] (h : (m : ℕ∞) ≤ l) :
    Cup.Tether.Room (S.forget h) (S.overhead m - S.overhead l)

variable {R : Roster} {S : Shape R}

abbrev Strand (S : Shape R) (l : ℕ) := R.line ×ₛ S.atlas l

def origin (S : Shape R) (l : ℕ) : S.atlas l ⟶ Strand S l :=
  prod.lift (toPt _ ≫ R.origin) (𝟙 _)

lemma origin_pb (S : Shape R) (l : ℕ) :
    IsPullback (toPt _) (origin S l) R.origin (prod.fst ..) := by
  refine isPullback_of_app rfl ?_ ?_
  · intro A a b _ h
    exact congrArg Prod.snd h
  · intro A x y h
    exact ⟨y.2, rfl, Prod.ext h rfl⟩

lemma base_pb (O : Layer S) :
    IsPullback O.spIncl O.spBase O.forget (origin S O.level) := by
  refine isPullback_of_app ?_ (fun _ _ _ h _ => Subtype.ext h) ?_
  · exact hom_ext fun _ x => Prod.ext x.2 rfl
  · intro A x y h
    exact ⟨⟨x,congrArg Prod.fst h⟩,rfl,congrArg Prod.snd h⟩

lemma fibre_pb (O : Layer S) :
    IsPullback (toPt _) O.spIncl R.origin O.t :=
  (base_pb O).flip.paste_horiz (origin_pb ..)

lemma mini {O : Layer S} (ho : O.Valid) : MiniEtale O.forget :=
  fun _ _ hu => ⟨hu.1, ho.etale hu⟩

variable [ChartDimAPI R.k]

lemma rect_charted {X Y W : Space R.k} {a : W ⟶ X} {b : W ⟶ Y}
    (s : Rect a b) (hx : Charted X) (hy : Charted Y) : Charted W :=
  hx.pullback hy (PerfectQP.pt R.p).charted s

lemma pt_rep {X : Space R.k} (hx : PerfectQP X) : PQPRep (toPt X) :=
  hx.rep (PerfectQP.pt R.p).charted _

lemma rect_perfect {X Y W : Space R.k} {a : W ⟶ X} {b : W ⟶ Y}
    (s : Rect a b) (hx : PerfectQP X) (hy : PerfectQP Y) : PerfectQP W :=
  pt_rep hx s hy

variable [Sound R]

lemma strand_dim (S : Shape R) (l : ℕ) [NeZero l] :
    DimLE (Strand S l) (S.overhead l + S.dim + 1) :=
  Sound.rect_dim (prod.isPullback ..).flip (Bay.raw S l).charted Bay.line.charted
    (Sound.raw_dim S l) Sound.line_dim

variable {O : Layer S} [NeZero O.level]

lemma space_dim (ho : O.Valid) :
    DimLE O.space (S.overhead O.level + S.dim + 1) :=
  (mini ho).dimLE ho.charted (Bay.strand ..).charted (strand_dim ..)

lemma sp_charted (ho : O.Valid) : Charted O.sp :=
  ho.charted.pullback (Bay.raw S O.level).charted (Bay.strand ..).charted (base_pb O)

variable [MiniEtaleAPI R.k]

lemma sp_mini (ho : O.Valid) : MiniEtale O.spBase :=
  (mini ho).base ho.charted (Bay.strand ..).charted (Bay.raw ..).charted (base_pb O)

lemma sp_dim (ho : O.Valid) :
    DimLE O.sp (S.overhead O.level + S.dim) :=
  (sp_mini ho).dimLE (sp_charted ho) (Bay.raw ..).charted (Sound.raw_dim ..)

end Brooke
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
