module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Cashmere
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ChangeLaw.Change
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pattern

/-!
Shifting grids.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


section
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [ChartChow k]
    [ChartDimAPI k] [ECyAPI k] {X Y Z U V W : Space k} {a : V ⟶ U} {b : W ⟶ V} {c : W ⟶ U}
    {x : X ⟶ U} {y : Y ⟶ V} {z : Z ⟶ W} {p : Y ⟶ X} {q : Z ⟶ Y} {r : Z ⟶ X}
    {α : Op a} {β : Op b} {i j k' : ℤ}

lemma loom (s : IsPullback y p a x) (t : IsPullback z q b y) (d : q ≫ p = r)
    (e : b ≫ a = c) (st : IsPullback z r c x)
    (pa : PQPRep a) (ba : BRep a) (da : α.HasDegree (i-j))
    (bb : BRep b) (cb : Course β (k'-j))
    (cx : Charted X) (cy : Charted Y) (dy : DimLE Y j)
    (v : ECy X i) :
    ECy.cap ((α.thenAs β e).base st) k' v = ECy.cap (β.base t) k' (ECy.cap (α.base s) j v) := by
  rw [Op.thenAs_base _ _ ba bb s t d]
  exact ECy.cap_thenAs cx cy (cb.stays t cy) (pa.base s) (cb.base t).rep dy
    ((cb.dim_aboard t cy).2 dy) (da.base s) (by simpa using (cb.base t).degree) d v

end

namespace Shape
variable {R : Roster} (S : Shape R)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
    [ChartChow R.k] [Good (pt R.k)]
variable {a t m l n : ℕ} {X : Space R.k}

variable [ChartDimAPI R.k] [ECyAPI R.k] [CycleAPI R.k] [ChartNormalization R.k]
variable [S.River] [S.Tidy] [S.Hall]

variable [AngleLaw R] [S.Cashmere] [S.WeightLaw] [S.OrbitLaw]

lemma changeLaw : S.ChangeLaw := by
  constructor
  intro l l' _ _ f
  have c := River.forget f (S:=S)
  refine ⟨Cup.Tether.valid_op c.rep (S.forgetOp_degree f),
    fun s cx dx e => ((c.base s).dim cx (by omega)).2 dx,
    fun hx => hx.stable.preimage (S.forgetMap f), ?_⟩
  intro X Y x y p s hx hy v
  obtain ⟨m,n,_,h,g,e⟩ := Cashmere.bolts (S:=S) l'
  let u := g.trans h.le
  have t := pb.isPullback (S.forget u) y
  have st := t.paste_vert s
  have d : S.forget u ≫ S.forget f = S.forget (f.trans u) :=
    Space.hom_ext (fun _ x => forget_forget x u f)
  rw [d] at st
  have eq := loom s t rfl d st c.rep (S.sound_forget f).rep (S.forgetOp_degree f)
    (S.sound_forget u).rep (River.forget u) hx.charted hy.charted hy.dim v
  rw [S.forgetOp_comp] at eq
  rw [one_mul, pattern_unique hx (S.weight _) (e _ (f.trans g)),
    pattern_unique hy (S.weight _) (e _ g),
    opal_at h g hy t, opal_at h (f.trans g) hx st, eq]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
