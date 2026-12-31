module

public import OAI.NumberTheory.Langlands.AG.Affine
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Job.Grip
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Delta
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.AmpleAPI

/-!
# Normalizing modest lifts and pullbacks
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

open _root_.CategoryTheory AG Space Job

variable {G : Ground}

variable {X : Job G} {Z Y : X.Lift}

/-- Refines Z by a noble lift and receives maps from all clean objects. -/
structure Basin (Z Y : X.Lift) (g : Y.space ⟶ Z.space) : Prop where
  noble : Y.Noble
  over : g ≫ Z.map = Y.map
  lift {W : Job G} (w : W.Clean) {f} (h : W.param.Away Z.job.param f) :
    ∃ k, k ≫ g = f

def Wash (G : Ground) : Prop :=
  ∀ (X : Job G), X.Clean → ∀ Z : X.Lift, Z.Modest →
    ∃ Y g, Basin Z Y g ∧ IntegralMap g

lemma modest_grip (z : Z.Modest) : Z.Grip := ⟨z.proper.separated,z.iso⟩

variable [ChartedAPI G.k]

lemma thin (x : X.Clean) : X.Thin := ⟨x.charted.reduced,x.dense⟩

namespace Basin

variable {g : Y.space ⟶ Z.space} (b : Basin Z Y g)
include b

omit [ChartedAPI G.k] in
lemma away : Y.job.param.Away Z.job.param g :=
  Job.away_of_t _ _ _ (by
    change g ≫ Z.map ≫ X.t = Y.map ≫ X.t
    rw [← Category.assoc,b.over])

lemma trivial {a} (h : a ≫ g = g) : a = 𝟙 _ := by
  refine b.noble.grip.unique (thin b.noble.toClean) Y.away ?_ rfl
  rw [← b.over,← Category.assoc,h]

lemma integral (l : Wash G) (x : X.Clean) (z : Z.Modest) : IntegralMap g := by
  obtain ⟨W,m,c,i⟩ := l X x Z z
  obtain ⟨a,ea⟩ := c.lift b.noble.toClean b.away
  obtain ⟨d,ed⟩ := b.lift c.noble.toClean c.away
  have : IsIso a :=
    ⟨d, b.trivial (by rw [Category.assoc,ed,ea]),
      c.trivial (by rw [Category.assoc,ea,ed])⟩
  rw [← ea]
  exact (IntegralMap.of_isIso a).comp i

end Basin

section Square
variable {X' : Job G} {Y' : X'.Lift} {f : X.space ⟶ X'.space}

abbrev pond (Y' : X'.Lift) (f : X.space ⟶ X'.space) : X.Lift :=
  ⟨_, pb.fst f Y'.map⟩

variable (x : X.Clean) (x' : X'.Clean) (y' : Y'.Modest)
  (a : X.param.Away X'.param f)
include x x' y' a

lemma pond_modest : (pond Y' f).Modest := by
  have sq := pb.isPullback f Y'.map
  let U := pond Y' f
  obtain ⟨L,hL⟩ := y'.ample
  have s : U.job.param.Away Y'.job.param (pb.snd f Y'.map) :=
    Job.away_of_square a sq.w.symm
  refine ⟨x.charted.pullback y'.charted x'.charted sq, y'.proper.base sq.flip,
    (y'.iso.base sq.flip).mono (Job.away_nz a), ?_⟩
  exact ⟨L.pull (GD.fromDiscrete _ _) s,hL.base sq.flip⟩

lemma pond_pull (l : Wash G) : ∃ Y g, Lift.Noble Y ∧ Pulled f Y Y' g := by
  obtain ⟨Y,c,b,-⟩ := l X x _ (pond_modest x x' y' a)
  have e : c ≫ pb.fst f Y'.map = Y.map := b.over
  refine ⟨Y,c ≫ pb.snd .., b.noble,
    by rw [Category.assoc,← pb.condition, ← Category.assoc,e], ?_⟩
  intro W w u v h sq
  have ha : W.param.Away (pond Y' f).job.param (pb.lift u v sq.symm) :=
    fun _ _ => h _
  obtain ⟨k,hk⟩ := b.lift w ha
  exact ⟨k, by rw [← e, ← Category.assoc,hk]; rfl⟩

lemma pond_basin {g} (p : Pulled f Y Y' g) (y : Y.Noble) :
    Basin (pond Y' f) Y (pb.lift Y.map g p.over.symm) := by
  refine ⟨y,rfl,?_⟩
  intro W w h ah
  let u := h ≫ pb.fst f Y'.map
  have au : W.param.Away X.param u := ah
  obtain ⟨k,hk⟩ := p.lift w u (h ≫ pb.snd ..) au (by
    rw [Category.assoc,← pb.condition]
    rfl)
  refine ⟨k,?_⟩
  exact (modest_grip (pond_modest x x' y' a)).unique (thin w) au hk rfl

lemma pond_integral {g} (p : Pulled f Y Y' g) (y : Y.Noble) (l : Wash G) :
    IntegralMap (pb.lift Y.map g p.over.symm) :=
  (pond_basin x x' y' a p y).integral l x (pond_modest x x' y' a)

lemma pond_ample [AmpleAPI] {g} (p : Pulled f Y Y' g) (y : Y.Noble) (l : Wash G)
    {L} (h : RelAmple Y'.map L) :
    RelAmple Y.map (L.pull g) :=
  (h.base (pb.isPullback f Y'.map).flip).pull
    (pond_integral x x' y' a p y l).affine.quasiAffine

end Square
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed
