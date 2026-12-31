module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Screen
public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Field
public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Scene.Camera
public import OAI.NumberTheory.Langlands.AG.GD.PositiveAmpleAPI.PositiveAPI

/-! Uniform interior prices restrict to ample, by comparison with a polar. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait

open AG Space _root_.CategoryTheory

open Wall Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
variable {Y : Special O} {A B : R.Alg}

namespace Scene

open LinearAlgebra.Langlands

variable (p : Scene Y D)

structure Beam : Prop extends Display p where
  charted : Charted p.Plate
  reflect (x) : EPicR.pull (relay p.piece.gd) x ∈ p.piece.gd.weak →
    x ∈ (GD.discrete p.Plate).weak
  seed (M : ELine (GD.discrete p.Plate)) (h : PerfectQP p.Plate) :
    Ample M.val → EPicR.cls M ∈ (GD.discrete p.Plate).positive
  baseLine : ∃ N : ELine (GD.discrete p.Base), Ample N.val

variable (desc : Descent) [S.DuneLaw] [ChartedAPI R.k] [AmpleAPI]
    (g : Gallery S) (v : Y.Polarized) (high : (1 : ℕ∞) ≤ O.level)
    (beam : p.Beam) (day : p.Day)

include desc g v high beam day in
lemma dominates : PerfectQP p.Plate ∧
    ∃ w ∈ (GD.discrete p.Plate).positive, ∃ y : EPicR Y.gd,
      EPicR.pull p.piece.mapGD y - EPicR.pull (relay p.piece.gd) w ∈ p.piece.gd.weak := by
  obtain ⟨L,a⟩ := v.ample
  obtain ⟨z,e⟩ := beam.pic.2 (EPic.pull p.piece.mapGD L.cls)
  induction z with | cls M =>
  have : QcSepScheme p.Base := (g.loci _).qcSepScheme
  have r := p.relative desc g v.toValid L a M e
  obtain ⟨N,b⟩ := beam.baseLine
  obtain ⟨n,h⟩ := (r.eventually_ample b).exists
  let B := N.pow n
  let W := M.mul (B.pull p.axis)
  have ample : Ample W.val := h
  have pq := beam.charted.perfectQP ample
  obtain ⟨t,u⟩ := p.surpass day high (EPicR.cls B)
  refine ⟨pq,_,beam.seed W pq ample, EPicR.cls L + t, ?_⟩
  have ew : EPicR.cls W = EPicR.cls M + EPicR.pull p.axis (EPicR.cls B) := by
    rw [EPicR.pull_cls]; simp [W,EPicR.cls]
  have em : EPicR.pull (relay p.piece.gd) (EPicR.cls M) =
      EPicR.pull p.piece.mapGD (EPicR.cls L) := by
    rw [EPicR.pull_cls, EPicR.pull_cls]
    exact congrArg RealCoeff.of e
  rwa [ew,map_add,map_add,em, add_sub_add_left_eq_sub]

variable [GD.PositiveAmpleAPI]
include desc g v high beam day

theorem backlit : Backlit p := by
  obtain ⟨pq,w,wp,y,yw⟩ := p.dominates desc g v high beam day
  have aux {Z : Space R.k} {H : GD Z} {f : p.Frame ⟶ Z} (a : p.piece.gd.Map H f)
      (t : EPicR H) (eq : EPicR.pull a t = EPicR.pull p.piece.mapGD y)
      (x : EPicR H) (hx : x ∈ H.positive)
      (M : ELine (GD.discrete p.Plate))
      (e : EPicR.pull (relay p.piece.gd) (EPicR.cls M) = EPicR.pull a x) :
      Ample M.val := by
    obtain ⟨r,rp,h⟩ := PointedCone.mem_algInterior_iff.mp hx (-t)
    refine GD.PositiveAmpleAPI.ample pq beam.proper.closed _
      (PointedCone.algInterior_of_sub_mem wp rp (beam.reflect _ ?_))
    have h' : EPicR.pull a (x + r • -t) ∈ p.piece.gd.weak := GD.weak_pull a h
    have s := p.piece.gd.weak.add_mem h' (p.piece.gd.weak.smul_mem rp.le yw)
    rw [map_add,map_smul,map_neg,eq,smul_sub,smul_neg,← sub_eq_add_neg,
      sub_add_sub_cancel] at s
    rwa [map_sub,e,map_smul]
  refine ⟨beam.toDisplay,pq,aux _ y rfl, aux _ (EPicR.pull p.s.map y) ?_⟩
  rw [← EPicR.pull_comp]
  rfl

end Scene
end OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait
