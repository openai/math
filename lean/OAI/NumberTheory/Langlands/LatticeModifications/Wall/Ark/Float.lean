module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Afloat
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Rel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Flood
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WingRoom
import OAI.NumberTheory.Langlands.AG.ChartedClosedPts
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reframe.Fan

/-! Moving to a full riser. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark
open _root_.CategoryTheory AG Space Set Shape

variable {R : Roster} [ChartDimAPI R.k] [MeadowQP R.toGround]
  [Clearance R.toGround] [WingIsolation R]
  {S : Shape R} {O : Layer S} {Y : Special O}
  {K : Type} [Field K] [Algebra R.k K] [IsAlgClosed K]

local notation "F" => CommAlgCat.of R.k K

lemma bcenter {k : Type} [Field k] {X : Space k} (x : X (baseAlg k)) :
    bpt ((ptIso k).hom ≫ ofPoint x) = point x ⊥ := by
  unfold bpt basePt
  erw [ptMap_point,comp_app]
  change point (X.map (fromBase _) x) ⊥ = _
  rw [fromBase_baseAlg,map_id]

private lemma platform (hp : Prism R.toGround) (l : ℕ) [NeZero l]
    (z : S.atlas l F) :
    ∃ C u, (glide l l C l).app u = z ∧
      point u ⊥ ≤ point (Platform.zero (A := baseAlg R.k)) ⊥ := by
  have hx : PerfectQP (S.atlas l) := flightPQP
  obtain ⟨c,h⟩ := hx.exists_ratPt (S := closure {point z ⊥})
    isClosed_closure.isLocallyClosed ⟨_,subset_closure (mem_singleton _)⟩
  obtain ⟨C,rfl⟩ := represent _ (by exact_mod_cast NeZero.pos l) c
  have hy := (MeadowQP.pqp _).openImm (pins_open (S := S) (l := l))
  have e : bpt (S.platformOrigin l) = point (Platform.zero (A := baseAlg R.k)) ⊥ := bcenter _
  rw [← e]
  refine ⟨C,flood hp hx hy (reeds_open (Shape.jet l C)) pins_open
    (WingIsolation.glide l l C) z ?_⟩
  rw [e,ptMap_point,glide_zero]
  exact specializes_iff_mem_closure.mpr h

private lemma lowRiser (hp : Prism R.toGround) (l : ℕ) [NeZero l]
    (x : RootPt Y F) :
    ∃ y : RootPt Y F, Rel x y ∧
    ∃ C z, y.badge.low l = (riser (Shape.jet l C)).app z ∧
      point z ⊥ ≤ point (X := R.meadow S.Rung) (A := baseAlg R.k) (fun _ => 0) ⊥ := by
  obtain ⟨C,⟨z,v⟩,e,h⟩ := platform hp l (x.badge.low l)
  rw [glide_act] at e
  refine ⟨_,.act x _ (wing_fits ⊤ v).inv,C,z,?_,?_⟩
  · rw [RootPt.act,Badge.low_act]
    exact ((S.atlasAct l).act_congr (k := (wing_fits l v).inv)
      ((map_inv ..).trans (congrArg _ (Reframe.lower_wingActor ..))) e.symm).trans
      ((S.atlasAct l).act_inv (h := wing_fits l v))
  · have t := ptMap_mono prod.fst h
    erw [ptMap_point,ptMap_point] at t
    exact t

lemma normalize [OrbitLaw S] (hp : Prism R.toGround) (x : RootPt Y F) :
    ∃ y : RootPt Y F, Rel x y ∧ ∃ C, Afloat C y.badge := by
  obtain ⟨m,h⟩ := OrbitLaw.align_all (S := S) 0
  obtain ⟨y,r,C,z,e,p⟩ := lowRiser hp (m+1) x
  have le : (m:ℕ∞) ≤ ((m+1 : ℕ):ℕ∞) := by exact_mod_cast Nat.le_succ _
  obtain ⟨a,f,s,-⟩ := h K y.badge ((riser (Shape.jet ⊤ C)).app z)
    (by rw [← y.badge.forget_low le,e,lowerRiser,lowerRiser])
  exact ⟨_,r.trans (.act y a f),C,z,s,p⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark
