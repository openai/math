module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSysFacts
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactBoundSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoFarmReady
public import OAI.NumberTheory.Transcendence.MumfordTate.M.AffineSharp
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactRepresents
import OAI.NumberTheory.Transcendence.Groups.RSys.MixedClosure
import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightBounds
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-!
# Measurement via weight-sharp affine reduction
-/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement

open AlgebraicGeometry Cell Deep Groups

local notation "s" => algebraMap ℚ ℂ

variable [RealizationKit] (pp : PP) [SysFacts pp]
  {n : Type} [DecidableEq n] [Fintype n]
  {A : SchFT ℚ} {i a : ℤ}

private lemma reads (r : (single A).Frames s i n) (a : ℤ) :
    RSys.Reads ((sysRule pp ⊥).reader s)
      (((single A).gsys s i r.b).tateTwist (GSys.tate s) a)
      ((r.sys pp ⊥).tateTwist tateSys a) :=
  (r.reads_sys pp bot_le .rat).tateTwist (reads_tateSys_bot pp .rat) a

lemma toFarm (sharp : TopAffine.Sharp)
    [Smooth A.π] [IsQuasiProjective A.π]
    (r : (single A).Frames s i n) (hi : 0 ≤ i) (ha : i + 10 ≤ a) :
    ∃ (F : Farm) (m : FI) (u : (single F.A).Frames s F.d m),
      (F.d : ℤ) = 2 + 2*a - i ∧ F.Vanish ∧
      ((r.sys pp ⊥).tateTwist tateSys a).Subquotient
        ((u.sys pp ⊥).tateTwist tateSys F.r) := by
  obtain ⟨F,m,b,e,v,h⟩ := sharp A i r.b a hi ha
  exact ⟨F,FI.of (Fin m),.ofB b,e,v,h.of_reads (reads pp r _) (reads pp (.ofB b) _)⟩

variable [Resolution] [Geo.Mixed]

omit [SysFacts pp] in
private lemma low [Smooth A.π] [IsQuasiProjective A.π]
    (r : (single A).Frames s i n) {a w : ℤ} (hw : w < i - 2*a) :
    ((r.sys pp ⊥).tateTwist tateSys a).W RI.hod w = ⊥ := by
  rw [tateSys_tateAction.tateTwist_W, Frames.sys_W, Frames.W,
    qp_W_bot _ _ _ (by omega), Submodule.comap_bot]
  exact LinearMap.ker_eq_bot.mpr r.bijective_B.injective

variable [Betti.StiffGeometry]
  (sharp : TopAffine.Sharp) (farm : FarmMeasurement)

include sharp farm

lemma route [Smooth A.π] [IsQuasiProjective A.π]
    (r : (single A).Frames s i n) (hi : 0 ≤ i) (ha : i + 10 ≤ a) :
    ∃ (m : FI) (Y : Sys ⊥ m),
      GeometricAt pp ⊥ Y ∧ MeasurementTarget pp Y ∧
      ((r.sys pp ⊥).tateTwist tateSys a).Subquotient Y ∧
      Y.W RI.hod (i - 2*a - 1) = ⊥ := by
  obtain ⟨F,_,u,e,v,hs⟩ := toFarm pp sharp r hi ha
  obtain ⟨S,f,h₁,_,_,b,_,_,h₂⟩ := farm F v ⟨2,Nat.prime_two⟩ u.b
  have h : S.Strong := ⟨inferInstance,f.toWeak⟩
  obtain ⟨Y,hy,hr,rep⟩ := h.exists_represents (sysRule_natural pp bot_le)
  refine ⟨FI.of S.T,Y,hy,target_represents h rep,hs.trans (h₁.of_reads (reads pp u _) hr),?_⟩
  exact (h₂.of_reads hr (reads pp (.ofB b) _)).W_bot
    (geo_twist (geo_frame pp _) _).isMHS.exhausts
    (low pp _ (by unfold Farm.d at *; omega))

/-- High twists of smooth projective cohomology are themselves measured targets. -/
lemma projective_target [FrameRule.Reduction] [HodgePolar] [Smooth A.π] [IsProjective A.π]
    (r : (single A).Frames s i n) (hi : 0 ≤ i) (ha : i + 10 ≤ a) :
    MeasurementTarget pp ((r.sys pp ⊥).tateTwist tateSys a) := by
  have := IsProjective.isQuasiProjective A.π
  obtain ⟨_,_,hy,ht,hs,hl⟩ := route pp sharp farm r hi ha
  exact low_target hy ht (smooth_proj_twist pp r _) hl hs

variable {pp} {X : Sys ⊥ n} {N : ℤ}

private lemma mixed_piece (h : SourcePiece pp false N X) (ha : N ≤ a) :
    ∃ (m : FI) (Y : Sys ⊥ m),
      GeometricAt pp ⊥ Y ∧ MeasurementTarget pp Y ∧
      (X.tateTwist tateSys a).Subquotient Y := by
  obtain ⟨A,i,t,r,hi,_,_,af,rfl⟩ := h
  change IsAffine A.X at af
  have : IsQuasiProjective A.π := .of_affine _
  rw [← RSys.tateTwist_add]
  obtain ⟨_,Y,g,u,v,-⟩ := route pp sharp farm r hi (show i + 10 ≤ t + a by omega)
  exact ⟨_,Y,g,u,v⟩

lemma mixed_goal (h : Bound pp false X N) (ha : N ≤ a) :
    MixedGoal pp (X.tateTwist tateSys a) := by
  obtain ⟨_,_,V,hV,hs⟩ := h
  change X.Subquotient (RSys.iSum V) at hs
  choose m Y g t q using fun i => mixed_piece sharp farm (hV i) ha
  exact mixedGoal_subquotient ((closed pp).iSum g) (target_iSum t)
    (((hs.tateTwist tateSys a).trans (twist_iSum V a).subquotient).trans (.iSum q))

end OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement
