module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSysRoute
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSysRestriction
import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSysBounds

/-! # Realizing in measured sums of twisted primitive systems -/

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement

open AlgebraicGeometry Cell Betti Deep Groups

local notation "s" => algebraMap ℚ ℂ

variable [RealizationKit] [Geo.Mixed] [Resolution] [HodgePolar]
  [FrameRule.Reduction] [StiffGeometry] [Geo.Lowest]
  (pp : PP) [SysFacts pp] {n : Type} [DecidableEq n] [Fintype n]
  {X : Sys ⊥ n}

private def PureOne (X : Sys ⊥ n) : Prop :=
  ∃ (m : FI) (Y : Sys ⊥ m),
    GeometricAt pp ⊥ Y ∧ MeasurementTarget pp Y ∧ TwistedPrimitive pp Y ∧ SplitsOff X Y

variable (sharp : TopAffine.Sharp) (farm : FarmMeasurement)
  (rk : ProjectiveRanks) (hl : ProjectiveLefschetz)
include sharp farm rk hl

private lemma pure_of_farm (F : Farm) {m : FI} (v : (single F.A).Frames s F.d m)
    (hw : X.PureWeight RI.hod F.d) (hs : X.Subquotient (v.sys pp ⊥))
    {a : ℤ} (ha : (F.d : ℤ) + 10 ≤ a) :
    PureOne pp (X.tateTwist tateSys a) := by
  obtain ⟨ι,e,h⟩ := farm_great F
  obtain ⟨z,hz⟩ := exists_spanning (ι := ι) rk
  obtain ⟨k,⟨r⟩⟩ := (single F.X).exists_frames s F.d
  obtain ⟨p,U,f,hr,hp⟩ := primitive_sub e r pp rk hz

  -- X already comes from primitive
  have hm : U.IsHom (r.sys pp ⊥) (f.map s) := by
    simpa only [RSys.tateTwist_zero] using (hp 0).1
  have hu : X.Subquotient U := by
    have he := (geo_frame pp v).isMHS.exhausts
    have hpull := (sysRule_natural pp bot_le).pull .rat
      (singleMap (F.X.openImm F.U)) r v
    refine hs.of_W_le_range he (hpull.comp hm) ?_ (hw.W_top (he.subquotient hs))
    rw [Frames.sys_W]
    exact lowest_range rk hl h F.dim r v hz _ hr

  -- It splits off primitive
  have hsub := RSys.Subquotient.of_mono hm (hp 0).2.1
  have hg := (closed pp).subquotient (geo_frame pp r) hsub
  have hspl := split hg ((smooth_projective pp r).subquotient hsub) hu

  -- Twist up
  have ht := projective_target pp sharp farm r (by positivity) ha
  exact ⟨p,_,geo_twist hg a,
    target_mono ht (hp a).1 (hp a).2.1,
    ⟨F.X,ι,e,F.d,inferInstance,h.1,F.dim,FI.of (Fin k),r,a,f,hp a⟩,
    hspl.twist a⟩

private lemma pure_of_projective {A : SchFT ℚ} [Smooth A.π] [IsProjective A.π]
    {i a : ℤ} (r : (single A).Frames s i n) (hi : 0 ≤ i) (ha : i + 21 ≤ a) :
    PureOne pp ((r.sys pp ⊥).tateTwist tateSys a) := by
  have := IsProjective.isQuasiProjective A.π
  obtain ⟨F,_,v,e,-,hs⟩ := toFarm pp sharp r hi le_rfl
  have sub := hs.tateTwist tateSys (-(F.r : ℤ))
  rw [RSys.tateTwist_tateTwist_neg, ← RSys.tateTwist_add,
    show i+10 + -(F.r : ℤ) = -11 by unfold Farm.d at e; omega] at sub
  rw [show a = -11 + (a+11) by omega, RSys.tateTwist_add]
  refine pure_of_farm pp sharp farm rk hl F v ?_ sub (by omega)
  rw [show (F.d : ℤ) = i - 2 * (-11) by omega]
  exact smooth_proj_twist pp r _

variable {pp} {N a : ℤ}

private lemma pure_of_piece (h : SourcePiece pp true N X) (ha : N ≤ a) :
    PureOne pp (X.tateTwist tateSys a) := by
  obtain ⟨A,_,_,r,hi,_,_,pj,rfl⟩ := h
  change IsProjective A.π at pj
  rw [← RSys.tateTwist_add]
  exact pure_of_projective pp sharp farm rk hl r hi (by omega)

private lemma pure_goal (h : Bound pp true X N) (ha : N ≤ a) :
    PureGoal pp (X.tateTwist tateSys a) := by
  obtain ⟨l,_,V,hV,hs⟩ := h
  have hs : SplitsOff X (RSys.iSum V) := splitsOff_iff.mpr hs
  choose m Y g t p q using fun i => pure_of_piece sharp farm rk hl (hV i) ha
  exact ⟨l,m,Y,p,(closed pp).iSum g,target_iSum t,splitsOff_iff.mp
    ((hs.twist a).trans ((SplitsOff.of_isomorphic (twist_iSum V a)).trans (.iSum q)))⟩

variable (pp)

public theorem conclusions : Result pp ∧ BoundedResult pp := by
  suffices b : BoundedResult pp from ⟨result_of_bounded b,b⟩
  exact {
    mixed_bound _ := mixed_bound
    pure_bound _ := pure_bound
    mixed_goal _ := mixed_goal sharp farm
    pure_goal _ := pure_goal sharp farm rk hl
  }

end OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement
