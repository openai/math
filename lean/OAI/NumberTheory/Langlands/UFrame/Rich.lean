module

public import OAI.NumberTheory.Langlands.UFrame.Jar
import OAI.NumberTheory.Langlands.Wires.Free
import OAI.NumberTheory.Langlands.Length.ProfileLimit
import OAI.NumberTheory.Langlands.Length.Profile
import OAI.NumberTheory.Langlands.ULPlan.Transfers.ULPrefix

/-!
# Richness of the brew

Coverage comes from actual width-uniform covers on representatives.
Profiles are read by a second limit to the right, so MDS equations with
separately varying profiles all survive.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.UFrame

open Depths Filter
open scoped Ac Topology

variable [Serre.Available.{0}] [DepthStepping.{0,0}]
variable {I : Type} (U : UFrame I) (P : I → Cloud)

local notation "WW" => U.jarW P
local notation "J" => U.jar P
local notation "L" => len (ULPlan.cat (U.jar P))

theorem jar_depthBounded : (L).DepthBounded where
  toBalanced := U.jar_balanced P
  bound X := by
    obtain ⟨_, r, h⟩ := (U.jar_ok P _).mp ((J).ok_rep X)
    exact ⟨r, fun t => le_of_tendsto ((U.jar_transfers P).h (U.jar_preservesDepth P) X t)
      (h.mono fun i hi => hi.2 t)⟩

omit [Serre.Available] [DepthStepping] in
theorem spool_has_rank (r : ℝ) (hr : 0 ≤ r) :
    ∃ X : U.Spool P, ∀ i, (P i).W.rank (U.pass P i X) = r := by
  choose X h using fun i => (P i).W.has_rank r hr
  exact ⟨U.feed P X ⟨r, .of_forall fun i => (h i).le⟩, h⟩

theorem jar_has_rank (r : ℝ) (hr : 0 ≤ r) : ∃ X, (WW).rank X = r := by
  obtain ⟨X,h⟩ := U.spool_has_rank P r hr
  exact ⟨X, tendsto_nhds_unique ((U.tendsto_jarW_rank P X).congr h) tendsto_const_nhds⟩

public theorem jar_raw_cover (A : (J).cat) (a : ℝ) :
    ∃ d ≥ a, ∃ X, ∃ f : ∀ i, Mor ((P i).W.eval d (U.pass P i X)) (A.rep i),
      ((J).map ((WW).eval d X) A f).Epic := by
  obtain ⟨b,r,h⟩ := (U.jar_ok P _).mp ((J).ok_rep A)
  obtain ⟨X,hX⟩ := U.spool_has_rank P (max r 0) (le_max_right ..)
  let d := max b a
  have hm : ∀ᶠ i in U.f, ∃ f : Mor ((P i).W.eval d (U.pass P i X)) (A.rep i), f.Epic := by
    refine h.mono fun i hi => (P i).W.cover_sharp _ (hi.1.mono (le_max_left ..)) ?_
    have := (P i).W.depthBounded
    rw [hX]
    exact (((len _).profile_zero_le_iff _ _).mpr hi.2).trans (le_max_left ..)
  obtain ⟨f,hf⟩ := U.eventually_exists.mp hm
  exact ⟨d,le_max_right ..,X,f,(J).map_epic _ _ hf⟩

public theorem jar_profile_min {X Y : (J).cat} {x y : ∀ i, (P i).C}
    (hx : ∀ t, Tendsto (fun i => (len _).h (x i) t) U.f (𝓝 ((L).h X t)))
    (hy : ∀ t, Tendsto (fun i => (len _).h (y i) t) U.f (𝓝 ((L).h Y t)))
    (Z : U.Spool P)
    (e : ∀ᶠ i in U.f, ∀ t, (len _).profile (x i) t =
      min ((len _).profile (y i) t) ((P i).W.rank (U.pass P i Z)))
    (t : ℝ) :
    (L).profile X t = min ((L).profile Y t) ((WW).rank Z) := by
  have := U.jar_depthBounded P
  have : ∀ i, (len (P i).C).DepthBounded := fun i => (P i).W.depthBounded
  exact Length.profile_limit_min (ℓ := fun i => len (P i).C)
    (x := x) (y := y) hx hy (U.tendsto_jarW_rank P Z) e t

theorem jar_mds_sub (X Y : U.Spool P) (d : ℕ → ℝ)
    (S : ∀ n, Sb ((WW).eval (d n) X)) :
    ∃ f, ∀ n t,
      (L).profile (((WW).coeff (U.jarMat P X Y f) (d n)).push (S n)).obj t =
      min ((L).profile (S n).obj t) ((WW).rank Y) := by
  choose s hs using fun n => (J).sub_surjective _ (S n)
  choose f hf using fun i =>
    (P i).W.mds_sub (U.pass P i X) (U.pass P i Y) d (fun n => s n i)
  refine ⟨f, fun n t => ?_⟩
  rw [← hs, coeff_jarMat, ← ULPlan.sub_push]
  apply U.jar_profile_min
  · exact (U.jar_transfers P).h_sub (U.jar_preservesDepth P) _ _
  · exact (U.jar_transfers P).h_sub (U.jar_preservesDepth P) _ _
  · exact .of_forall fun i u => hf i n u

public theorem jar_mds_quot (X Y : U.Spool P) (d : ℕ → ℝ)
    (S : ∀ n, Sb ((WW).eval (d n) Y)) :
    ∃ f, ∀ n t,
      (L).profile ((WW).coeff (U.jarMat P X Y f) (d n) ≫ₐ (S n).proj).range.obj t =
      min ((L).profile (S n).quot t) ((WW).rank X) := by
  choose s hs using fun n => (J).sub_surjective _ (S n)
  choose f hf using fun i =>
    (P i).W.mds_quot (U.pass P i X) (U.pass P i Y) d (fun n => s n i)
  refine ⟨f, fun n t => ?_⟩
  rw [← hs, coeff_jarMat]
  apply U.jar_profile_min
  · exact (U.jar_transfers P).h_image_quot (U.jar_preservesDepth P) _ _ _ _
  · exact (U.jar_transfers P).h_quot (U.jar_preservesDepth P) _ _
  · exact .of_forall fun i u => hf i n u

public theorem jar_rich : (WW).Rich where
  has_rank := U.jar_has_rank P
  cover A := by
    obtain ⟨d,-,X,_,h⟩ := U.jar_raw_cover P A 0
    exact ⟨d,X,_,h⟩
  mds_sub X Y d S := by
    obtain ⟨_,h⟩ := U.jar_mds_sub P X Y d S
    exact ⟨_,h⟩
  mds_quot X Y d S := by
    obtain ⟨_,h⟩ := U.jar_mds_quot P X Y d S
    exact ⟨_,h⟩

end OAI.NumberTheory.Langlands.UFrame
