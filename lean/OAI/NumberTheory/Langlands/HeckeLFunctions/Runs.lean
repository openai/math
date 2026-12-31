module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Roof.Separating
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Dock
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama.Tracks

/-!
# Generic realization on separating poses

A wide-angle panorama tests on *all* separating sequences (and their
secants), with a single fixed nonprincipal ultrafilter. The ordinary
rank limit can be read off by allowing subsequences.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

open ArithmeticIntersections FundamentalCurve Tower Filter Topology
open scoped Ac

variable {B : Base} {T : Tower B} {n : ℕ}

abbrev Pose (L : T.Level) (n : ℕ) := Fin n → L.Z

def project (L : T.Level) : (Fin n → T.Z) →* Pose L n where
  toFun z i := TimeGroup.map L.proj (z i)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul ..

theorem onto (L : T.Level) : Function.Surjective (project (n := n) L) := by
  intro z
  choose y hy using fun i => L.proj_surjective (z i).2
  exact ⟨fun i => ((z i).1, y i), funext fun i => Prod.ext rfl (hy i)⟩

variable [B.R.NeutralTensor]
    (M : Mosaic T n) (C : Fan.Chart T n) (L : T.Level) {X Y Z : B.R.N}

structure Angle where
  z : ℕ → Fin n → T.Z
  sep : Separating z atTop
  leg : (T.prod (Fin n)).Emb C.sub.sys
  sec : T.IsSecant z (C.Q.subUL _) leg

def angle (i : Fin n) : Angle C where
  z := Fan.pose T.K i
  sep _ _ := Fan.gap T.K i
  leg := C.s i
  sec := C.sec i

abbrev wide : Panorama M.S B.R.view (Angle C) (Pose L n) where
  U := UFrame.omega
  system := C.S
  Q := C.Q
  z a m := project L (a.z m)
  e a := C.sub.incl.comp (a.leg.comp M.out)
  inhabited := C.inhabited.map (angle C)

/-- f is a generic realization of t. -/
abbrev Runs (t : Pose L n → B.R.view.A X Y) (f : M.S.A X Y) : Prop :=
  (wide M C L).Tracks f t

theorem separates (a : Angle C) : Separating ((wide M C L).z a) atTop := a.sep

theorem all_pose [T.SecantLaws] {z : ℕ → Pose L n} (hz : Separating z atTop) :
    ∃ a, (wide M C L).z a = z := by
  choose v hv using fun i => onto L (z i)
  have sep : Separating v atTop := by
    rw [← funext hv] at hz; exact hz
  have esc : T.Escapes v UFrame.omega.f := fun j k h =>
    (sep j k h).mono_left UFrame.omega_le_atTop
  obtain ⟨e, he⟩ := (esc.secant (C.Q.subUL (fun _ => T.D.sub))).exists
  exact ⟨⟨v,sep,e,he⟩, funext hv⟩

namespace Runs
variable {M C L}
  {t : Pose L n → B.R.view.A X Y} {f : M.S.A X Y}
  (h : Runs M C L t f)

include h

theorem image_rank [T.SecantLaws] {I : Type} {z : I → Pose L n} {l} (hz : Separating z l) :
    Tendsto (fun i => B.R.view.rank (t (z i))) l (𝓝 (M.S.rank f)) :=
  tendsto_of_sequences (f := fun x => B.R.view.rank (t x)) (u := UFrame.omega.f) (by
    intro v hv
    obtain ⟨a,rfl⟩ := all_pose M C L hv
    exact h.rank a) hz

theorem motion [T.product.Valid] (b : Fin n → T.Z) :
    Runs M C L (fun x => t (project L b * x)) ((M.tr (T.action _) b).arr f) := by
  intro a
  change C.sub.incl (a.leg (M.graph _)) = _
  rw [← M.toWireLens.act_graph]
  let a' : Angle C := ⟨_, a.sep.mul b, _, secant_shift a.sec b⟩
  refine (h a').trans (congrArg C.Q.cls ?_)
  funext m
  exact congrArg (fun x => B.R.view.graph (t x)) (map_mul (project L) b (a.z m))

theorem atLevel [T.product.Valid] : (T.stages (fun _ => L)).mem (M.graph f) := by
  apply T.mem_stages.mpr
  intro i
  apply T.mem_stage.mpr
  intro k hk
  rw [T.actAt_eq, M.toWireLens.act_graph]
  congr 1
  have s := h.motion (T.here i (1,k))
  have b : project L (T.here i (1,k)) = 1 := by
    funext j
    change TimeGroup.map _ _ = 1
    by_cases e : j = i
    · rw [e, T.here_self]
      exact Prod.ext rfl ((L.proj_eq_one k).mpr hk)
    · rw [T.here_ne e, map_one]
  simp only [b, one_mul] at s
  exact s.eq h

/-- Key observation on the pose fan (the detector setting). -/
theorem fan (i : Fin n) :
    C.incl i (M.graph f) =
      C.Q.cls (fun m => B.R.view.graph (t (Fan.pose L.K i m))) := by
  refine (h (angle C i)).trans (congrArg C.Q.cls (funext fun m => ?_))
  refine congrArg (fun x => B.R.view.graph (t x)) ?_
  exact funext fun _ => Prod.ext rfl (map_one L.proj)

end Runs
end OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama.Tracks
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S T : Scope C} {ι Ω : Type} {P : Panorama S T ι Ω}
    {X Y X' Y' : C} {f : S.A X Y} {t : Ω → T.A X Y} (h : P.Tracks f t)

private theorem wl_eq {S : Scope C} (Z : C) (g : S.A X' Y') :
    S.i Z ◁ₐ g =
      S.i.map (tBraid Z X').hom ≫ₐ g ▷ₐ S.i Z ≫ₐ S.i.map (tBraid Y' Z).hom := by
  change _ = (S.i.iso _).hom ≫ₐ _ ≫ₐ (S.i.iso _).hom
  rw [S.i_braid, S.i_braid]
  change _ = (tBraid (S.i Z) (S.i X')).hom ≫ₐ g ▷ₐ S.i Z ≫ₐ (tBraid (S.i Y') _).hom
  rw [tBraid_nat, ← Mor.seq_assoc, tSymmetry, Mor.aid_seq]

include h

theorem wl (Z : C) :
    P.Tracks (X := Z ⊗ₒ X) (Y := Z ⊗ₒ Y) (S.i Z ◁ₐ f) (fun a => T.i Z ◁ₐ t a) := by
  simp only [wl_eq]
  exact (P.image _).seq ((h.amp Z).seq (P.image _))

theorem tensor {g : S.A X' Y'} {u : Ω → T.A X' Y'} (k : P.Tracks g u) :
    P.Tracks (X := X ⊗ₒ X') (Y := Y ⊗ₒ Y') (f ⊗ₐ g) (fun a => t a ⊗ₐ u a) := by
  rw [← wr_seq_wl f g, show (fun a => t a ⊗ₐ u a) = _ from funext fun a => (wr_seq_wl (t a) (u a)).symm]
  exact (h.amp X').seq (k.wl Y)

theorem neg : P.Tracks (-f) (-t) := by
  change P.Tracks _ (fun a => -t a)
  simpa using h.seq (P.image (-aid Y))

end OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama.Tracks
