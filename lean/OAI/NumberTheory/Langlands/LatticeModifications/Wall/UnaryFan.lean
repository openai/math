module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sway
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Crew

/-!
# Probing unary models
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

open Crewed

abbrev Layer.job (O : Layer S) : Job R.toGround := ⟨O.space,O.t⟩

abbrev Model.jobLift (M : Model O T) : O.job.Lift := ⟨M.space,M.map⟩

namespace Crewed

variable (T N) (Y : O.job.Lift) (m : ℕ)

abbrev wind (Y : O.job.Lift) := Y.space ×ₛ S.inputs

/-- Perturbation in the nudge margin. -/
def gust : wind Y ⟶ S.inputs where
  app x := T.nudge N m (Y.job.t.app x.1) x.2
  naturality _ _ := by erw [Trait.map_nudge, ← Y.job.t.naturality]; rfl

abbrev sway := Reframe.arrows O.level (gust T N Y m)

def rocked : sway T N Y m ⟶ O.space where
  app u := O.lift _ u.actor (Y.map.app u.src.1) u.fits (T.allowed_nudge N m _ _)
  naturality f u :=
    ((O.map_lift ..).trans (O.lift_congr ((gust T N Y m).naturality f u.src).symm
      rfl (Y.map.naturality f u.src.1).symm)).symm

abbrev vane : Probe Y where
  space := sway T N Y m
  src := Reframe.src .. ≫ prod.fst ..
  dst := rocked T N Y m

lemma vane_t : (vane T N Y m).dst ≫ O.t = (vane T N Y m).job.t := by
  ext; exact O.t_lift ..

variable {T N Y m}

abbrev Sway (T : Trait S) (N : Precision S) (Y : O.job.Lift) (m : ℕ) :=
  (vane T N Y m).Lifts

def Steps (T : Trait S) (N : Precision S) (Y : O.job.Lift) :=
  ∃ m, Sway T N Y m

variable (T N Y m) in
def shrink : wind Y ⟶ wind Y where
  app x := (x.1, attenuate (R.loss m (Y.job.t.app x.1)) x.2)
  naturality f x := by
    refine Prod.ext rfl ?_
    change attenuate (R.loss m (Y.job.t.app (Y.job.space.map f x.1))) _ =
      S.inputs.map _ (attenuate _ _)
    erw [map_attenuate,Ground.map_loss,Y.job.t.naturality]
    rfl

lemma shrink_gust {A} (x : wind Y A) :
    (gust T N Y m).app ((shrink Y m).app x) = (gust T N Y (m+1)).app x :=
  T.nudge_loss ..

variable (T N Y m) in
def sink : sway T N Y (m+1) ⟶ sway T N Y m where
  app u := ⟨(shrink Y m).app u.src,u.actor,by rw [shrink_gust]; exact u.fits⟩
  naturality f u := Reframe.Arrow.ext ((shrink Y m).naturality f u.src) rfl

variable (T N Y m) in
lemma sink_rocked : sink T N Y m ≫ rocked T N Y m = rocked T N Y (m+1) := by
  ext; exact O.lift_congr (shrink_gust _) rfl rfl

lemma Sway.succ (s : Sway T N Y m) : Sway T N Y (m+1) := by
  obtain ⟨d,e⟩ := s
  refine ⟨sink T N Y m ≫ d,?_⟩
  rw [Category.assoc,e]
  exact sink_rocked ..

lemma Steps.eventually (h : Steps T N Y) : ∀ᶠ m in atTop, Sway T N Y m := by
  obtain ⟨m,s⟩ := h
  filter_upwards [eventually_ge_atTop m] with n hn
  induction hn with
  | refl => exact s
  | step _ ih => exact ih.succ

def fleet (O : Layer S) (T : Trait S) (N : Precision S) : Crew O.job where
  probes Y m := [vane T N Y m]

lemma aloft_iff :
    (fleet O T N).Aloft Y ↔ Y.Noble ∧ Steps T N Y := by
  constructor
  · intro y
    obtain ⟨m,s⟩ := y.lifts.exists
    exact ⟨y.toNoble,m,s _ (List.mem_singleton_self _)⟩
  · rintro ⟨n,s⟩
    refine ⟨n,?_⟩
    filter_upwards [s.eventually] with _ h _ hp using (List.mem_singleton.mp hp ▸ h)

section
variable (T N) {Z : P.job.Lift}
    (f : O.Map P) (e : f.e = 1) {g : Y.space ⟶ Z.space}
    (over : g ≫ Z.map = Y.map ≫ f.map)
include e over

lemma map_job_t {A} (x : Y.space A) :
    Z.job.t.app (g.app x) = Y.job.t.app x := by
  change P.t.app ((g ≫ Z.map).app _) = _
  rw [over,comp_app,f.t,e]
  exact R.ram_one _

abbrev shift (a : Y.space ⟶ Z.space) : wind Y ⟶ wind Z :=
  prod.map a (𝟙 _)

variable (m)

lemma shift_gust {A} (x : wind Y A) :
    (gust T N Z m).app ((shift g).app x) = (gust T N Y m).app x :=
  congrArg (fun t => T.nudge N m t x.2) (map_job_t f e over x.1)

def sweep : sway T N Y m ⟶ sway T N Z m where
  app u := ⟨(shift g).app u.src,Actor.lower f.le u.actor,by
    rw [shift_gust T N m f e over]
    exact u.fits.lower _⟩
  naturality _ _ := Reframe.Arrow.ext ((shift g).naturality ..) (Actor.lower_map ..)

lemma sweep_src :
    sweep T N m f e over ≫ (vane T N Z m).src = (vane T N Y m).src ≫ g := rfl

lemma sweep_rocked :
    sweep T N m f e over ≫ rocked T N Z m = rocked T N Y m ≫ f.map := by
  ext A u : 2
  exact (P.lift_congr (shift_gust T N m f e over u.src) rfl
    (congrArg (·.app u.src.1) over)).trans (f.lift ..).symm

lemma vane_to {n} (le : m ≤ n) :
    (vane T N Y n).To (vane T N Z m) f.map g := by
  induction le with
  | refl => exact ⟨sweep T N m f e over, sweep_src .., sweep_rocked ..⟩
  | @step k _ ih =>
    obtain ⟨i,h,h'⟩ := ih
    refine ⟨sink T N Y k ≫ i, ?_,?_⟩
    · rw [Category.assoc,h]; rfl
    rw [Category.assoc,h',← Category.assoc]
    exact congrArg (· ≫ f.map) (sink_rocked T N Y k)

omit over in
lemma sim : (fleet O T N).Sim (fleet P T N) f.map := by
  intro _ _
  filter_upwards with m _ _ _ h
  filter_upwards [eventually_ge_atTop m] with n le p hp
  obtain rfl := List.mem_singleton.mp hp
  exact Or.inl ⟨_,List.mem_singleton_self _,vane_to T N m f e h le⟩
end
end Crewed

namespace Model

variable {M : Model O T} {m : ℕ}

def Slack.drift (s : M.Slack N m) : sway T N M.jobLift m ⟶ M.space where
  app u := s.lift u.src.1 u.src.2 u.actor u.fits
  naturality f u := (s.natural f u.src.1 u.src.2 u.actor u.fits).symm

lemma Slack.drift_map (s : M.Slack N m) :
    s.drift ≫ M.map = rocked T N M.jobLift m := by
  ext; exact s.over ..

lemma Slack.sway (s : M.Slack N m) : Sway T N M.jobLift m :=
  ⟨_,s.drift_map⟩

lemma Loose.steps (s : M.Loose N) : Steps T N M.jobLift :=
  let ⟨_,⟨s⟩⟩ := s
  ⟨_,s.sway⟩

end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
