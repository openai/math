module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.UnaryFan
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Climate

/-!
# Basic geometry of unary probes
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

open Crewed

namespace Crewed

class AirAPI (S : Shape R) : Prop where
  ready {O : Layer S} : O.Valid → ∀ T N, (fleet O T N).Ready
  modest {O : Layer S} {T : Trait S} {M : Model O T} : M.Polarized → M.jobLift.Modest
  noble {O : Layer S} {T : Trait S} {M : Model O T} : M.Nice → M.jobLift.Noble
  climate {O : Layer S} {T : Trait S} {M : Model O T} : M.Nice → M.farm.Climate
  test {O : Layer S} {T : Trait S} {N : Precision S} {M : Model O T} :
    M.Nice → ∀ ⦃m⦄ (s : M.Slack N m),
      M.farm.Test ((vane T N M.jobLift m).link s.drift)
  model {O : Layer S} {T : Trait S} {N : Precision S} {Y} :
    O.Valid → (fleet O T N).Aloft Y →
    ∃ M : Model O T, M.jobLift = Y ∧ M.Nice ∧ M.Loose N
  map {O P : Layer S} {T : Trait S} {X : Model O T} {Y : Model P T} :
    X.Valid → Y.Valid →
    ∀ ⦃f : O.Map P⦄, f.e = 1 →
    ∀ ⦃g⦄, g ≫ Y.map = X.map ≫ f.map →
    X.act.Equivariant Y.act g ∧ ∃ a : X.Map Y, a.map = g ∧ a.layer = f

end Crewed

alias Layer.Valid.fleet_ready := AirAPI.ready
alias Layer.Valid.model := AirAPI.model
alias Model.Valid.exists_map := AirAPI.map
alias Model.Polarized.modest := AirAPI.modest
alias Model.Nice.noble := AirAPI.noble
alias Model.Nice.climate := AirAPI.climate
alias Model.Nice.test := AirAPI.test

namespace Model.Nice

variable [AirAPI S] {M : Model O T} (x : M.Nice)
include x

lemma aloft (s : M.Loose N) : (fleet O T N).Aloft M.jobLift :=
  aloft_iff.mpr ⟨x.noble,s.steps⟩

lemma controls [LiftAPI R.toGround] (s : M.Loose N) :
    Control M.farm.Test (fun Z => (fleet O T N).Aloft (M.jobLift.trans Z)) := by
  have r := x.layer.fleet_ready T N
  refine r.controls (x.aloft s) ?_
  obtain ⟨m,hm⟩ := s.eventually
  filter_upwards [eventually_ge_atTop m, r.fine x.noble] with n le fine P hp d e _
  have fine := fine P hp
  obtain rfl := List.mem_singleton.mp hp
  obtain ⟨t⟩ := hm n le
  have eq := x.noble.unique r.toClean fine.toClean fine.away e t.drift_map
  rw [eq]
  exact x.test t

end Model.Nice

lemma Layer.Map.job_t (f : O.Map P) (e : f.e = 1) :
    f.map ≫ P.t = O.t := by
  ext A x : 2
  rw [comp_app,f.t,e]
  exact R.ram_one _

lemma Layer.Map.away_job (f : O.Map P) (e : f.e = 1) :
    O.job.param.Away P.job.param f.map :=
  Job.away_of_t _ _ _ (f.job_t e)

namespace Model

variable [AirAPI S]

lemma Polarized.pull_loose [DeltaAPI R.toGround]
    {Y : Model P T} (y : Y.Polarized) (o : O.Valid) (f : O.Map P)
    (e : f.e = 1) (s : Y.Loose N) :
    ∃ X : Model O T, X.Nice ∧ X.Loose N ∧
      ∃ a : X.Map Y, a.layer = f ∧ X.act.Equivariant Y.act a.map ∧
        Pulled f.map X.jobLift Y.jobLift a.map := by
  have c := o.fleet_ready T N
  obtain ⟨Z,g,n,p⟩ :=
    y.modest.pull c.toClean (y.layer.fleet_ready T N).toClean (f.away_job e)
  have steps : Steps T N Z := by
    obtain ⟨m,s,fine⟩ := (s.steps.eventually.and (c.fine n)).exists
    refine ⟨m,?_⟩
    obtain ⟨d,h⟩ := s
    have w := fine _ (List.mem_singleton_self _)
    refine p.lift w.toClean _ (sweep T N m f e p.over ≫ d) w.away ?_
    rw [Category.assoc,h]
    exact sweep_rocked ..
  obtain ⟨X,eq,x,t⟩ := o.model (aloft_iff.mpr ⟨n,steps⟩)
  subst Z
  refine ⟨_,x,t,?_⟩
  obtain ⟨a,b,rfl,l⟩ := x.toValid.exists_map y.toValid e p.over
  exact ⟨_,l,a,p⟩

lemma Nice.join_loose [LiftAPI R.toGround]
    {X : Model O T} {Y : Model P T}
    (x : X.Nice) (y : Y.Nice) (s : X.Loose N) (t : Y.Loose N)
    (f : O.Map P) (e : f.e = 1) :
    ∃ M : Model O T, M.Nice ∧ M.Loose N ∧
      (∃ a : M.Map X, a.layer = .refl O ∧ M.act.Equivariant X.act a.map) ∧
      (∃ a : M.Map Y, a.layer = f ∧ M.act.Equivariant Y.act a.map) := by
  have ex : ∃ Z, (fleet O T N).Aloft Z ∧
      (∃ h, h ≫ X.map = Z.map) ∧ (∃ g, g ≫ Y.map = Z.map ≫ f.map) := by
    obtain ⟨Z,g,_,z,p⟩ := (Crewed.sim T N f e).join (x.layer.fleet_ready T N)
      (y.layer.fleet_ready T N).toClean (f.away_job e) (x.aloft s) (y.aloft t)
    exact ⟨_,z,⟨Z.map,rfl⟩,g,p.over⟩
  obtain ⟨Z,z,⟨h,hh⟩,g,hg⟩ := ex
  obtain ⟨M,eq,m,t⟩ := x.layer.model z
  subst Z
  refine ⟨_,m,t,?_,?_⟩
  · obtain ⟨a,b,rfl,l⟩ := m.toValid.exists_map x.toValid (f := .refl O) rfl hh
    exact ⟨_,l,a⟩
  · obtain ⟨a,b,rfl,l⟩ := m.toValid.exists_map y.toValid e hg
    exact ⟨_,l,a⟩

lemma Polarized.map_unique [DeltaAPI R.toGround]
    {X : Model O T} {Y : Model P T}
    (y : Y.Polarized) (x : X.Nice)
    (a b : X.Map Y) (e : a.layer.e = 1) (same : a.layer = b.layer) :
    a = b := by
  refine Map.ext same (y.modest.unique ?_ x.noble.toClean
    (X.jobLift.away.comp (a.layer.away_job e)) a.over ?_)
  · exact (y.layer.fleet_ready T (.exactOnly S)).toClean
  · rw [same]; exact b.over

end Model

lemma Layer.Valid.any_model [AirAPI S] [LiftAPI R.toGround]
    (o : O.Valid) (T : Trait S) (N : Precision S) :
    ∃ M : Model O T, M.jobLift = O.job.root ∧ M.Nice ∧ M.Loose N :=
  o.model ((fleet O T N).aloft_root (o.fleet_ready T N).toClean)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
