module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSingleton
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactGather
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactRepresents
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ArchReady
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysFacts

/-!
# Archimedean synthesis
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH

open Groups

local notation "qc" => algebraMap ℚ ℂ
local notation "ic" => algebraMap ℤ ℂ
local notation "iq" => algebraMap ℤ ℚ
local notation "cp" => Polynomial.C (R := ℚ)

open Deep
open Betti

variable {B : L.Base} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {pp : PP}

lemma deRham {X : Sys ⊥ m} {Y : Sys ⊥ n} {b : Matrix n m ℂ} (h : X.IsHom Y b) :
    ∃ d : Matrix n m ℚ, Y.P.val * b = d.map qc * X.P.val := by
  obtain ⟨d,e⟩ := isRationalPoint_matrix_iff_range.mp (isRationalPoint_bot.mp h.rat_dR)
  exact ⟨d, by rw [e, RSys.dR_comm]⟩

lemma geometric_sub {X : Sys ⊥ m} {Y : Sys ⊥ n} {b : Matrix n m ℂ}
    (g : Geometric pp ⊥ Y) (h : X.IsHom Y b) (i : Function.Injective b.mulVec) :
    Geometric pp ⊥ X :=
  (sysRule pp ⊥).closed.subquotient g (.of_mono h i)

lemma Ribbon.Ready.changeSys {F I : Type} [Fintype F] [DecidableEq F] [Fintype I]
    {R : Ribbon B n F I} {X Y : Sys ⊥ n} (r : R.Ready Y.P)
    (h : X.IsHom Y 1) :
    ∃ R', Ribbon.Ready R' X.P ∧ R'.toFront = R.toFront := by
  let Z : Subbasis n n := ⟨R.basis,1,1⟩
  obtain ⟨d,e⟩ := deRham (X := X) (Y := Y) (b := (1 : Matrix n n ℚ).map qc) (by rw [cast_one]; exact h)
  have z : Z.Fits 1 R.basis := by simp [Subbasis.Fits,Z]
  obtain ⟨R',r',f,-⟩ := r.restrict z e
  exact ⟨R',r', f.trans (by simp [Front.limitQuotient,Z,fromBlocks_one])⟩

variable [RealizationKit] [SysFacts pp]

lemma capsuleSys [StiffGeometry] {S : Setup}
    (c : S.Capsule tau) (s : S.Strong)
    {X : Sys ⊥ S.T} (x : S.Represents pp X) :
    ∃ Y : Sys ⊥ S.T, Y.P = c.H.core.P ∧ X.IsHom Y 1 := by
  have u := sysRule_natural pp bot_le
  let C := (sysRule pp ⊥).obj (@c.d).here
  have p : C.P = c.A.base := (@c.d).here_period
  have rc : RSys.Reads ((sysRule pp ⊥).reader qc) S.universal C := by
    rw [Setup.universal, ← (@c.d).here_b]
    exact u.reads .rat _
  refine ⟨shadowSys C, ?_, RSys.IsHom.of_reads S.univ.isHom_id
    ((s.represents_iff u X).mp x) (shadowSys_reads rc (by rw [p]; exact (c.H.good _).flag))⟩
  rw [shadowSys_P,p]
  exact (c.H.good _).shadow_eq

variable [ArchReady] [Native]

theorem singleReady (m : Monodromy) {S : Setup} (s : S.Strong)
    {X : Sys ⊥ S.T} (x : S.Represents pp X)
    (h : Power B S.base (stretch S)) :
    ∃ R, Ribbon.Ready R X.P ∧ R.toFront = piece S h := by
  obtain ⟨_,w⟩ := s
  have s : S.Strong := ⟨inferInstance, w⟩
  have t : PeriodFactor tau := periodFactor_of_reads (reads_tateSys_bot pp .rat)
  obtain ⟨c⟩ := ArchReady.get w t
  let D : Fort B := ⟨S,h,c.e,c.A⟩
  have k : D.Ok := ⟨s, fun {_} => @c.d⟩
  obtain ⟨Y,yp,y⟩ := capsuleSys c s x
  obtain ⟨R,r,f⟩ := k.singleton m c.H
  rw [← yp] at r
  obtain ⟨R',r',f'⟩ := r.changeSys y
  exact ⟨R',r',f'.trans f⟩

theorem synthesize (m : Monodromy)
    {V : Sys ⊥ n} {k : ℕ} {S : Fin k → Setup} {X b}
    (h : MeasurementData pp V S X b)
    (l : Suitable B S) {Z} (z : Subbasis.Fits Z b 1) :
    Geometric pp ⊥ V ∧ ∃ R, Ribbon.Ready R V.P ∧ R.toFront = blueprint S l Z := by
  obtain ⟨s,x,u,i⟩ := h
  refine ⟨geometric_sub ((sysRule pp ⊥).closed.iSum fun j => (x j).geometric) u i, ?_⟩
  choose R r f using fun i => singleReady m (s i) (x i) (l i)
  have g : (Ribbon.gather R).Ready (RSys.iSum X).P :=
    Ribbon.gather_ready r (fun i => by rw [f]; rfl)
  obtain ⟨d,e⟩ := deRham u
  obtain ⟨R',r',f',-⟩ := g.restrict z e
  exact ⟨R',r', by rw [f',blueprint, ← funext f]; rfl⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
