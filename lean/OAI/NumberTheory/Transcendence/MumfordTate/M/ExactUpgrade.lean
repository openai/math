module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactFire
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSynthesis
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactIdentificationProof
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactActual
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSaturation

/-!
# Assembly of measurement data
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


open AlgebraicGeometry MeasureET ArithKit Site Deep

local notation "ih" => algebraMap ℤ ZHat

variable {B : L.Base} {pp : PP}
  {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {F I : Type} [Fintype F] [DecidableEq F] [Fintype I]
  {V : Sys ⊥ n} {R : Ribbon B n F I} {H : Back B n F}

lemma Actual.ready [EtaleAnFacts] (a : Actual pp V R H) : R.Ready V.P := by
  obtain ⟨rd,wd,k,-⟩ := a.disk.dr
  obtain ⟨D,f,h,-⟩ := a.origin
  exact ⟨⟨a.total.good.travels,a.total.good.runs,a.projection.connects,a.spans,
    fun i => ⟨_,(k i).1⟩,fun i => ⟨_,(k i).2⟩⟩, a.total.good.nil,D,f,h⟩

variable [RealizationKit] [Native] [EtCellPBC.{0}] [SmoothGeneric] [Stage.EtScalarMarker]
  [Cover.Clopen] [SysFacts pp] [pp.Comparing]

theorem Ribbon.Ready.upgrade (q : Monodromy)
    (r : R.Ready V.P) (v : Geometric pp ⊥ V) :
    ∃ H, Actual pp V R H := by
  obtain ⟨D,f,h⟩ := r.hosts
  choose L o G using fun i => (h.ok i).origin pp
  have g := q.good r.travels r.runs (regular_many r.runs
    (fun i => (o i).runs) (fun i => (h.ok i).regular) h.embed h.split) r.nil
  obtain ⟨K,c,k⟩ := r.kernel q g
  have u := good_constant B V.P R.basis q
  have a : R.E.Liftable pp := Journey.liftable_many
    (fun i => ⟨_, (o i).valid⟩) r.travels (fun i => (o i).travels) h.embed h.split
  obtain ⟨S,s⟩ := a.sub k.travels r.travels c split_first
  obtain ⟨Q,b⟩ := a.quotient r.travels u.travels r.quotient
    ⟨matInr _ _ _,matInr _ _ _⟩ matSnd_mul_matInr matSnd_mul_matInr
  obtain ⟨T,t⟩ := a
  have φ (i) := (h.embed i).morphism r.travels (o i).travels r.runs (o i).runs t (o i).valid
  refine ⟨⟨K,S,T,Q⟩,v,
    ⟨k,s,s.coherent k.travels⟩,⟨g,t,t.coherent r.travels⟩,⟨u,b,b.coherent u.travels⟩,
    b.constant_lift v,
    c.morphism k.travels r.travels k.runs r.runs s t,
    r.quotient.morphism r.travels u.travels r.runs u.runs t b,
    ⟨D,f,h,fun i => ⟨_,o i,φ i⟩⟩,
    r.spans,r.fixed,r.sections,r.disk (fun i => ?_)⟩
  rw [h.reader i]
  exact ((G i).pull _ (φ i).respects.et).marked t.cont

theorem Actual.inverse (q : Monodromy)
    (a : Actual pp V R H)
    {V' : Sys ⊥ m} {b : Matrix n m ℚ} (hb : V'.IsHom V (b.map qc))
    {Z} (z : Subbasis.Fits Z b R.basis) :
    ∃ R' H', Actual pp V' R' H' ∧ InverseImage V R H V' R' H' b Z := by
  obtain ⟨d,e⟩ := deRham hb
  obtain ⟨R',r',f,k,s⟩ := a.ready.restrict z e
  obtain ⟨H',a'⟩ := r'.upgrade q (geometric_sub a.geometric hb z.inj)
  have h := Ribbon.lower_kernel s a'.sub.good.travels a.sub.good.travels
    a'.inclusion.connects a.inclusion.connects
  exact ⟨R',H',a',f,k,h,
    a'.sub.valid.unique (by rw [h]; exact a.sub.valid) a'.sub.good.travels,
    d,e,(Ribbon.lower_connects s).morphism a'.total.good.travels a.total.good.travels
      a'.total.good.runs a.total.good.runs a'.total.valid a.total.valid⟩

variable [ArchReady]

theorem specified (q : Monodromy)
    {k : ℕ} {S : Fin k → Setup} {X b}
    (h : MeasurementData pp V S X b)
    (l : Suitable B S) {Z} (z : Subbasis.Fits Z b 1) :
    ∃ R H, Actual pp V R H ∧ R.toFront = blueprint S l Z := by
  obtain ⟨v,R,r,f⟩ := synthesize q h l z
  obtain ⟨H,a⟩ := r.upgrade q v
  exact ⟨R,H,a,f⟩

theorem result (q : Monodromy) : Result pp := by
  refine ⟨inferInstance, ?_, ?_, ?_, exists_suitable, exists_fits, fun _ => identification⟩
  · rintro n _ _ V ⟨k,S,X,b,h⟩
    obtain ⟨B,l⟩ := exists_suitable S
    obtain ⟨Z,z⟩ := exists_fits b h.2.2.2 1
    obtain ⟨R,H,a,-⟩ := specified q h l z
    exact ⟨B,_,_,_,_,_,R,H,a⟩
  · intros
    exact specified q ‹_› _ ‹_›
  · intros
    exact Actual.inverse q ‹_› ‹_› ‹_›

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
