module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Helpers
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.API

/-!
# Data for one use of sparse incidence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sparse

open Real Restr Incidence

/-- Data for the sparse theorem at a fixed high side, across all low partners. -/
structure Drill where
  K : GField
  F : GField
  r : Request K F
  C : Ac.{0}
  [abel : Abel C]
  [measured : Measured C]
  D : Diagram C r.V r.A K.G
  v : r.V
  T : ℝ
  M : ℝ
  bad : Finset Nat.Primes
  K₀ : GField
  K₁ : GField
  h₀ : K₀ ≤ K₁
  h : K₁ ≤ K
  z : Station r.A
  ι : Type
  [fintype : Fintype ι]
  Q : Meshed K.G ι

attribute [instance] Drill.abel Drill.measured Drill.fintype

namespace Drill

variable (d : Drill)

abbrev H := d.z.H
abbrev P := (d.r.place d.v).phaseData
abbrev p := d.D.loc d.v
abbrev a := d.r.base d.v
abbrev b := d.r.top d.v
abbrev X := d.r.board d.D d.v d.z.x
abbrev floor := d.r.baseFloor d.v
abbrev Y := d.D.box d.z.x d.floor
abbrev W := d.r.world
abbrev lab := GField.res d.h
abbrev R := route d.r d.bad (scale d.T d.H) d.lab
abbrev low (g) := basin d.h₀ g
abbrev slot : Layout d.X d.Q.Vert := d.p.slotLayout d.z d.Q d.a d.b

/-- Hypotheses used on the drill. -/
structure Valid : Prop where
  diagram : d.D.Valid d.W
  engine : Incidence.Works d.D d.W d.lab d.R (RegularSet d.K₁ d.T)
  ok : d.z.Ok d.W d.v
  packs : d.p.Packs (d.W.n d.v) d.z d.Q d.P d.a d.b
  setup : Setup d.r d.T d.bad
  good : d.Q.Good
  fits : Fits d.T d.H d.M d.Q
  size : Size d.T d.H d.M
  sat : Saturated d.h d.Q
  contact : d.P.ContactLE d.Q.S d.T
  T_min : 2 ^ 100 ≤ d.T
  low_T : lowOrder d.K₀ ≤ d.T

variable {d} (hd : d.Valid)

include hd

theorem Valid.T16 : 16 ≤ d.T :=
  (show (16 : ℝ) ≤ 2 ^ 100 by norm_num).trans hd.T_min

theorem Valid.T1 : 1 ≤ d.T :=
  (show (1 : ℝ) ≤ 16 by norm_num).trans hd.T16

theorem Valid.T0 : 0 < d.T := zero_lt_one.trans_le hd.T1

theorem Valid.H0 : 0 ≤ d.H := hd.ok.H_nonneg

theorem Valid.wx : 0 ≤ width d.z.x := hd.H0.trans_eq hd.ok.width.symm

theorem Valid.len_X : len d.C d.X = d.H :=
  (hd.diagram.len_board d.v hd.wx).trans hd.ok.width

end Drill

end OAI.NumberTheory.Langlands.WeightMonodromy.Sparse
