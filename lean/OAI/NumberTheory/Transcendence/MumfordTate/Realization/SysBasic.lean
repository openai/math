module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysReduction
public import OAI.NumberTheory.Transcendence.Geo.Kahler.HodgePolar
public import OAI.NumberTheory.Transcendence.MumfordTate.G.CoreDefs
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysArtin
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysBase
import OAI.NumberTheory.Transcendence.Groups.RSys.Polarization
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate

/-! # Polarizability and basic geometric package -/

public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate

open Cell Groups

variable [RealizationKit] [HodgePolar] {pp : Deep.PP} [SysFacts pp]
  {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]

theorem sys_polarizable {k : Type} [Field k] {s : k →+* ℂ}
    {A : SchFT k} [Smooth A.π] [IsProjective A.π] {i : ℤ}
    (r : (single A).Frames s i n) (hK : K ≤ qbar) (hs : LandsIn s K) :
    (r.sys pp K).Polarizable (.hod weilParam) ((tateSys.base bot_le).linePow (-i)) :=
  RSys.Polarizable.of_reads ((HodgePolar.polarizes s).polarizable A i r.b)
    (r.reads_sys pp hK hs) ((reads_tateSys pp hK hs).linePow (-i))

variable [Geo.Mixed] [FrameRule.Reduction]

theorem GeometricAt.polarizable {X : Sys K n} (hx : GeometricAt pp K X) (hK : K ≤ qbar)
    {w} (hw : X.PureWeight RI.hod w) :
    X.Polarizable (.hod weilParam) ((tateSys.base bot_le).linePow (-w)) := by
  obtain ⟨A,i,a,_,_,rfl,_,r,hr⟩ := hx.pure_source hK hw
  exact ((sys_polarizable r hK .rat).tateTwist tateSys_tateAction.weil a).subquotient hr

theorem Geometric.polarizable [NumberField K] {X : Sys K n} (hx : Geometric pp K X)
    {w} (hw : X.PureWeight RI.hod w) :
    X.Polarizable (.hod weilParam) ((tateSys.base bot_le).linePow (-w)) :=
  GeometricAt.polarizable hx (nf_le_qbar K) hw

variable (pp)

theorem geometric_basic : G.Basic (Geometric pp) tateSys where
  toGeoClosed := geoClosed_geometric pp
  artin := geometric_artinSupply pp
  tate := geometric_tateSys pp
  tateAction := tateSys_tateAction
  etale _ hx := Geometric.etale hx
  weights _ hx := Geometric.goodWeights hx
  polarizable _ hx _ := Geometric.polarizable hx

end OAI.NumberTheory.Transcendence.MumfordTate
