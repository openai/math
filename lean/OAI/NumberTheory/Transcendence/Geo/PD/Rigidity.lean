module

public import OAI.NumberTheory.Transcendence.Deep.Leading.Rigidity
public import OAI.NumberTheory.Transcendence.MumfordTate.M.AffineProper
public import OAI.NumberTheory.Transcendence.Geo.PD.SupportGauge
import OAI.NumberTheory.Transcendence.Deep.Primitive.HCover
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient

/-! # Applications to leading comparison and affine reduction -/

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry SFT Cell Betti

public theorem PureRigidity.assemblyStep [AnRegular] [Poincare] [KunB] [HBFinite] :
    PureRigidity := by
  intro K _ _ s g hg U _ _ d hd i
  have : IsQuasiProjective U.π := .of_affine _
  obtain ⟨Z, u, p, hu, hp, e⟩ := Deep.HCover.compactify U.π
  have := IsProjective.isProper p
  have : IsSFT p := {}
  let X : SchFT K := ⟨Z, p⟩
  let j : U ⟶ X := ⟨u, e⟩
  have : IsOpenImmersion j.hom := hu
  obtain ⟨D,b,h⟩ := exists_truePair j
  have hpd : PDPair b j d := ⟨h, IsProjective.isProper p, inferInstance, hd⟩
  exact (BaseGauge.act_single_bijective hg hpd i).injective

public theorem TopAffine.GaugePD.assemblyStep [AnRegular] [Poincare] [KunB] [HBFinite] :
    TopAffine.GaugePD := by
  intro _ _ _ _ _ _ p _ _ h _ _ _ _ _ _ a b
  exact (isomorphic_duality _ p h a b).subquotient

end OAI.NumberTheory.Transcendence
