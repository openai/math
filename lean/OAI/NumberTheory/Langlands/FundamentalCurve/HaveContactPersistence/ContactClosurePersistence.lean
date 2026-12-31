module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveContactPersistence.ContactPersistence
import OAI.NumberTheory.Langlands.FundamentalCurve.PersistenceClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactClosureLevels
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactPersistenceClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.CompactPersistenceClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Persistence

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem HaveContactPersistence.proved : HaveContactPersistence := by
  let := TowerPersistenceAPI.proved
  let := HaveContactDepth.proved
  let := contactPersistenceAPI
  let := compactPersistenceAPI
  exact Contact.persistence

end OAI.NumberTheory.Langlands.FundamentalCurve
