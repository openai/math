module
public import OAI.Yamabe.TorusCap.Cigar.TransmissionReference
import OAI.Yamabe.Manifolds.Bundle.SobolevConfigs
import OAI.Yamabe.TorusCap.DiskBundle.SpinSolution

namespace OAI

set_option autoImplicit false

open Yamabe.Gauge Yamabe.Monopole
namespace Yamabe.TorusCap.Cigar

public theorem cfg_capField (t : TorusAngles) :
    configuration (capField t) = DiskBundle.referenceConfiguration t :=
  config_toConfigurationSpace (sobolevConfig_of_xSm (DiskBundle.xSm_referenceConfiguration t))

end Yamabe.TorusCap.Cigar

end OAI
