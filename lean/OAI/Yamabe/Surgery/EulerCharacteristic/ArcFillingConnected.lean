module

public import OAI.Yamabe.Surgery.ArcTorus.Manifold
import OAI.Yamabe.Surgery.EulerCharacteristic.BlocksConnected
import OAI.Yamabe.Surgery.TorusSurgery.OperationConnected

namespace OAI

public section

namespace Yamabe.Surgery.EulerCharacteristic

@[instance] theorem after_connected : ConnectedSpace arcFilling :=
  ArcTorus.operation.isMarking.connectedSpace ArcTorus.surgery_good TorusSurgery.thin_arc

end Yamabe.Surgery.EulerCharacteristic

end
end OAI
