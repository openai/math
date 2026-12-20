module
public import OAI.NumberTheory.ShaFiniteness.Initial.GaugeBook
import OAI.NumberTheory.ShaFiniteness.Wear.Guard
import OAI.NumberTheory.ShaFiniteness.Wear.Leak
import OAI.NumberTheory.ShaFiniteness.Gauge.Forward

public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init
open Filter OAI.NumberTheory.RankCircuits NSA Growth

set_option synthInstance.maxSize 4096

instance wearTheory : WearTheory where
  opening u S _ room hm b _ hC hb :=
    S.opening hm hC hb (fun g _ r => S.gauge_forward (b.leakLaw hm u.guarded) room g r)

end OAI.NumberTheory.ShaFiniteness.Init
