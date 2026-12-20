module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Fees
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Has
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Degree

/-!
# RC Portal

Realification, from OAI.NumberTheory.RankCircuits (HX categories and Square.Curve calculus).
For real bundles see the guide `OAI.NumberTheory.ShaFiniteness.Bundle.WC`; HX and Curve:
`OAI.NumberTheory.RankCircuits.HX.Finite`, `OAI.NumberTheory.RankCircuits.Square.WC`.

```
namespace OAI.NumberTheory.ShaFiniteness
open RC OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.HeckeWeil.AR Stage Tower WC
set_option synthInstance.maxSize 4096
```

* `RC.Portal`: `P : RCPortal V W`, Venue and target WC. `RCPortalTheory.create`.
  `RC.Fits a` acceptance for a Curve bundle.
* `RC.Cold`: `l : P.cold.Link X x`, pin-equiv between X at precision
  `RC.here` and target x. `l.pin`, `l.cut U`, `l.map m f`,
  `l.mem_cut`, `l.map_pin`, etc. `l.st_len`, `l.st_vol`, `l.cut_image`, ...
  `P.cold.obj X h` canonical target, elements definitionally HX elements
  (`h : X.dim ≼ 1`). `P.cold.root X h`.
* `RC.Heat`: `l : (P.hot v).Link X x`, HX bar (`Bar`) vs real tower.
  `l.lat U` image of lattice (`Brief U`). `l.base`. `l.map m f`.
  `(P.hot v).loc X h`, `(P.hot v).root X h`.

* Portal: `l : P.Link a A`, curve bundle a, WC bundle A.
  `l.fits`, `l.cold`, `l.hot v`, `l.base v`, `l.red v U`.
* `RC.Has`: `P.has a h` for `h : RC.Fits a`. Also can specify the WC footprint:
  `s : P.Seed a F` fields fits, cold, hot, base, red. Then
  `P.coat s`, `P.link s` to its bundle, with specified links.
  `P.seed a h c k` if you supply just cold and hot links (chooses red).
  `P.origin a h` uses canonical shapes and links.
* `RC.Fees`: `l.fee m f h`, `l.integral`, `l.sync m v h`.
* `RC.Degree`: `l.bias`, `l.bias_nonneg`, `l.lower`, `l.attain`,
  `l.bound`, `l.good`, `l.mass_lower`, `l.mass_exact`, `l.semistable`, `l.neutral`.
-/
