module

public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Maps
public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Length

/-!
# Tower portal API

Tower analogue of stage portal, used to transfer WC operations through strict
rank ultraproducts. All in namespace `OAI.NumberTheory.ShaFiniteness`. Given `s : ScoreScale I`,
`P : StagePortal s C D`, `[D.Strict]`, `S : P.Swing M N`.
`S.TLink X x` links a source family `X : TowerFam M` to one target tower
`x : Tower N`. Write `l`, `m` for tower links.

All source conditions hold eventually for `s.filter`. The target's
units are arbitrary: length transfer results include unit weights.
Use aliases like `X.Lats` for families, or type families directly
(`∀ i, (X i).Lat`); the same when writing functions on families.

* Defs, Join. `l.root` a reference lattice family. `l.Bound L`
  if family L is uniformly near that root, equivalently near any bounded family.
  `l.lat L` the image lattice when L bounded. `l.Join L L'`
  the relation (bounded, with image L'). For `h : l.Join L L'`:
  `h.bound`, `h.lat` (transfer equality); `h.down a`; `h.le k`,
  `h.eq k` (given eventually ≤ or =, respectively).
  `l.join_root`; for `h : l.Bound L`, `h.join`, `h.near`.
  `l.sub U` the image full subobject of any family U.

  **`l.window h k`** is a stage link on windows for any two joins.
  **`l.window_cut_lat`, `l.window_cut_sub`** transfer the cuts shown there.
* Length. `Join.inf`, `Join.sup`. `Join.reads_gap`, `Join.reads_idx`,
  `Join.reads_sub_idx`, `l.reads_rank`, `l.reads_sub_rank` (all with unit weights).
  `l.sub_mono`, `l.sub_top`, `l.sub_bot`, `l.sub_congr`.
* Bound, Maps. `l.Bounded m f` if map family f has bounded lag.
  `TLink.bounded_of_sends` test via any two bounded lattice families.
  `l.map m f` the image tower map when f bounded. `l.Maps m f f'`
  the relation (bounded, with image f'). For `h : l.Bounded m f`,
  `h.maps`. For `p : l.Maps m f f'`:
  * `p.bounded`, `p.map` (transfer equality), `p.eq q` (given eventually =).
  * `p.sends` (Sends transfers on joins). **`p.win`** transfers corresponding
    window map under stage links (when Sends holds at every index); for exceptional
    indices use **`p.peek`** on totalized window maps `Tower.Hom.peek` (see Peek).
  * `p.carries` transfers Carries.
  * `p.add`, `p.comp`, etc. `l.maps_id`, `l.maps_zero`.
  * `maps_of_peek` constructor (realize transfer on all depths at one choice of lattices).
* Resonance. `TLink.window_trim`, `TLink.window_peek` transfer trims.
  `l.resonant` transfers totalized shifts `Lat.peekShift`.

## How built

* `Has`: start from a family of towers and root lattices, ranks fitting
  the score scale. Take limits through the stage portal of individual
  windows on the chain of translates of the root. Their trim and shift
  maps transfer and again form a system of bars; thus a target tower by
  the tower builder. This simultaneously gives a `Grid` (transfer
  certificate for the windows along the chain).
* `Extend`: extend a Grid to a TLink. In `GridCuts`, first transfer
  families of closed admissible subgroups (`Rigid`) by observing their
  window cuts on this grid. They give a compatible system of cuts on
  that chain of target windows, thus a target subgroup
  (`Tower.Profile`). In particular we can transfer bounded lattices
  and full subobjects. Now extend the window links to any bounded
  lattices: first vary the second lattice using quotients (`GridHalf`),
  then also the first lattice using subspaces (`GridFull`).
* `Anchor`, `Maps`: once given tower links, we can also transfer
  bounded maps. On any two lattice families witnessing boundedness
  (from the links, one for source and one for target), realize the map
  by its windows along the chains of translates. This is independent
  of choice (compare comparable pairs; any two pairs have a common
  upper bound) so is correct in all windows simultaneously.
-/
