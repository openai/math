module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.LimitDisks

/-!
# Pointed ultralimits

See `PointedLimit` for modification notice and
OAI credits on ultralimit code.

* `PointedLimit`: `UL U o` for an ultrafilter U and base section o. `Near U x o`
  means eventually bounded distance; `Lim x a` means x represents a; the
  distance of two sections tends to that of their limits. Complete for
  `Free U` (our convention includes countable incompleteness).
* `LimitGeometry`: CAT and `Lim.chord`. `LimC` for functions on a topological
  space: values converge for any converging inputs. By compactness
  distances then converge uniformly (continuous limits). `limSet`:
  limits representable inside given sets eventually. For Free U a closed
  subset, by diagonal. Likewise closedness of lifts with constraints for
  continuous functions.
* `LimitCenters`: for Free U and CAT factors, any continuous function on a compactum
  lifts to such functions (`exists_limC`): by closedness, chord patching,
  and the case of constants. If landing in a limSet of geoconvex sets, we
  can enforce eventual image in those sets. Hence W-space structure
  passes to the ultralimit: lift loops and take limit of centers (the
  inequality passes to the limit by uniform convergence of distances).
  Also `wMap`, `wMap₂` promotion and `wClosed_limSet`.
* `LimitDisks`: with disk spaces, if loops converge, then so do their canonical
  fillings (LimC). Interior convergence uses continuity of Möbius change
  of center on the circle. Boundary convergence uses barriers: compare
  distance to the value at the boundary point, subharmonic and with
  uniformly converging boundary data, with any harmonic extension that
  strictly dominates limiting boundary data. These majorants can be arbitrarily close at
  our point. Thus ultralimit is a disk space (LimC transfers center law),
  and disks lift.
-/
