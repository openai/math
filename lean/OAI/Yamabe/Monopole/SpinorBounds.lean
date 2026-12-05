module
public import OAI.Yamabe.Monopole.MaximumBounds
public import OAI.Yamabe.Monopole.SpinorLaplacian

namespace OAI

/-!
# Spinor bounds

This chain turns the quaternionic Weitzenböck identity into control of
spinor norm. Namespace `OAI.Yamabe.Monopole.Equation`.

Let `q : Equation X` be a good equation on a good combined bundle.

* `heat_ge`: pointwise, given uniform background control `ControlAt`,
  kinetic plus quartic energy of a solution spinor is controlled by
  `heat` (scalar Laplacian of squared norm) plus constant.
* `bound_at_max` gives a sup bound on the norm at any local maximum;
  `bound_of_compact` globalizes with optional boundary.
* `heat_energy`: a sharper energy estimate when the equation is
  ordinary and scalar curvature is nonnegative or close to it, with
  the error term proportional to the negative part squared.
* `heat_ordinary`: exact Weitzenböck identity in the ordinary case;
  `vanish_of_scalar_nonneg` global vanishing on closed manifolds.

Background control is flexible. `SpinControl` handles the spin connection,
either Levi-Civita with scalar curvature bounded below or a more general
connection preserving enough control for Weitzenböck. Obtain it by
`RegularFamily.exists_spinControl` (family on compact manifold),
`SpinControl.mix` (controlled interpolation), or direct estimates.
`Coercive` requires a quartic lower bound on curvature pairing;
`coercive_moment` in the ordinary case.

`MaximumBounds` supplies the background and moment bounds.
`SpinorLaplacian` applies the Weitzenböck formula and the maximum principle.
-/

end OAI
