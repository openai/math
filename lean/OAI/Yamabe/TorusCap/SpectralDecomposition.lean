module

public import OAI.Yamabe.TorusCap.SpectralAnalysis.ReferenceDependence
public import OAI.Yamabe.TorusCap.SpectralAnalysis.Gradient
public import OAI.Yamabe.TorusCap.SpectralAnalysis.Energy

namespace OAI

/-!
# Slice spectra (implementation overview)

The spectral projection identities are collected in
`OAI.Yamabe.TorusCap.FullTrace.Identities`.

### Two spectral decompositions

At axial center t consider the physical Hessian B on tangential traces and
the full tangential operator D on augmented traces. The latter also acts on the
normal component of the connection. On the flat torus both decompose into
finite symmetric blocks: we use real Hartley coefficients in pairs ±k.
The intrinsic spectral projections on high trace spaces, defined using the
pointwise eigencondition, agree with multipliers given by blockwise spectral
projections (`Decomposition`, `Modes`, `Spectral`). In particular these projections
are orthogonal both in the high space and in L².

### Physical slots

The tangential splitting must go beyond the B-spectral ± and kernel: gauge
transformations give a large longitudinal part of the kernel. In contrast
the D-kernel captures only parallel modes. `Slab` works on blocks, `Physical`
lifts to traces. Write
    D(normal,tan) = (d tan, B tan − g normal),
with d divergence, g gradient = −d*. Then dB = 0 and Bg = 0. The projection
to ker D respects the summands since the kernel does (B tan = g normal
forces both sides zero by orthogonality). Its restriction to tangential is
projection to the "soft" part ker B ∩ ker d, also given by parallel modes.
The remaining part in ker B ("longitudinal") contains the gradients and
has orthogonal complement ker d; for equality with gradients in high trace
spaces see below.

### Moving center

The soft projection for D at r commutes on each block with D at t: the
latter preserves r-parallel modes because the axial references commute.
Consequently the physical soft projection at r commutes on each block with
B at t (compress D) and with every physical slot projection at t.
To control center dependence outside the soft part at r:

* `Normalize`: let Q(t) be D divided blockwise by scalar rate μ(k)≥1.
  This is bounded symmetric, affine and a compact perturbation of the
  normalized principal part at zero center, since the change factors
  through inverse rate. At zero center Q²−1 is compact by symbol squaring,
  hence the same holds for all t.
* `Polar`: The soft projection S(t) projects to ker Q(t); it is compact by
  (1−Q²)S = S. At t=r, W = Q(t)+S(r) is invertible by Fredholm alternative.
  It has a lower bound locally. On the complement H = 1−S(r), Q(t)
  therefore has a uniform gap from zero. Thus S(t) has image in S(r)
  locally. This avoids having to explicitly catalog jumping loci.
* `Sign`, `Polar`: Let A(t) be D-positive minus D-negative projection.
  Then A(t)H is analytic in norm at t=r: compute on H via the sign of
  cW for a fixed small c>0, using the binomial series for inverse modulus
  on ‖(cW)²−1‖<1. The sign identification can be checked on eigenvectors
  of Q(t). Indeed adjoints of block extraction take D-block eigenvectors
  to (possibly zero) Q(t)-eigenvectors (rescaling eigenvalue by inverse rate); these
  furnish a total family. We also get A(t)=Q(t) modulo compacts by setting
  r=t: H is identity modulo compacts and the sign of cW equals W modulo
  compacts by the series and W²=1 modulo compacts.
* `SlideProfile`, `Slots`: by finite identities with normal reflection,
  tangent compression of A(t) is precisely the B-sign. This and soft
  projection recover all physical slots polynomially, so analyticity
  off the r-soft space and center independence modulo compacts hold for
  all physical slots.

### More uses of Q

* `Gradient`: For a longitudinal trace solve Qx=(0,trace) by invertibility
  on the hard part. In the D formula project to longitudinal: this kills B
  and preserves g; thus take the negative normal component of x divided
  by rate as primitive.
* `Energy`: To pass the gap to physical B-energy, use high trace adjoints
  of block extraction as in `Polar`. A small-eigenvalue eigenvector of a
  D-block gives by adjoint a (possibly zero) Q-eigenvector near eigenvalue zero; the lower
  bound makes its r-hard part zero; hence the block eigenvector is
  orthogonal to block coefficients of r-hard inputs. Transfer to nonzero
  B-block eigenvalues (these eigenvectors solve d=0 and lift with normal
  component zero). Sum blockwise energy bounds by Parseval.
-/

end OAI
