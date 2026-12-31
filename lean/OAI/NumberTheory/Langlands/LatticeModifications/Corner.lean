module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Slab

/-!
# Corner tests for binary dust

First thin by slabs; then thin further, with offsets, for translation.
Corner tests at this latter scale suffice to lower bound
* (ice) the price of the dust differential with top variable
  restricted to high cost;
* (coal) the price of a derivative stack, dust with a further ordinary
  increment and an extra block of inputs mapping into the equation rows.

Picture:
* simplex of leading pieces at each relevant word;
* grain width g; multiplier for lo (resp. hi) translates in direction
  of vertex 0 (resp. 1); stack extra multiplier translates in direction
  of vertex j (different, unless simplex is 1d in which case j=1);
* m variables restricted in coal case to xⱼ < g; rail k adds restriction
  x₀ < k g; top m variable tests rail D (#axes);
* n variables (extra block) unrestricted; their outputs cover only
  offstage xⱼ ≥ g.

API to construct these costs using independent local leading-term
conditions. In particular, no simultaneous degeneration for a rotor
is needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open scoped Ac

namespace Gadget

variable {N : Ac} [Tensor N] {X Y Z : N}
variable {C : Ac} [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C)

/-- Bounded defect of landing. -/
def Hits (S : G.c.Cut X) (f : Mor X Y) (T : G.c.Cut Y) (e : ℝ) : Prop :=
  G.c.cost S f T ≤ e

/-- If in S and lands in T, must already lie in U. Up to bounded defect. -/
def Finds (S : G.c.Cut X) (f : Mor X Y) (T : G.c.Cut Y)
    (U : G.c.Cut X) (e : ℝ) : Prop :=
  G.c.size (S ⊓ G.c.comap f T ⊔ U) ≤ G.c.size U + e


end Gadget

namespace Kiln
variable {N : Ac} [Tensor N] {X Y Z : N}
variable {C : Ac} [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C)

/-- Test interval. -/
structure Band (X : N) where
  base : G.c.Cut X
  cut : G.c.Cut X
  le : base ≤ cut

/-- For dust columns (m). Family of cuts within the band; use k up to D only. -/
structure Rail (X : N) extends Band G X where
  atK : ℕ → G.c.Cut X
  lower (k) : base ≤ atK k
  upper (k) : atK k ≤ cut
  zero : atK 0 = base

/-- For equation rows. -/
structure Screen (X : N) extends Band G X where
  off : G.c.Cut X
  offK : ℕ → G.c.Cut X
  base_off : base ≤ off
  off_le (k) : off ≤ offK k

variable {G}

/-- Band size. For test on a restricted ambient domain H, use
`spanUnder`. -/
def Band.span (b : Band G X) : ℝ :=
  G.c.size b.cut - G.c.size b.base

def Band.spanUnder (b : Band G X) (H : G.c.Cut X) : ℝ :=
  G.c.size ((b.cut ⊓ H) ⊔ b.base) - G.c.size b.base

def Rail.lastBand (r : Rail G X) (k : ℕ) : Band G X :=
  ⟨r.base, r.atK k, r.lower k⟩

/-- Suitable to iterate output-band gains in blocks of thickness t.
Top of band contains whole tail starting at depth s. -/
structure Screen.Roll (b : Screen G X) (s t : ℝ) : Prop where
  tall : G.Slim s b.cut
  next : (tau t _).push b.cut ≤ b.base

variable {E : N}

/-- Leading-term test, carried multiplier arrow. e is allowed
error in absolute length. -/
structure Plays (a : Band G X) (b : Screen G Z)
    (u : Mor (X ⊗ₒ E) (Z ⊗ₒ E)) (e : ℝ) : Prop where
  sends : G.Hits (G.c.wr a.cut E) u (G.c.wr b.cut E) e
  base : G.Hits (G.c.wr a.base E) u (G.c.wr b.base E) e

/-- Corner test for lo arrow. -/
structure Low (a : Rail G X) (b : Screen G Z) (D : ℕ)
    (u : Mor (X ⊗ₒ E) (Z ⊗ₒ E)) (e : ℝ) : Prop
    extends Plays a.toBand b u e where
  shifts (k : ℕ) (hk : k < D) :
    G.Finds (G.c.wr a.cut E) u (G.c.wr (b.offK (k+1)) E) (G.c.wr (a.atK k) E) e

/-- Corner test for hi arrow. -/
structure High (a : Rail G X) (b : Screen G Z) (D : ℕ)
    (u : Mor (X ⊗ₒ E) (Z ⊗ₒ E)) (e : ℝ) : Prop
    extends Plays a.toBand b u e where
  shifts (k : ℕ) (hk : k < D) :
    G.Hits (G.c.wr (a.atK (k+1)) E) u (G.c.wr (b.offK (k+1)) E) e
  detects (k : ℕ) (hk : k < D) :
    G.Finds (G.c.wr (a.atK (k+1)) E) u (G.c.wr b.off E) (G.c.wr a.base E) e

/-- Corner test for extra stack arrow. -/
structure Side (a : Band G X) (b : Screen G Z)
    (u : Mor (X ⊗ₒ E) (Z ⊗ₒ E)) (e : ℝ) : Prop
    extends Plays a b u e where
  shifts : G.Hits (G.c.wr a.cut E) u (G.c.wr b.off E) e
  detects : G.Finds (G.c.wr a.cut E) u (G.c.wr b.base E) (G.c.wr a.base E) e

end Kiln

end OAI.NumberTheory.Langlands.LatticeModifications
