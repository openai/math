module

public import OAI.Probability.Langlands.Cov.Chart
public import OAI.Probability.Langlands.CovarianceOuterProducts
public import OAI.NumberTheory.Langlands.Tits.TitsDefs

/-!
# Covariance response in a pointed CAT(0) scene: basic definitions

These definitions isolate exactly the **incidence** and **change-of-frame**
consequences of the word/auxiliary model needed for response and calibration.
The endpoints in the scene are actual scaled Busemann functions. They are
allowed to differ from their raw representatives before the pointed limit:
only the speeds and certain lower bounds on Tits pairings are required.
The axioms here are fields of input structures, not new Lean axioms.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open OAI.Probability.Langlands.Cov

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response

open Probability.Langlands

/-- Isometric covariance chart in the pointed space. The orientation convention
for a graph on this bath is **row**: positive projectors are reveal/heat,
so positive `H` points along `Cov.exp` of a *negative* multiple of `H`.
Columns are modeled as rows on the opposite bath. -/
structure Bath (ι : Type) [Fintype ι] [DecidableEq ι] {X : Type} [MetricSpace X] (p : X) where
  pt : Point ι → X
  pt_one : pt 1 = p
  dist_pt (P Q : Point ι) : dist (pt P) (pt Q) = dist P Q
  plus : Herm ι → Tits X
  ray_plus (H : Herm ι) {t : ℝ} (ht : 0 ≤ t) :
    (plus H).ray p t = pt (Cov.exp (-t • H))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [MetricSpace X] {p : X}


/-- The same chart in opposite orientations. -/
structure Bath.Opp (b c : Bath ι p) : Prop where
  pt (P : Point ι) : c.pt P = b.pt P⁻¹
  plus (H : Herm ι) : c.plus H = b.plus (-H)

/-- A graph dictionary in one orientation; `M` indexes probes.
Frame convention: increasing auxiliary covariance `P` by `F` on
the left and `Fᴴ` on the right has the same effect (on cost increments)
as transforming graph columns by `Fᴴ`.

Endpoints (`ep`) are only meaningful with linearly independent auxiliary
wires (`x`). We do not assume any continuity in the inputs.
-/
structure Graph (b : Bath ι p) (M : Type) [AddCommGroup M] [Module ℂ M] where
  ep {n : ℕ} (v : Fin n → M) (x : Fin n → Vec ι) : Tits X
  sq {n : ℕ} (v : Fin n → M) {x : Fin n → Vec ι} (hx : LinearIndependent ℂ x) :
    dist (ep v x) 0 ^ 2 = n
  nest {m n : ℕ} (v : Fin m → M) {x : Fin m → Vec ι} (hx : LinearIndependent ℂ x)
    (w : Fin n → M) {y : Fin n → Vec ι} (hy : LinearIndependent ℂ y)
    (h : ∀ i, ∃ c : Fin n → ℂ,
      (∑ j, c j • w j) = v i ∧ (∑ j, c j • y j) = x i) :
    m ≤ pairing (ep v x) (ep w y)
  aux {e : Vec ι} (he : ‖e‖ = 1) :
    ep (n := 1) (fun _ => 0) (fun _ => e) = b.plus (Herm.square e)
  aux_opp {n : ℕ} (v : Fin n → M) {x : Fin n → Vec ι} (hx : LinearIndependent ℂ x)
    {e : Vec ι} (he : ‖e‖ = 1) (he' : ∀ i, ⟪x i, e⟫_ℂ = 0) :
    0 ≤ pairing (ep v x) (b.plus (-Herm.square e))
  frame {n : ℕ} (v : Fin n → M) {x : Fin n → Vec ι} (hx : LinearIndependent ℂ x)
    (F : Frame ι) (P Q : Point ι) :
    (ep v x).busemann (b.pt (F • P)) (b.pt (F • Q)) =
      (ep v (fun i => ev (star F) (x i))).busemann (b.pt P) (b.pt Q)

namespace Graph

variable {b c : Bath ι p}

def line {M : Type} [AddCommGroup M] [Module ℂ M]
    (g : Graph b M) (v : M) (x : Vec ι) : Tits X :=
  g.ep (n := 1) (fun _ => v) (fun _ => x)

structure Dual {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (g : Graph b M) (h : Graph c M) : Prop where
  opp : b.Opp c
  pair {m n : ℕ} (v : Fin m → M) {x : Fin m → Vec ι} (hx : LinearIndependent ℂ x)
    (w : Fin n → M) {y : Fin n → Vec ι} (hy : LinearIndependent ℂ y)
    (horth : ∀ i j, ⟪v i, w j⟫_ℂ + ⟪x i, y j⟫_ℂ = 0) :
    0 ≤ pairing (g.ep v x) (h.ep w y)

end Graph

end OAI.NumberTheory.Langlands.GaloisReciprocity.Response
