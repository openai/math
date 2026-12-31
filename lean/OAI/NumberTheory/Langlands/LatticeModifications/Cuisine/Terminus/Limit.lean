module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Carriage

/-!
# Joint capacity limit

Fix two credits at one pose-width and ask for a bound on the rank
of the **join** of their mask shares in the assembled object. The
test transfers between stations, with constants recalibrated just as
for a single share.

We reduce to the same scalar formula principles as elsewhere in
Terminus. Write the limit as a multiple of full meal length instead
of charge. Post a bond of this size, increased as needed up to the
actual liability (the joint rank, computed by two difference
statistics). Thus the claim becomes an *equality* formula: the bond
is always its basic amount. No choice of witnesses like a subspace
containing both shares needs to be transported.

* `Bank.limit_of_sparse` : to issue the claim it's enough to test one
  ship per positive charge
* `Train.limit` : the claim passes along a train with recalibration
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide Stereo
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} [GeneralizedBooleanAlgebra Z]

section

/-- Joint capacity bound. -/
@[expose] public def Limit (x : Lot K I) (r : Recipe x.U x.v.lamp Z)
    (Ω : Z) (q : Qty) (S T : Mark x) (δ : ℝ) : Prop :=
  ∀ {a w d c}, Ship x q a w d c →
    rk (portion x r Ω q S a ⊔ portion x r Ω q T a) ≤ c * δ

private def bond (x : Lot K I) (r : Recipe x.U x.v.lamp Z)
    (Ω : Z) (q : Qty) (S T : Mark x) (α : ℝ) (a : Batch x.M.N) : ℝ :=
  max (tally x r Ω q S T a + tally x r Ω q T (fun _ => ⊥) a)
    (len _ (meal x.U x.v.lamp a) * α)

variable {x : Lot K I} {y : Lot K J}
variable {t : Twin} {wide : Qty → Prop} {q : Qty}
variable {r : Recipe x.U x.v.lamp Z} {r' : Recipe y.U y.v.lamp Z}
variable (X : Bank x t r wide) (Y : Bank y t r' wide)
variable (Ω : Z) (h : wide q)
variable {S T : Mark x} {S' T' : Mark y}

include X h

private theorem regular_bond (s : Steady x t q S) (u : Steady x t q T) (α : ℝ) :
    Regular x q (bond x r Ω q S T α) := by
  have f := X.regular Ω h s u
  have g := X.regular Ω h u (steady_bot _ _ _)
  constructor
  · intro a z
    rw [bond, f.small z, g.small z, z, zero_mul, add_zero, max_self]
  · intro a a' w w' d d' c v v' pos
    rw [bond, bond, f.same v v' pos, g.same v v' pos, X.worth.price v, X.worth.price v']

open scoped Wage in
private theorem liability {a w d c} (v : Ship x q a w d c) :
    tally x r Ω q S T a + tally x r Ω q T (fun _ => ⊥) a =
      rk (portion x r Ω q S a ⊔ portion x r Ω q T a) := by
  let := X.ci
  have bot : portion x r Ω q (fun _ => ⊥) a = ⊥ := by
    rw [portion_eq]
    simp only [spread, Mor.push_bot, iSup_bot]
  rw [X.tally_eq Ω h _ _ v, X.tally_eq Ω h _ _ v, bot,
    gap_eq, gap_eq, sup_bot_eq, Sb.rk_bot, sub_zero, sub_add_cancel]

private theorem bond_eq {δ α : ℝ} (scale : X.vol q * α = δ)
    {a w d c} (v : Ship x q a w d c) :
    bond x r Ω q S T α a = len _ (meal x.U x.v.lamp a) * α ↔
      rk (portion x r Ω q S a ⊔ portion x r Ω q T a) ≤ c * δ := by
  rw [bond, max_eq_right_iff, liability X Ω h v, X.worth.price v, mul_assoc, scale]

private theorem limit_formula {δ α : ℝ} (scale : X.vol q * α = δ) :
    Limit x r Ω q S T δ ↔ Formula x q (bond x r Ω q S T α) α :=
  ⟨fun l _ _ _ _ v => (bond_eq X Ω h scale v).mpr (l v),
    fun f _ _ _ _ v => (bond_eq X Ω h scale v).mp (f v)⟩

/-- Sparse tests to establish a joint capacity bound. -/
public theorem Bank.limit_of_sparse (s : Steady x t q S) (u : Steady x t q T) (δ : ℝ)
    (tests : ∀ c : ℝ, 0 < c → ∃ a w d, Ship x q a w d c ∧
      rk (portion x r Ω q S a ⊔ portion x r Ω q T a) ≤ c * δ) :
    Limit x r Ω q S T δ := by
  have scale : X.vol q * (δ / X.vol q) = δ :=
    mul_div_cancel₀ _ (X.pos (X.white h)).ne'
  apply (limit_formula X Ω h scale).mpr
  apply (regular_bond X Ω h s u _).formula X.toGeo
  intro _ c pos
  obtain ⟨_, _, _, v, b⟩ := tests c pos
  exact ⟨_, _, _, v, (bond_eq X Ω h scale v).mpr b⟩

variable {B : Bight x y} (G : Bridge B) (pass : B.Pass wide r r')
include Y G pass

public theorem limit_iff {c : ℝ} (volume : Y.vol q = c * X.vol q)
    (s : Steady x t q S) (s' : Steady y t q S') (cs : Compares B q S S')
    (u : Steady x t q T) (u' : Steady y t q T') (cu : Compares B q T T')
    (δ : ℝ) :
    Limit x r Ω q S T δ ↔ Limit y r' Ω q S' T' (c * δ) := by
  let α := δ / X.vol q
  have scale : X.vol q * α = δ :=
    mul_div_cancel₀ _ (X.pos (X.white h)).ne'
  have scale' : Y.vol q * α = c * δ := by rw [volume, mul_assoc, scale]
  rw [limit_formula X Ω h scale, limit_formula Y Ω h scale']
  refine formula_iff X.toGeo Y.toGeo G (X.white h)
    (regular_bond X Ω h s u α) (regular_bond Y Ω h s' u' α) ?_
  intro a w d k b i v _ spot
  have ps := cs v spot
  have pu := cu v spot
  have p := pass h v spot
  have e : tally x r Ω q S T a = tally y r' Ω q S' T' b :=
    ps.difference_eq G.left G.right Ω pu p
  have e' : tally x r Ω q T (fun _ => ⊥) a = tally y r' Ω q T' (fun _ => ⊥) b :=
    pu.difference_eq G.left G.right Ω (compares_bot _ _ v spot) p
  rw [bond, bond, e, e', G.lengths i]

end

open XP

variable {σ : Theme I} {τ : Theme J} {x : Years K σ} {y : Years K τ}
variable {U : UFrame I} {V : UFrame J} {F H : Face} {m : σ.Records} {n : τ.Records}
variable {α : Type} {D : Map α} {a : Cart x U F m Z α} {b : Cart y V H n Z α}

/-- A joint capacity claim passes along a train with recalibration. -/
public theorem Train.limit {c} (f : Train D a b c) (i j : α) {q z z'}
    (pi : D.pose i q z) (pj : D.pose j q z') (Ω : Z) (δ : ℝ) :
    Limit (x.harbor U F m) a.recipe Ω q ((a.wage D i).cut q z) ((a.wage D j).cut q z') δ ↔
      Limit (y.harbor V H n) b.recipe Ω q ((b.wage D i).cut q z) ((b.wage D j).cut q z')
        (c * δ) := by
  obtain ⟨_, g⟩ := f
  have w := D.width i q z pi
  exact limit_iff g.left.purse g.right.purse Ω w
    (Classical.choice g.bridge) g.pass (g.volume q w)
    ((g.left.circulates i).steady pi) ((g.right.circulates i).steady pi)
    ((g.tie i).compares pi)
    ((g.left.circulates j).steady pj) ((g.right.circulates j).steady pj)
    ((g.tie j).compares pj) δ

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus
