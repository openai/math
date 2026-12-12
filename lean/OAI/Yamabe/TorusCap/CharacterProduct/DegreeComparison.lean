module

public import OAI.Yamabe.TorusCap.CharacterProduct.AdmissibleFactors
public import OAI.Yamabe.TorusCap.SignedEulerDegree
public import OAI.Yamabe.TorusCap.Divisor.SignedProduct

/-!
The divisor formula compares the interior factors of a weight string. The Euler comparison
gives the endpoint relations.
-/

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap
open Yamabe.Degree Yamabe.Gauge Yamabe.Manifolds
open Set Filter Topology
open scoped ContDiff

variable {G H X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace X] [CompleteSpace Y]
variable {a : AffineAction G X}

namespace CharacterProduct

/-! ## Interior of the string: rotation then divisor formula -/

namespace Line

def times (v w : Line a) : Line a where
  χ := v.χ * w.χ
  r x := v.r x * w.r x
  sm := v.sm.mul w.sm
  act g x := by
    change _ = (↑(v.χ g * w.χ g) : ℂ) * _
    rw [v.act, w.act, Circle.coe_mul]
    ac_rfl
  j := v.j
  unit := v.unit

def map (z m : Line a) (e : ℂ ≃L[ℝ] ℂ)
    (he : ∀ g y, e (↑(m.χ g) * y) = ↑(z.χ g) * e y) : Line a where
  χ := z.χ
  r x := e (m.r x)
  sm := e.contDiff.comp m.sm
  act g x := by rw [m.act, he]
  j := z.j
  unit := z.unit

omit [LieGroup G] [CompleteSpace X] in
theorem mul_commutes (z : Line a) (x y : ℂ) :
    z.j (x * y) = x * z.j y := by
  rcases z.unit with h | h <;> simp [h, mul_left_comm]

omit [LieGroup G] [CompleteSpace X] in
theorem anti_commutes (z v : Line a) (hj : v.j = -z.j)
    {κ : ℂ} (hκ : κ ≠ 0) (y : ℂ) :
    anti hκ (v.j y) = z.j (anti hκ y) := by
  rcases z.unit with h | h <;> simp [hj, h, anti_apply, mul_left_comm]

end Line

namespace DegreeProblem

variable (F : DegreeProblem a Y)

theorem line_map (z m : Line a) (e : ℂ ≃L[ℝ] ℂ)
    (he : ∀ g y, e (↑(m.χ g) * y) = ↑(z.χ g) * e y)
    (hj : ∀ y, e (m.j y) = z.j (e y))
    (ht : (F.line m).ContainsZeros) :
    (F.line m).absoluteDegree? = (F.line (z.map m e he)).absoluteDegree? := by
  let R := F.line (z.map m e he)
  refine (F.line m).post (b' := R.representation) (f' := R.equation) (j' := R.jy)
    ht ((.refl ℝ Y : Y ≃L[ℝ] Y).prodCongr e) ?_ (fun _ => rfl)
    (fun y => Prod.ext rfl (hj y.2))
  intro g y
  refine Prod.ext rfl ?_
  change e (m.rep.lin g y.2) = z.rep.lin g (e y.2)
  rw [Line.lin, Line.lin, he]

/-- Rotate the last equation to a product, then invoke divisor formula. -/
theorem middle (z v w : Line a)
    (hj : v.j = -z.j ∧ w.j = -z.j)
    (hc : ∀ g, z.χ g * v.χ g * w.χ g = 1)
    {κ : ℂ} (hκ : κ ≠ 0)
    (hp : ∀ x, F.equation x = 0 →
      0 ≤ (κ * z.r x * v.r x * w.r x).re → x ∈ F.constraintSet) :
    (F.line z).ContainsZeros ∧ (F.line v).ContainsZeros ∧
    (F.line z).absoluteDegree? = (F.line v).absoluteDegree? + (F.line w).absoluteDegree? := by
  refine ⟨F.line_test z fun x h hz => hp x h (by simp [hz]),
    F.line_test v fun x h hv => hp x h (by simp [hv]), ?_⟩
  let m := v.times w
  have ht : (F.line m).ContainsZeros := by
    apply F.line_test
    intro x h hm
    apply hp x h
    rw [mul_assoc, show v.r x * w.r x = 0 from hm]
    simp
  have he (g : G) (y : ℂ) :
      anti hκ (↑(m.χ g) * y) = ↑(z.χ g) * anti hκ y := by
    apply anti_equiv
    change z.χ g * (v.χ g * w.χ g) = 1
    rw [← mul_assoc, hc]
  let m' := z.map m (anti hκ) he
  -- First use linear homotopy from z to a line m' equivalent to the product m;
  -- then postcomposition to compare m' and m. This latter comparison
  -- respects the complex structures exactly because we put opposite
  -- structures on the two lines m and z.
  have hs : (F.line z).absoluteDegree? = (F.line m').absoluteDegree? :=
    F.row_segment z.j _ _ z.equiv z.sm m'.equiv m'.sm fun t ht' x h hy =>
      hp x h (rotation_nonneg hκ _ _ _ t ht' hy)
  have heq : (F.line z).absoluteDegree? = (F.line m).absoluteDegree? :=
    hs.trans (F.line_map z m (anti hκ) he (z.anti_commutes v hj.1 hκ) ht).symm
  rw [heq]
  -- On the w equation use v.j too (which is the same).
  rw [show (F.line w).absoluteDegree? = F.rowDeg w.j w.rep w.r from rfl,
      hj.2.trans hj.1.symm]
  exact Divisor.product_signedDegree F.exists_index.choose_spec v.equiv v.sm w.equiv w.sm
    ((F.line m).isolatedLocus ht) F.symbol v.j v.mul_commutes

end DegreeProblem

/-! ## Ends of the string: Euler formula -/

variable {inc : H →G G} {jh : ComplexStructure (Lie H)} {n : ℕ}

/-- Euler certificate for a character line, with gauge quotient respecting
complex structures. -/
def EulerConditions (inc : H →G G) (jg : ComplexStructure (Lie G))
    (z : Line (a.pull inc)) (N : ℕ) : Prop :=
  ∃ e : EulerProblem inc z.rep N, ∀ ξ, e.p (jg ξ) = z.j (e.p ξ)

/-- The row of n equations makes sense downstairs (larger gauge group). -/
def Descends (inc : H →G G) (d : Fin n → Line (a.pull inc)) : Prop :=
  ∃ c : SmoothRepresentation G (Fin n → ℂ), Equivariant a c (band d) ∧
    ∀ h y, c.lin (inc h) y = (bandRep d).lin h y

namespace DegreeProblem

variable (F : DegreeProblem a Y)
variable (hi : ∀ ξ, inc.dLie (jh ξ) = F.jg (inc.dLie ξ))
variable {z : Line (a.pull inc)}

/-- Go upstairs by passing to the smaller gauge group. We use the certificate
to get Fredholmness and inherit compact control. -/
def up (hz : EulerConditions inc F.jg z 2) : DegreeProblem (a.pull inc) Y where
  representation := F.representation.pull inc
  equation := F.equation
  constraintSet := F.constraintSet
  region := F.region
  exists_index := by
    obtain ⟨e, _⟩ := hz
    exact ⟨_, e.toFlagSplit.pull_flag F.exists_index.choose_spec⟩
  guard := by
    obtain ⟨e, _⟩ := hz
    exact {
      stable := fun h => F.guard.stable (inc h)
      free := fun x hx h he => by
        apply e.embed.injective
        rw [map_one]
        exact F.guard.free x hx he
      compact := e.isCompact_flag F.guard.compact F.guard.stable
      isol := F.guard.isol
    }
  jg := jh
  jx := F.jx
  jy := F.jy
  symbol := F.symbol.pull hi

/-- At endpoints, synchronize slot and edge by comparing
to a common problem downstairs. -/
theorem end_sync (hz : EulerConditions inc F.jg z 2)
    (d : Fin n → Line (a.pull inc))
    (v : Line (a.pull inc)) (hv : EulerConditions inc F.jg v (n - 1))
    (hd : Descends inc d)
    (hp : ∀ x, F.equation x = 0 → band d x = 0 → x ∈ F.constraintSet) :
    ((F.up hi hz).close d z).ContainsZeros ∧ ((F.up hi hz).close d v).ContainsZeros ∧
    SameVanishingAndFiniteness n ((F.up hi hz).close d z).absoluteDegree? ((F.up hi hz).close d v).absoluteDegree? := by
  have test (w : Line (a.pull inc)) : ((F.up hi hz).close d w).ContainsZeros :=
    (F.up hi hz).close_test _ _ fun x hf hd' _ => hp x hf hd'
  refine ⟨test z, test v, ?_⟩
  obtain ⟨c, he, hr⟩ := hd
  let R := F.row (bandStructure d) c (band d) he (band_smooth d)
  have ht : R.ContainsZeros := F.row_test _ _ _ _ _ hp
  have step (w : Line (a.pull inc)) {N : ℕ} (hw : EulerConditions inc F.jg w N) :
      ((F.up hi hz).close d w).absoluteDegree? = N * R.absoluteDegree? := by
    obtain ⟨e, hj⟩ := hw
    refine Eq.trans ?_ (e.signedDegree_flag R.exists_index.choose_spec w.equiv w.sm (R.isolatedLocus ht)
      R.symbol hi hj)
    exact ((F.up hi hz).close d w).post (test w) (.refl ℝ _)
      (fun h y => Prod.ext (Prod.ext rfl (hr h y.1.2).symm) rfl)
      (fun _ => rfl) (fun _ => rfl)
  exact ⟨R.absoluteDegree?, step z hz, step v hv⟩

end DegreeProblem

/-! ## Assembly -/

/--
Data for the string law, stated on scalar observables.
`z` models a lowering-root equation; `d k` is the family of n complex matter
equations for slot k. Adjacent slots j and j+1 differ by replacing one matter
equation (at coordinate j). All observables transform under the smaller
group by characters.

* At the ends of the string, the matter equations also transform as a unit
  under the larger group, and with the base equation force the constraint.
  The relevant character fibers have Euler certificates.
* At an interior slot, write `v` and `w` for the extra equations found
  at the neighbors. Require `z*v*w` to transform by trivial character.
  The extra lines have structure opposite to `z`.
  For some nonzero scalar `κ`, require the constraint wherever
  `(κ*z*v*w).re` is nonnegative at a zero of base + matter equations.
-/
structure Diagram (F : DegreeProblem a Y) (inc : H →G G) (jh : ComplexStructure (Lie H))
    (z : Line (a.pull inc))
    (d : Fin (n + 1) → Fin n → Line (a.pull inc)) : Prop where
  compatible : ∀ ξ, inc.dLie (jh ξ) = F.jg (inc.dLie ξ)
  pos : 0 < n
  adjacency (j i : Fin n) : i ≠ j → d j.castSucc i = d j.succ i
  initial_eulerConditions : EulerConditions inc F.jg z 2
  first (j : Fin n) : j.val = 0 → EulerConditions inc F.jg (d j.succ j) (n - 1)
  last (i : Fin n) : i.val + 1 = n → EulerConditions inc F.jg (d i.castSucc i) (n - 1)
  outer (k : Fin (n + 1)) : k = 0 ∨ k = .last n →
    Descends inc (d k) ∧
    ∀ x, F.equation x = 0 → band (d k) x = 0 → x ∈ F.constraintSet
  inner (k : Fin (n + 1)) (i j : Fin n) : i.val + 1 = k.val → j.val = k.val →
    let v := d i.castSucc i
    let w := d j.succ j
    (v.j = -z.j ∧ w.j = -z.j) ∧
    (∀ g, z.χ g * v.χ g * w.χ g = 1) ∧
    ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ x, F.equation x = 0 → band (d k) x = 0 →
      0 ≤ (κ * z.r x * v.r x * w.r x).re → x ∈ F.constraintSet

namespace Diagram

variable {F : DegreeProblem a Y} {z : Line (a.pull inc)}
  {d : Fin (n + 1) → Fin n → Line (a.pull inc)}
  (h : Diagram F inc jh z d)

def liftedDiagram := F.up h.compatible h.initial_eulerConditions

def problem (k : Fin (n + 1)) := h.liftedDiagram.close (d k) z

/-- Slot degree: add lowering-root equation as last row. -/
def D (k : Fin (n + 1)) := (h.problem k).absoluteDegree?

/-- Edge degree between slots j and j+1: add the changing equation
as last row, i.e., impose both slots of matter equations. We can arrange
it using either slot (`left_edge`, `right_edge`). -/
def B (j : Fin n) := (h.liftedDiagram.close (d j.castSucc) (d j.succ j)).absoluteDegree?

theorem left_edge (k : Fin (n + 1)) (i : Fin n) (hi : i.val + 1 = k.val)
    (ht : (h.liftedDiagram.close (d k) (d i.castSucc i)).ContainsZeros) :
    h.B i = (h.liftedDiagram.close (d k) (d i.castSucc i)).absoluteDegree? := by
  have he : k = i.succ := Fin.ext hi.symm
  subst k
  exact (h.liftedDiagram.deg_swap _ _ i
    (fun l hl => (h.adjacency i l hl).symm) ht).symm

theorem right_edge (k : Fin (n + 1)) (j : Fin n) (hj : j.val = k.val) :
    h.B j = (h.liftedDiagram.close (d k) (d j.succ j)).absoluteDegree? := by
  rw [show k = j.castSucc from Fin.ext hj.symm]
  rfl

theorem at_start (k : Fin (n + 1)) (hk : k.val = 0) (j : Fin n) (hj : j.val = k.val) :
    (h.problem k).ContainsZeros ∧ SameVanishingAndFiniteness n (h.D k) (h.B j) := by
  obtain ⟨hd, hp⟩ := h.outer k (.inl (Fin.ext hk))
  obtain ⟨ht, _, hs⟩ := F.end_sync h.compatible h.initial_eulerConditions _ _ (h.first j (hj.trans hk)) hd hp
  refine ⟨ht, ?_⟩
  rw [h.right_edge k j hj]
  exact hs

theorem at_finish (k : Fin (n + 1)) (hk : k.val = n) (i : Fin n) (hi : i.val + 1 = k.val) :
    (h.problem k).ContainsZeros ∧ SameVanishingAndFiniteness n (h.D k) (h.B i) := by
  obtain ⟨hd, hp⟩ := h.outer k (.inr (Fin.ext hk))
  obtain ⟨ht, hl, hs⟩ := F.end_sync h.compatible h.initial_eulerConditions _ _ (h.last i (hi.trans hk)) hd hp
  refine ⟨ht, ?_⟩
  rw [h.left_edge k i hi hl]
  exact hs

theorem at_mid (k : Fin (n + 1)) (i j : Fin n) (hi : i.val + 1 = k.val) (hj : j.val = k.val) :
    (h.problem k).ContainsZeros ∧ h.D k = h.B i + h.B j := by
  obtain ⟨hop, hc, κ, hκ, hp⟩ := h.inner k i j hi hj
  obtain ⟨ht, hl, hs⟩ :=
    (h.liftedDiagram.slot (d k)).middle z _ _ hop hc hκ
      (fun x hx => hp x (congrArg Prod.fst hx) (congrArg Prod.snd hx))
  refine ⟨ht, ?_⟩
  rw [h.left_edge k i hi hl, h.right_edge k j hj]
  exact hs

/-- Every slot gives a valid test. -/
theorem valid (k : Fin (n + 1)) : (h.problem k).ContainsZeros := by
  by_cases hs : k.val = 0
  · exact (h.at_start k hs ⟨0, h.pos⟩ hs.symm).1
  let i : Fin n := ⟨k.val - 1, by omega⟩
  have hi : i.val + 1 = k.val := Nat.sub_add_cancel (by omega)
  by_cases hf : k.val = n
  · exact (h.at_finish k hf i hi).1
  exact (h.at_mid k i ⟨k.val, by omega⟩ hi rfl).1

/-- Slot-edge identities for a matter string (with the given row orientations). -/
theorem identities : Identities h.D h.B where
  start j hj := (h.at_start 0 rfl j hj).2
  finish i hi := (h.at_finish (.last n) rfl i hi).2
  middle k i j hi hj := (h.at_mid k i j hi hj).2

end Diagram
end CharacterProduct
end Yamabe.TorusCap

end

end

end OAI
