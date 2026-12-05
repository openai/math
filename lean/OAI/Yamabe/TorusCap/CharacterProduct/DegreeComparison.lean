module

public import OAI.Yamabe.TorusCap.CharacterProduct.AdmissibleFactors
public import OAI.Yamabe.TorusCap.EulerDegreeComparison
public import OAI.Yamabe.TorusCap.Divisor.ProductDegree

namespace OAI

/-!
# Degree comparison for character products

The two key calculations for the wall law are middle (divisor)
and endpoint (Euler). We formulate a diagram of line rows
and assemble the result.
-/

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap
open Yamabe.Degree Yamabe.Gauge Yamabe.Manifolds
open Set Filter Topology
open scoped ContDiff

set_option autoImplicit false

variable {G H X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace X] [CompleteSpace Y]
variable {a : AffineAction G X} {b : SmoothRepresentation G Y} {f : X → Y} {i : ℤ} {A : Set X}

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

def map (z m : Line a) (e : ℂ ≃L[ℝ] ℂ)
    (he : ∀ g y, e (↑(m.χ g) * y) = ↑(z.χ g) * e y) : Line a where
  χ := z.χ
  r x := e (m.r x)
  sm := e.contDiff.comp m.sm
  act g x := by rw [m.act, he]

end Line

namespace DegreeProblem

variable (F : DegreeProblem a Y)

theorem line_map (z m : Line a) (e : ℂ ≃L[ℝ] ℂ)
    (he : ∀ g y, e (↑(m.χ g) * y) = ↑(z.χ g) * e y)
    (ht : (F.line m).ContainsZeros) :
    (F.line m).absoluteDegree? = (F.line (z.map m e he)).absoluteDegree? := by
  let R := F.line (z.map m e he)
  refine (F.line m).post (b' := R.representation) (f' := R.equation)
    ht ((.refl ℝ Y : Y ≃L[ℝ] Y).prodCongr e) ?_ (fun _ => rfl)
  intro g y
  refine Prod.ext rfl ?_
  change e (m.rep.lin g y.2) = z.rep.lin g (e y.2)
  rw [Line.lin, Line.lin, he]

/-- Rotate the last equation to a product, then invoke divisor formula. -/
theorem middle (z v w : Line a)
    (hc : ∀ g, z.χ g * v.χ g * w.χ g = 1)
    {κ : ℂ} (hκ : κ ≠ 0)
    (hp : ∀ x, F.equation x = 0 →
      0 ≤ (κ * z.r x * v.r x * w.r x).re → x ∈ F.constraintSet) :
    (F.line z).ContainsZeros ∧ (F.line v).ContainsZeros ∧
    Divisor.DegreeTriangle (F.line z).absoluteDegree? (F.line v).absoluteDegree? (F.line w).absoluteDegree? := by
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
  have hs : (F.line z).absoluteDegree? = (F.line m').absoluteDegree? :=
    F.row_segment _ _ z.equiv z.sm m'.equiv m'.sm fun t ht' x h hy =>
      hp x h (rotation_nonneg hκ _ _ _ t ht' hy)
  have heq : (F.line z).absoluteDegree? = (F.line m).absoluteDegree? :=
    hs.trans (F.line_map z m (anti hκ) he ht).symm
  rw [heq]
  exact Divisor.product_degree F.exists_index.choose_spec v.equiv v.sm w.equiv w.sm
    ((F.line m).isolatedLocus ht)

end DegreeProblem

/-! ## Ends of the string: Euler formula -/

variable {inc : H →G G} {n : ℕ}

/-- Nonzero Euler certificate for a character line. -/
def EulerConditions (inc : H →G G) (z : Line (a.pull inc)) : Prop :=
  ∃ N : ℕ, N ≠ 0 ∧ Nonempty (EulerProblem inc z.rep N)

/-- The row of n equations makes sense downstairs (larger gauge group). -/
def Descends (inc : H →G G) (d : Fin n → Line (a.pull inc)) : Prop :=
  ∃ c : SmoothRepresentation G (Fin n → ℂ), Equivariant a c (band d) ∧
    ∀ h y, c.lin (inc h) y = (bandRep d).lin h y

namespace DegreeProblem

variable (F : DegreeProblem a Y)
variable {z : Line (a.pull inc)}

def up (hz : EulerConditions inc z) : DegreeProblem (a.pull inc) Y where
  representation := F.representation.pull inc
  equation := F.equation
  constraintSet := F.constraintSet
  region := F.region
  exists_index := by
    obtain ⟨_,_,⟨e⟩⟩ := hz
    exact ⟨_, e.toFlagSplit.pull_flag F.exists_index.choose_spec⟩
  guard := by
    obtain ⟨_,_,⟨e⟩⟩ := hz
    exact {
      stable := fun h => F.guard.stable (inc h)
      free := fun x hx h he => by
        apply e.embed.injective
        rw [map_one]
        exact F.guard.free x hx he
      compact := e.isCompact_flag F.guard.compact F.guard.stable
      isol := F.guard.isol
    }

/-- At endpoints, synchronize slot and edge by comparing
to a common problem downstairs. -/
theorem end_sync (hz : EulerConditions inc z)
    (d : Fin n → Line (a.pull inc))
    (v : Line (a.pull inc)) (hv : EulerConditions inc v)
    (hd : Descends inc d)
    (hp : ∀ x, F.equation x = 0 → band d x = 0 → x ∈ F.constraintSet) :
    ((F.up hz).close d z).ContainsZeros ∧ ((F.up hz).close d v).ContainsZeros ∧
    SameVanishingAndFiniteness ((F.up hz).close d z).absoluteDegree? ((F.up hz).close d v).absoluteDegree? := by
  have test (w : Line (a.pull inc)) : ((F.up hz).close d w).ContainsZeros :=
    (F.up hz).close_test _ _ fun x hf hd' _ => hp x hf hd'
  refine ⟨test z, test v, ?_⟩
  obtain ⟨c, he, hr⟩ := hd
  let R := F.row c (band d) he (band_smooth d)
  have ht : R.ContainsZeros := F.row_test _ _ _ _ hp
  have step (w : Line (a.pull inc)) (hw : EulerConditions inc w) :
      ∃ N : ℕ, N ≠ 0 ∧ ((F.up hz).close d w).absoluteDegree? = R.absoluteDegree?.map (N * ·) := by
    obtain ⟨N, hN, ⟨e⟩⟩ := hw
    refine ⟨N, hN, Eq.trans ?_
      (e.absDegree?_flag R.exists_index.choose_spec w.equiv w.sm (R.isolatedLocus ht))⟩
    exact ((F.up hz).close d w).post (test w) (.refl ℝ _)
      (fun h y => Prod.ext (Prod.ext rfl (hr h y.1.2).symm) rfl) (fun _ => rfl)
  obtain ⟨_, na, ha⟩ := step z hz
  obtain ⟨_, nb, hb⟩ := step v hv
  exact SameVanishingAndFiniteness.of_euler R.absoluteDegree? na nb ha hb

end DegreeProblem

/-! ## Assembly -/

theorem Rule.mid_degreeTriangle {D : Fin (n+1) → Option ℕ} {B : Fin n → Option ℕ}
    {k : Fin (n+1)} (i j : Fin n) (hi : i.val + 1 = k.val) (hj : j.val = k.val)
    (h : Divisor.DegreeTriangle (D k) (B i) (B j)) :
    Rule D B k := by
  rcases h with ⟨d,l,r⟩ | ⟨x,y,z,d,l,r,h⟩
  · apply Rule.mid i j hi hj <;> simp [d,l,r]
  · apply Rule.mid i j hi hj <;> simp [d,l,r] <;> omega

/--
Data for the character product law, stated on scalar observables.
`z` models a lowering-root equation; `d k` is the family of n complex matter
equations for slot k. Adjacent slots j and j+1 differ by replacing one matter
equation (at coordinate j). All observables transform under the smaller
group by characters.

* At the ends of the string, the matter equations also transform as a unit
  under the larger group, and with the base equation force the constraint.
  The relevant character fibers have nonzero Euler certificates.
* At an interior slot, write `v` and `w` for the extra equations found
  at the neighbors. Require `z*v*w` to transform by trivial character.
  For some nonzero scalar `κ`, require the constraint wherever
  `(κ*z*v*w).re` is nonnegative at a zero of base + matter equations.
-/
structure Diagram (F : DegreeProblem a Y) (inc : H →G G)
    (z : Line (a.pull inc))
    (d : Fin (n+1) → Fin n → Line (a.pull inc)) : Prop where
  pos : 0 < n
  adjacency (j i : Fin n) : i ≠ j → d j.castSucc i = d j.succ i
  initial_eulerConditions : EulerConditions inc z
  first (j : Fin n) : j.val = 0 → EulerConditions inc (d j.succ j)
  last (i : Fin n) : i.val + 1 = n → EulerConditions inc (d i.castSucc i)
  outer (k : Fin (n+1)) : k = 0 ∨ k = .last n →
    Descends inc (d k) ∧
    ∀ x, F.equation x = 0 → band (d k) x = 0 → x ∈ F.constraintSet
  inner (k : Fin (n+1)) (i j : Fin n) : i.val + 1 = k.val → j.val = k.val →
    let v := d i.castSucc i
    let w := d j.succ j
    (∀ g, z.χ g * v.χ g * w.χ g = 1) ∧
    ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ x, F.equation x = 0 → band (d k) x = 0 →
      0 ≤ (κ * z.r x * v.r x * w.r x).re → x ∈ F.constraintSet

namespace Diagram

variable {F : DegreeProblem a Y} {z : Line (a.pull inc)}
  {d : Fin (n+1) → Fin n → Line (a.pull inc)}
  (h : Diagram F inc z d)

def problem (k : Fin (n+1)) := (F.up h.initial_eulerConditions).close (d k) z

def D (k : Fin (n+1)) := (h.problem k).absoluteDegree?

def B (j : Fin n) := ((F.up h.initial_eulerConditions).close (d j.castSucc) (d j.succ j)).absoluteDegree?

theorem left_edge (k : Fin (n+1)) (i : Fin n) (hi : i.val + 1 = k.val)
    (ht : ((F.up h.initial_eulerConditions).close (d k) (d i.castSucc i)).ContainsZeros) :
    h.B i = ((F.up h.initial_eulerConditions).close (d k) (d i.castSucc i)).absoluteDegree? := by
  have he : k = i.succ := Fin.ext hi.symm
  subst k
  exact ((F.up h.initial_eulerConditions).deg_swap _ _ i
    (fun l hl => (h.adjacency i l hl).symm) ht).symm

theorem right_edge (k : Fin (n+1)) (j : Fin n) (hj : j.val = k.val) :
    h.B j = ((F.up h.initial_eulerConditions).close (d k) (d j.succ j)).absoluteDegree? := by
  rw [show k = j.castSucc from Fin.ext hj.symm]
  rfl

theorem at_start (k : Fin (n+1)) (hk : k.val = 0) (j : Fin n) (hj : j.val = k.val) :
    (h.problem k).ContainsZeros ∧ Rule h.D h.B k := by
  obtain ⟨hd,hp⟩ := h.outer k (.inl (Fin.ext hk))
  obtain ⟨ht,_,hs⟩ := F.end_sync h.initial_eulerConditions _ _ (h.first j (hj.trans hk)) hd hp
  refine ⟨ht, Rule.start hk j hj ?_⟩
  rw [h.right_edge k j hj]
  exact hs

theorem at_finish (k : Fin (n+1)) (hk : k.val = n) (i : Fin n) (hi : i.val + 1 = k.val) :
    (h.problem k).ContainsZeros ∧ Rule h.D h.B k := by
  obtain ⟨hd,hp⟩ := h.outer k (.inr (Fin.ext hk))
  obtain ⟨ht,hl,hs⟩ := F.end_sync h.initial_eulerConditions _ _ (h.last i (hi.trans hk)) hd hp
  refine ⟨ht, Rule.finish hk i hi ?_⟩
  rw [h.left_edge k i hi hl]
  exact hs

theorem at_mid (k : Fin (n+1)) (i j : Fin n) (hi : i.val + 1 = k.val) (hj : j.val = k.val) :
    (h.problem k).ContainsZeros ∧ Rule h.D h.B k := by
  obtain ⟨hc,κ,hκ,hp⟩ := h.inner k i j hi hj
  obtain ⟨ht,hl,hs⟩ :=
    ((F.up h.initial_eulerConditions).slot (d k)).middle z _ _ hc hκ
      (fun x hx => hp x (congrArg Prod.fst hx) (congrArg Prod.snd hx))
  refine ⟨ht, Rule.mid_degreeTriangle i j hi hj ?_⟩
  rw [h.left_edge k i hi hl, h.right_edge k j hj]
  exact hs

theorem at_slot (k : Fin (n+1)) : (h.problem k).ContainsZeros ∧ Rule h.D h.B k := by
  by_cases hs : k.val = 0
  · exact h.at_start k hs ⟨0,h.pos⟩ hs.symm
  let i : Fin n := ⟨k.val - 1, by omega⟩
  have hi : i.val + 1 = k.val := Nat.sub_add_cancel (by omega)
  by_cases hf : k.val = n
  · exact h.at_finish k hf i hi
  exact h.at_mid k i ⟨k.val, by omega⟩ hi rfl

theorem law_none (i j : Fin (n+1)) : h.D i = none → h.D j = none :=
  none_at (fun k => (h.at_slot k).2) i j

theorem law_zero (i : Fin (n+1)) :
    (∀ j, j ≠ i → h.D j = some 0) → h.D i = some 0 :=
  zero_at (fun k => (h.at_slot k).2) i

end Diagram
end CharacterProduct
end Yamabe.TorusCap

end

end

end OAI
