module

public import OAI.NumberTheory.Langlands.LatticeModifications.Support.SupportTheorem.Statement
public import OAI.NumberTheory.Langlands.TwistPQ
public import OAI.NumberTheory.Langlands.LatticeModifications.Support.Power
import OAI.NumberTheory.Langlands.LatticeModifications.Support.Dig.Digits

/-!
# Applying Power to the jet tower
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Support
open AG Higher Space _root_.CategoryTheory Gr uAtlas Orbits
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
    {n : ℕ} {E : Type} [Fintype E] {σ : Equiv.Perm E}
    {w : List (Step n E)} {l u D : ℕ}

variable (hr : Room w l u) (pos : 0 < (u : ℕ∞))
variable (ice : Crystalline p k σ w l D)
variable (orb : ∀ x : (std p k σ w l).BasePts, OnOrbit hr pos x)
include ice orb

lemma stable : Stable (actStd p k σ w hr pos) (basicStd p k σ w l) := by
  refine ⟨ice.closed, fun g x hx => ?_⟩
  obtain ⟨b, r⟩ := ice.lifts x
  obtain ⟨b', r'⟩ := ice.lifts ((actStd p k σ w hr pos).act g x)
  exact (ice.basic r').mp ((orb x).invariant g r r' ((ice.basic r).mpr hx))

lemma height (nt : Neutral σ w) (a : Arithmetic p n σ)
    (x : (std p k σ w l).BasePts) (hx : ratPt x ∉ basicStd p k σ w l) :
    (↑(jetDim n E l+n) : WithBot ℕ∞) ≤ dimSet ((actStd p k σ w hr pos).orbitSet x) := by
  obtain ⟨b, r⟩ := ice.lifts x
  have c := a.classification b⁻¹
  obtain ⟨q, hq⟩ := c.exists_slopes
  obtain ⟨m, e, dim⟩ := (orb x).dimension r hq
  have nz : q ≠ 0 := by
    rintro rfl
    exact hx ((ice.basic r).mp hq)
  have le := c.le_gap hq ((ice.neutral r hq).mpr nt) nz
  rw [e] at le
  have : n ≤ m := by exact_mod_cast le
  rw [dim, Nat.cast_add]
  exact add_le_add_right (by exact_mod_cast this) _

omit ice orb

variable (p k n E)
local notation "J" => jet p k n E

omit [IsAlgClosed k] in
lemma jet_cell (u : ℕ) : Cell (J u) (jetDim n E u) := by
  refine ⟨_, inferInstance, ?_, jet.coord .., jet.coord_openImm ..⟩
  simpa only [Nat.cast_zero, Nat.sub_zero, jetDim, gaugeDim, mul_comm] using jet.card_digits n E 0 u

private def draught (e : 1 ≤ (u : ℕ∞)) : Driver (J u) (J 1) :=
  have : IsIso (jet.relCoord p k n E e) := jet.relCoord_isIso _ _ _ _ (by simp) _
  { f := jet.lower e
    hom := jet.lower_isHom e
    «J» := jet.Digits n E 1 u
    tab := asIso (jet.relCoord p k n E e)
    proj := rfl }

omit [IsAlgClosed k] in
private lemma draught_count (e : 1 ≤ (u : ℕ∞)) :
    jetDim n E u = jetDim n E 1 + Nat.card (draught p k n E e).«J» := by
  have c : Nat.card (draught p k n E e).J = (u-1)*gaugeDim n E := by
    change Nat.card (jet.Digits n E 1 u) = _
    simpa only [Nat.cast_one, gaugeDim, mul_comm] using jet.card_digits n E 1 u
  have eu : 1 ≤ u := by exact_mod_cast e
  rw [c, jetDim, jetDim, ← add_mul, Nat.add_sub_of_le eu]

variable {p k n E}
include ice orb in
lemma pitch_case (nt : Neutral σ w) (a : Arithmetic p n σ)
    (ap : ∀ N, ∃ Q : FreeRep (J u), Q.High N)
    [TwistPQAPI p k n E] (b : Book k) (fuel : Power p b)
    (P : Space k) (hp : PerfectQP P) :
    Supports p b ((actStd p k σ w hr pos).prod (.trivial _ P))
      (ptMap prod.fst ⁻¹' basicStd p k σ w l)
      (jetDim n E u) (jetDim n E l + (n : ℤ)) := by
  have e : 1 ≤ (u : ℕ∞) := by
    have eu : 0 < u := by exact_mod_cast pos
    exact_mod_cast (show 1 ≤ u from eu)
  let d := draught p k n E e
  rw [← Nat.cast_add]
  refine fuel d _ _ _ _ ?_ P hp
  have one : Cell (J 1) (jetDim n E 1) := by simpa only [Nat.cast_one] using jet_cell p k n E 1
  have pq := TwistPQAPI.law (p := p) (k := k) σ w ice.pos hr pos
  refine ⟨⟨_, jet_cell .., one, draught_count ..⟩, jet.isAffine ..,
    Dig.splits_one e, ap, pq.pq, ?_, stable hr pos ice orb,
    height hr pos ice orb nt a, fun x => (orb x).finite_residue e⟩
  intro Q R _ pqB
  have := R.zar
  exact pq.twist R.proof pqB

theorem support_cond (p : ℕ) [Fact p.Prime]
    (orbit : ∀ (n : ℕ) (E : Type) [Fintype E]
      (σ : Equiv.Perm E) (w : List (Step n E)), OrbitTheorem p σ w)
    (pq : ∀ (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
      (n : ℕ) (E : Type) [Fintype E], TwistPQAPI p k n E)
    (pitch : ∀ (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
      (n : ℕ) (E : Type) [Fintype E] (u : ℕ), 0 < u →
        ∀ N, ∃ Q : FreeRep (jet p k n E u), Q.High N)
    (fuel : ∀ (k : Type) [Field k] [CharP k p] [IsAlgClosed k],
      ∃ b : Book k, b.Ordinary ∧ Power p b) :
    SupportTheorem p := by
  constructor
  intro n E _ σ w nt
  have a := orbit n E σ w
  obtain ⟨l₀, D, h⟩ := a.uniform
  refine ⟨l₀, D, fun l le k _ _ _ => ?_⟩
  obtain ⟨ice, low, orb⟩ := h l le k
  obtain ⟨b, o, f⟩ := fuel k
  have := pq k n E
  exact ⟨ice, low, fun u hr pos => ⟨orb u hr pos, b, o, pitch_case hr pos ice (orb u hr pos)
    nt a.toArithmetic (pitch k n E u (by exact_mod_cast pos)) b f⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Support
