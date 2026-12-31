module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Setlist
public import OAI.NumberTheory.Langlands.GaloisReciprocity.StationAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Pulse

/-!
# Encoding a finite symmetric table as marker vectors for pose recovery
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Finale
open Set
open scoped InnerProductSpace
open scoped Classical

variable {A R : Type}

/-- Distinct unit vectors spanning a finite-dimensional complex inner product space, with
inner products off diagonal encoding `k` injectively by real numbers different from 1. -/
structure Gram (k : A → A → R) where
  V : Type
  [normed : NormedAddCommGroup V]
  [inner : InnerProductSpace ℂ V]
  [finite : FiniteDimensional ℂ V]
  u : A → V
  span : Submodule.span ℂ (Set.range u) = ⊤
  code : R → ℝ
  inj : Function.Injective code
  ne (a) : code a ≠ 1
  gram (x y) : ⟪u x, u y⟫_ℂ = if x = y then 1 else (code (k x y) : ℂ)

attribute [instance] Gram.normed Gram.inner Gram.finite

namespace Gram
variable {k : A → A → R} (g : Gram k)

lemma unit (x) : ‖g.u x‖ = 1 := by
  have e := inner_self_eq_norm_sq (𝕜 := ℂ) (g.u x)
  rw [g.gram, ite_eq_left rfl, RCLike.one_re] at e
  nlinarith [norm_nonneg (g.u x)]

lemma one_iff {x y} : ⟪g.u x, g.u y⟫_ℂ = 1 ↔ x = y := by
  simp [g.gram, g.ne]

lemma injective : Function.Injective g.u :=
  fun _ y h => g.one_iff.mp (by rw [h, g.one_iff])

lemma decode (d : ∀ x y, k x x = k y y) {x y z w}
    (e : ⟪g.u x, g.u y⟫_ℂ = ⟪g.u z, g.u w⟫_ℂ) :
    k x y = k z w := by
  have p : x = y ↔ z = w := g.one_iff.symm.trans (by rw [e, g.one_iff])
  by_cases h : x = y
  · rw [h, p.mp h]
    apply d
  rw [g.gram, g.gram, ite_eq_right h, ite_eq_right (p.not.mp h)] at e
  exact g.inj (Complex.ofReal_injective e)

private theorem of_coord {I : Type} [Fintype I]
    (c : R → ℝ) (ci : Function.Injective c) (cn : ∀ a, c a ≠ 1) (f : A → I → ℝ)
    (dot : ∀ x y, ∑ i, f x i * f y i = if x = y then 1 else c (k x y)) :
    Nonempty (Gram k) := by
  let v (x) : EuclideanSpace ℂ I := WithLp.toLp 2 fun i => (f x i : ℂ)
  let W := Submodule.span ℂ (range v)
  let u x : W := ⟨v x, Submodule.subset_span (mem_range_self _)⟩
  refine ⟨{ V := W, u := u, span := ?_, code := c, inj := ci, ne := cn, gram := ?_ }⟩
  · apply Submodule.map_injective_of_injective W.subtype_injective
    rw [Submodule.map_span, ← range_comp, Submodule.map_subtype_top]
    rfl
  · intro x y
    change ⟪v x, v y⟫_ℂ = _
    simpa [PiLp.inner_apply, v, apply_ite Complex.ofReal, mul_comm] using congrArg Complex.ofReal (dot x y)

/-- Post a private coordinate for each row, taking up whichever mass remains. -/
private theorem complete {I : Type} [Fintype A] [Fintype I]
    (c : R → ℝ) (ci : Function.Injective c) (cn : ∀ a, c a ≠ 1) (f : A → I → ℝ)
    (diag : ∀ x, ∑ i, (f x i)^2 ≤ 1)
    (dot : ∀ x y, x ≠ y → ∑ i, f x i * f y i = c (k x y)) :
    Nonempty (Gram k) := by
  let d x := Real.sqrt (1 - ∑ i, (f x i)^2)
  let g (x) : I ⊕ A → ℝ := Sum.elim (f x) fun a => if x = a then d x else 0
  apply of_coord c ci cn g
  intro x y
  rw [Fintype.sum_sum_type, Fintype.sum_eq_single x (f := fun a => g x (.inr a) * _)]
  · simp only [g, Sum.elim_inl, Sum.elim_inr, ite_eq_left]
    by_cases h : x = y
    · subst y
      rw [ite_eq_left rfl, ite_eq_left rfl, Real.mul_self_sqrt (sub_nonneg.mpr (diag x))]
      simp [pow_two]
    · rw [ite_eq_right (Ne.symm h), mul_zero, add_zero, ite_eq_right h, dot _ _ h]
  · intro a ha
    simp [g, Ne.symm ha]


/-- Two small shared coordinates between each pair. -/
theorem exists_gram [Finite A] [Finite R] (symm : ∀ x y, k x y = k y x) :
    Nonempty (Gram k) := by
  let := Fintype.ofFinite A
  let m : ℝ := Fintype.card (A × A)
  let δ : ℝ := 1 / (m + 2)
  have m0 : 0 ≤ m := Nat.cast_nonneg _
  have d0 : 0 < δ := by unfold δ; positivity
  have dm : δ * (m + 2) = 1 := div_mul_cancel₀ _ (by positivity)
  have d1 : δ ≤ 1 / 2 := by nlinarith
  let := (Set.Ioo_infinite d0).to_subtype
  obtain ⟨s, hs⟩ := Countable.exists_injective_nat R
  let t (a) := Infinite.natEmbedding (Ioo 0 δ) (s a)
  let z (a) : ℝ := t a
  have zinj : Function.Injective z :=
    Subtype.val_injective.comp ((Infinite.natEmbedding _).injective.comp hs)
  have zp a : 0 < z a := (t a).property.1
  have zd a : z a ≤ δ := (t a).property.2.le
  let f (x) (p : A × A) := if x = p.1 ∨ x = p.2 then z (k p.1 p.2) else 0
  apply complete (fun a => 2 * (z a)^2) _ _ f
  · intro x
    calc
      ∑ p, (f x p)^2 ≤ ∑ _p : A × A, δ := by
        apply Finset.sum_le_sum
        intro p _
        have l : 0 ≤ f x p := by unfold f; split; exact (zp _).le; exact le_rfl
        have h : f x p ≤ δ := by unfold f; split; exact zd _; exact d0.le
        nlinarith
      _ = m * δ := by simp [m]
      _ ≤ 1 := by linarith
  · intro x y ne
    rw [← Finset.sum_subset (Finset.subset_univ ({(x,y), (y,x)} : Finset _))]
    · simp [ne, f, symm y x]
      ring
    · rintro ⟨a,b⟩ _ hp
      simp at hp
      simp only [f]
      split <;> [split; skip] <;> try simp
      grind
  · intro x y h
    apply zinj
    exact (sq_eq_sq₀ (zp x).le (zp y).le).mp (by linarith)
  · intro x
    apply ne_of_lt
    nlinarith [zp x, zd x]

end Gram

end OAI.NumberTheory.Langlands.GaloisReciprocity.Finale

/-!
# Residue-table transport data
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Finale
open ArithmeticIntersections Fwd Pose _root_.MeasureTheory Set Filter
open scoped Ac InnerProductSpace Topology

/-- A setlist with its theatrical realization. -/
structure Gig where
  R : Type
  [ring : CommRing R]
  [finite : Finite R]
  r : ℕ
  t : Terrain
  c : Nat.Primes → ℤ → R
  W : Campus t
  L : ℝ
  len : 2 * t.L ≤ L
  song : Table.Setlist c r W
  B : Base
  [valid : B.Valid]
  T : ETape B.P L
  s : Recital song.D.toDesk T
  tv : T.Valid
  one : T.mult = 1
  laws : s.Laws
  pins : Campus.Pins song.D s

attribute [instance] Gig.ring Gig.finite Gig.valid

namespace Gig
variable (g : Gig)

abbrev A := g.song.A
abbrev D := g.song.D.toDesk

def gram : Gram g.song.k := (Gram.exists_gram g.song.symm).some

instance : MetricSpace g.song.A :=
  let h := Countable.exists_injective_nat g.A
  MetricSpace.induced _ h.choose_spec inferInstance
instance : MeasurableSpace g.song.A := ⊤
instance : BorelSpace g.song.A := ⟨borel_eq_top_of_discrete.symm⟩

lemma ms (s : Set g.A) : MeasurableSet s := trivial


def K (x y) := ⟪g.gram.u x, g.gram.u y⟫_ℂ

def notes (p : Nat.Primes) (j : ℤ) : Set ℂ :=
  (fun z : g.A × g.A => g.K z.1 z.2) ''
    {z | g.c p j = g.song.k z.1 z.2 ∧ (j = 0 → z.1 = z.2)}

lemma notes_closed (p j) : IsClosed (g.notes p j) :=
  ((toFinite _).image _).isClosed

lemma diag_eq (x y : g.A) : g.song.k x x = g.song.k y y := by
  obtain ⟨p,hp⟩ := Filter.nonempty_of_mem
    (show g.t.good ∈ Filter.cofinite from g.t.good_cofinite)
  have h (a : g.A) : g.c p 0 = g.song.k a a := by
    let j := g.D.read ⟨p,hp⟩ 0
    apply g.song.loud.play ⟨p,hp⟩
    rw [inf_idem]
    intro e
    have ee : g.song.x.atom a = ⊥ := j.injective (by rw [e]; simp)
    simpa [ee] using g.song.pos a
  rw [← h, ← h]

lemma notes_decode {p j} {x y} (h : g.K x y ∈ g.notes p j) :
    g.song.k x y = g.c p j ∧ (j = 0 → y = x) := by
  obtain ⟨⟨z,w⟩,⟨e,d⟩,eq⟩ := h
  refine ⟨(g.gram.decode g.diag_eq eq).symm.trans e.symm, fun hj => Eq.symm ?_⟩
  exact g.gram.one_iff.mp (eq.symm.trans (g.gram.one_iff.mpr (d hj)))

end Gig
end OAI.NumberTheory.Langlands.GaloisReciprocity.Finale
