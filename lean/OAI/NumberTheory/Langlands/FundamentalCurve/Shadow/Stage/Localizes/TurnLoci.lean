module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CurveSpectrum

/-!
# Stage unary spectrum compatibility with time turns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Localizes

/-!
Variant of `Single` and Curve.Spectrum's proof without Game index, on
the original stage rather than Frame.
-/

open Sites CategoryTheory TimeGroup Display

variable {k W M : Type} [Field k] {P : Pool W} {m : M → Model k P}
variable {G : Ground} [G.Top] {A : Arena G} [A.Top]
variable {B : Stage m} {i : M} {s : Scores A (m i).R} [Scores.Play (m i) s]

local notation "U" => B.umarks i s
local notation "X" => B.origin

omit [G.Top] [A.Top] [Scores.Play (m i) s] in
/-- Turn data required at origin to identify time action on patches. -/
structure Turns (T : G.Z → DisplayMap B.stack B.stack) : Prop where
  round (z : G.Z) (e : B.stack.Eqn) :
    (e.restrict (T z⁻¹)).restrict (T z) = e
  sub (z : G.Z) : ∃ f : (T z).obj X ⟶ X, ∀ x p,
    s.depth p (B.read i (coeff (baseMap f) x)) =
      scale z * s.depth (z • p) (B.read i x) ∧
    s.q p 0 (B.read i (coeff (baseMap f) x)) =
      s.q (z • p) 0 (B.read i x)

variable (h : B.Localizes i s)
variable {T : G.Z → DisplayMap B.stack B.stack}
variable (t : Turns (i := i) (s := s) T)
include h t

private theorem pre (a) (z) :
    ((U).ord a).restrict (T z) ≤ (U).ord (a.turn z) := by
  obtain ⟨f,k⟩ := t.sub z
  apply h.umarks_chart.le_iff.mpr
  rw [Eqn.restrict_on, ← Eqn.map _ f, h.umarks_on,h.umarks_on]
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  refine pass_mem (fun p hp => ?_)
  obtain ⟨v,hv,e⟩ := h.mem_unaryIdeal.mp hx (z • p) hp
  refine ⟨_, mul_lt_mul_of_pos_left hv (scale_pos z), ?_⟩
  filter_upwards [(continuous_const_smul z).continuousAt.eventually e] with q hq
  rw [(k x _).1, ← A.inc_smul, EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left hq (EReal.coe_nonneg.mpr (scale_pos z).le)

theorem turns (a) (z) :
    ((U).ord a).restrict (T z) = (U).ord (a.turn z) := by
  apply le_antisymm (h.pre t a z)
  have p := Eqn.restrict_mono (h.pre t (a.turn z) z⁻¹) (T z)
  rwa [t.round, ← Pattern.turn_mul, mul_inv_cancel, Pattern.turn_one] at p

theorem spectrum (l : B.Loci i s) : (U).Spectrum T := by
  have reach := h.umarks_chart.reach
  have patch (K) : ((U).patch K).radical X = B.cell i s K := by
    apply Patch.radical_of_eq
    unfold Marks.patch Marks.m
    rw [Eqn.patch_on,h.umarks_on]
    rfl
  have closed (V : B.stack.Patch) : B.ClosedPart (V.radical X) := by
    intro p
    have e := V.radical_map (B.recordChart.step p)
    rw [B.recordChart.base_step] at e
    exact e.symm
  refine ⟨h.turns t, ?_, ?_, ?_, ?_, ?_⟩
  · intro K L
    rw [← Patch.radical_le_iff reach,patch,patch,l.cell_le]
  · rw [← Patch.radical_eq_iff reach,patch,l.cell_bot,Patch.radical_top]
  · intro K Y q
    obtain ⟨f⟩ := reach Y
    let r := spaceMap (baseMap f) q
    have m (L) :
        q ∈ ((U).patch L).on Y ↔ ¬(B).cell i s L ≤ r.asIdeal := by
      rw [← ((U).patch L).map f,mem_preimage,← Patch.affD_radical,patch,mem_affD]
    simp only [m]
    rw [l.union _ _ r.isPrime]
    simp
  · intro K V e
    rw [← Patch.radical_le_iff reach, patch] at e
    obtain ⟨L,f⟩ := l.upper (closed V) K e
    refine ⟨L, ?_⟩
    rwa [← Patch.radical_eq_iff reach, patch]
  · intro V n j
    have inv : (B).TurnInvariant i s (V.radical X) := by
      intro z x hx
      obtain ⟨f,e⟩ := t.sub z
      refine ⟨_,?_,fun p => (e x p).2⟩
      rw [← j z]
      change _ ∈ V.radical ((T z).obj X)
      rw [V.radical_map f]
      exact Ideal.le_radical (Ideal.mem_map_of_mem _ hx)
    rw [Ne,← Patch.radical_eq_iff reach, Patch.radical_top] at n
    obtain ⟨p,e⟩ := l.invariant (closed V) inv n
    refine ⟨p, ?_⟩
    rwa [← Patch.radical_le_iff reach, patch]


