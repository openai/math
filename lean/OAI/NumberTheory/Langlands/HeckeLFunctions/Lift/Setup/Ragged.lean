module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Germs

/-!
# One-sided approximate orders

Paper 3 §25, second condition on sequence representatives, and bracket bounds.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open CategoryTheory FundamentalCurve Sites Forms Filter Topology

variable {k : Type} [Field k] {D : Display k} {P : Type}
  (U : Setup D P) [AddCommGroup P] [Module ℝ P] [Lattice P] [U.Good]


/-- Ragged order ≥p on a sequence. -/
structure Ragged (s X) (p : P) (x : U.WireSeq X s) : Prop where
  fit : U.ord.Fits s p
  holds : ∃ e : P, 0 ≤ e ∧ U.ord.Fits s e ∧
    ∃ ε : ℕ → ℝ, (∀ i, 0 < ε i) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ i, U.ord.Bound s (p - ε i • e) X (x i)

namespace Ragged

variable {U} {X : D.Test} {s t : U.ord.S} {p q : P} {x y : U.WireSeq X s}

lemma tight (h : ∀ i, U.ord.Bound s p X (x i)) : U.Ragged s X p x where
  fit := (h 0).fit
  holds := by
    obtain ⟨ε,-,hε,tε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    exact ⟨0, le_rfl, .zero, ε, hε, tε, by simpa⟩

lemma res (h : U.Ragged s X p x) (a : s ≤ t) :
    U.Ragged t X p (thread (U.ord.res a X) x) where
  fit := h.fit.mono a
  holds := by
    obtain ⟨_,l,f,_,r,t,b⟩ := h.holds
    exact ⟨_,l,f.mono a,_,r,t,fun i => (b i).res a⟩

omit [U.Good] in
lemma pull (h : U.Ragged s X p x) {Y : D.Test} (g : Y ⟶ X) :
    U.Ragged s Y p (thread (U.ord.pull s g) x) where
  fit := h.fit
  holds := by
    obtain ⟨_,l,f,_,r,t,b⟩ := h.holds
    exact ⟨_,l,f,_,r,t,fun i => (b i).pull g⟩

lemma transport
    {D' : Display k} {P' : Type} [AddCommGroup P'] [Module ℝ P'] [Lattice P']
    {V : Setup D' P'} [V.Good]
    {F : DisplayMap D' D} {φ : P →ₗ[ℝ] P'} {t : V.ord.S} {Y : D'.Test}
    {x : U.WireSeq (F.obj Y) s} (h : U.Ragged s (F.obj Y) p x)
    (a : U.Compare V F φ) (b : U.ord.Transports V.ord F φ s t) :
    V.Ragged t Y (φ p) (thread (b.map Y) x) where
  fit := b.fit h.fit
  holds := by
    obtain ⟨e,l,f,_,r,t,d⟩ := h.holds
    refine ⟨φ e,(map_zero φ).ge.trans (a.ord.mono l),b.fit f,_,r,t,fun i => ?_⟩
    rw [← map_smul, ← map_sub]
    exact b.bound (d i)

omit [U.Good] in
lemma neg (h : U.Ragged s X p x) : U.Ragged s X p (-x) where
  fit := h.fit
  holds := by
    obtain ⟨_,l,f,_,r,t,b⟩ := h.holds
    exact ⟨_,l,f,_,r,t,fun i => (b i).neg⟩

variable [IsOrderedAddMonoid P]

lemma mono (h : U.Ragged s X p x) (f' : U.ord.Fits s q) (le : q ≤ p) :
    U.Ragged s X q x where
  fit := f'
  holds := by
    obtain ⟨_,l,f,_,r,t,b⟩ := h.holds
    exact ⟨_,l,f,_,r,t,fun i => (b i).mono (f'.sub (f.smul _)) (by gcongr)⟩

variable [IsOrderedModule ℝ P]

lemma pair (h : U.Ragged s X p x) (h' : U.Ragged s X q y) :
    ∃ e : P, 0 ≤ e ∧ U.ord.Fits s e ∧
      ∃ ε : ℕ → ℝ, (∀ i, 0 < ε i) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ i, U.ord.Bound s (p - ε i • e) X (x i) ∧ U.ord.Bound s (q - ε i • e) X (y i) := by
  obtain ⟨a,la,fa,α,lα,tα,bα⟩ := h.holds
  obtain ⟨b,lb,fb,β,lβ,tβ,bβ⟩ := h'.holds
  have f := fa.add fb
  refine ⟨a+b, add_nonneg la lb, f, fun i => α i + β i, fun i => add_pos (lα i) (lβ i),
    by simpa using tα.add tβ, fun i =>
      ⟨(bα i).mono (h.fit.sub (f.smul _)) ?_, (bβ i).mono (h'.fit.sub (f.smul _)) ?_⟩⟩
  · exact sub_le_sub le_rfl (smul_le_smul (le_add_of_nonneg_right (lβ i).le)
      (le_add_of_nonneg_right lb) (lα i).le (add_nonneg la lb))
  · exact sub_le_sub le_rfl (smul_le_smul (le_add_of_nonneg_left (lα i).le)
      (le_add_of_nonneg_left la) (lβ i).le (add_nonneg la lb))


lemma add (h : U.Ragged s X p x) (h' : U.Ragged s X p y) :
    U.Ragged s X p (x + y) where
  fit := h.fit
  holds := by
    obtain ⟨_,l,f,_,r,t,b⟩ := pair h h'
    exact ⟨_,l,f,_,r,t,fun i => (b i).1.add (b i).2⟩

lemma mul (h : U.Ragged s X p x) (h' : U.Ragged s X q y) :
    U.Ragged s X (p + q) (x * y) where
  fit := h.fit.add h'.fit
  holds := by
    obtain ⟨e,l,f,_,r,t,b⟩ := pair h h'
    refine ⟨e+e, add_nonneg l l, f.add f,_,r,t,fun i => ?_⟩
    rw [smul_add, add_sub_add_comm]
    exact (b i).1.mul (b i).2

lemma either (h : U.Ragged s X p x) (h' : U.Ragged s X p y)
    {z} (hz : ∀ i, z i = x i ∨ z i = y i) : U.Ragged s X p z where
  fit := h.fit
  holds := by
    obtain ⟨_,l,f,_,r,t,b⟩ := pair h h'
    refine ⟨_,l,f,_,r,t,fun i => ?_⟩
    rcases hz i with e | e
    · exact e.symm ▸ (b i).1
    · exact e.symm ▸ (b i).2
end Ragged
end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
