module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Aligns
public import OAI.NumberTheory.Langlands.FundamentalCurve.SeeOps

/-! # Approximation calculus -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P]
variable {L : Orders D P} {X : D.Test} {F : Panel K b X.base.unop} {m : Metering K}
variable {s s' : L.S} {x y : K.TRaw b} {t t' : K.T n} {p p' e e' ρ σ : P} {ε ε' : ℝ}
variable {E E' : Trop k (L.O s X)}

omit [Points k] in
lemma trop_comp {A B C : CommAlgCat.{0} k} (f : A ⟶ B) (g : B ⟶ C) (x) :
    Trop.map (f ≫ g).hom x = Trop.map g.hom (Trop.map f.hom x) :=
  Trop.map_comp ..

namespace Close
lemma weaken (h : Close m t ε x) (h' : ε + dist t t' ≤ ε') : Close m t' ε' x := by
  refine (dist_triangle _ _ _).trans ((add_le_add h ?_).trans h')
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  exact Marking.norm_goal_le ..

lemma mono (h : Close m t ε x) (h' : ε ≤ ε') : Close m t ε' x :=
  le_trans h h'

lemma zero : Close m 0 0 (0 : K.TRaw b) := by
  simp [Close]

lemma add (h : Close m t ε x) (h' : Close m t' ε' y) :
    Close m (t+t') (ε+ε') (x+y) := by
  unfold Close
  rw [map_add, map_add]
  exact (dist_add_add_le ..).trans (add_le_add h h')

lemma neg (h : Close m t ε x) : Close m (-t) ε (-x) := by
  unfold Close
  rw [map_neg, map_neg, dist_neg_neg]
  exact h

lemma smul (h : Close m t ε x) (q : ℚ) :
    Close m ((q : ℝ) • t) (|(q : ℝ)| * ε) (q • x) := by
  unfold Close
  rw [map_smul, map_smul, ← Rat.cast_smul_eq_qsmul ℝ, dist_smul₀, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

end Close

namespace Writes
lemma fit (h : Writes L X F s x p e E) : L.Fits s p := by
  obtain ⟨_,_,h⟩ := h
  exact h.fit

lemma fit_err (h : Writes L X F s x p e E) : L.Fits s e := by
  obtain ⟨_,_,h⟩ := h
  exact h.fit_err

lemma intro {d} (hd : Phi.LiftOf (K.total b) x d) (h : L.Trace s X p e E) :
    Writes L X F s x p e (Trop.map (incCut L X F s).hom d - E) :=
  ⟨d, hd, by rwa [sub_sub_cancel]⟩

variable [Lattice P] [L.Law]

lemma zero : Writes L X F s 0 0 0 0 :=
  ⟨0, .zero, by rw [map_zero, sub_zero]; exact .zero⟩

lemma neg (h : Writes L X F s x p e E) : Writes L X F s (-x) (-p) e (-E) := by
  obtain ⟨_,hd,h⟩ := h
  exact ⟨_, hd.neg, by rw [map_neg, ← neg_sub']; exact h.neg⟩

lemma add (h : Writes L X F s x p e E) (h' : Writes L X F s y p' e' E') :
    Writes L X F s (x+y) (p+p') (e+e') (E+E') := by
  obtain ⟨_,hd,h⟩ := h
  obtain ⟨_,hd',h'⟩ := h'
  exact ⟨_, hd.add hd', by rw [map_add, add_sub_add_comm]; exact h.add h'⟩

lemma smul (h : Writes L X F s x p e E) (q : ℚ) :
    Writes L X F s (q • x) ((q : ℝ) • p) (|(q : ℝ)| • e) (q • E) := by
  obtain ⟨_,hd,h⟩ := h
  exact ⟨_, hd.smul q, by rw [map_smul, ← smul_sub]; exact h.smul q⟩

lemma res (h : Writes L X F s x p e E) (hs : s ≤ s') :
    Writes L X F s' x p e (Trop.map (L.res hs X).hom E) := by
  obtain ⟨d,hd,h⟩ := h
  refine ⟨d,hd,?_⟩
  have h' := h.res hs
  rw [map_sub, ← trop_comp, incCut, Category.assoc, L.inc_res] at h'
  exact h'

/-- Change of lift. -/
lemma trace [Points.HeightAPI k] (h : Writes L X F s x p e E)
    (hf : IsFlatRing (K.A b)) {d} (hd : Phi.LiftOf (K.total b) x d) :
    L.Trace s X p e (Trop.map (incCut L X F s).hom d - E) := by
  obtain ⟨d',hd',h⟩ := h
  have h' := h.add_inc (Trop.map_mem_principals F.cut.hom (hd.sub_mem hd' hf))
  rw [← trop_comp, ← incCut, sub_add_eq_add_sub, ← map_add, add_sub_cancel] at h'
  exact h'

variable [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]

lemma weaken (h : Writes L X F s x p e E)
    (hp : L.Fits s p') (he : L.Fits s e') (he' : |p-p'| + e ≤ e') :
    Writes L X F s x p' e' E := by
  obtain ⟨d,hd,h⟩ := h
  exact ⟨d,hd,h.weaken hp he he'⟩

lemma mono (h : Writes L X F s x p e E) (he : L.Fits s e') (he' : e ≤ e') :
    Writes L X F s x p e' E := h.weaken h.fit he (by simpa using he')

end Writes

namespace Approx
lemma fit (h : Approx L X F m s t p e ε E) : L.Fits s p := by
  obtain ⟨_,_,w⟩ := h.writes
  exact w.fit

lemma nonneg (h : Approx L X F m s t p e ε E) : 0 ≤ ε := by
  obtain ⟨_,w,_⟩ := h.writes
  exact dist_nonneg.trans w

lemma monoε (h : Approx L X F m s t p e ε E) (hε : ε ≤ ε') :
    Approx L X F m s t p e ε' E := by
  obtain ⟨x,c,w⟩ := h.writes
  exact ⟨⟨x,c.mono hε,w⟩, h.slim.mono hε⟩

variable [Lattice P] [L.Law]

lemma zero : Approx L X F m s 0 0 0 0 0 :=
  ⟨⟨0, .zero, .zero⟩, .zero⟩

lemma neg (h : Approx L X F m s t p e ε E) :
    Approx L X F m s (-t) (-p) e ε (-E) := by
  obtain ⟨_,c,w⟩ := h.writes
  exact ⟨⟨_,c.neg,w.neg⟩, h.slim.neg⟩

lemma add (h : Approx L X F m s t p e ε E) (h' : Approx L X F m s t' p' e' ε' E') :
    Approx L X F m s (t+t') (p+p') (e+e') (ε+ε') (E+E') := by
  obtain ⟨_,c,w⟩ := h.writes
  obtain ⟨_,c',w'⟩ := h'.writes
  exact ⟨⟨_, c.add c', w.add w'⟩, h.slim.add h'.slim⟩

lemma sub (h : Approx L X F m s t p e ε E) (h' : Approx L X F m s t' p' e' ε' E') :
    Approx L X F m s (t-t') (p-p') (e+e') (ε+ε') (E-E') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma smul (h : Approx L X F m s t p e ε E) (q : ℚ) :
    Approx L X F m s ((q : ℝ) • t) ((q : ℝ) • p) (|(q : ℝ)| • e)
      (|(q : ℝ)| * ε) (q • E) := by
  obtain ⟨_,c,w⟩ := h.writes
  exact ⟨⟨_, c.smul q, w.smul q⟩, h.slim.smul q⟩

lemma res [NeZero n] (h : Approx L X F m s t p e ε E) (v : m.Valid) (hs : s ≤ s') :
    Approx L X F m s' t p e ε (Trop.map (L.res hs X).hom E) := by
  obtain ⟨_,c,w⟩ := h.writes
  exact ⟨⟨_, c, w.res hs⟩, h.slim.res v _⟩

variable [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]

lemma weaken (h : Approx L X F m s t p e ε E)
    (hp : L.Fits s p') (he : L.Fits s e') (he' : |p-p'| + e ≤ e')
    (ht : ε + dist t t' ≤ ε') :
    Approx L X F m s t' p' e' ε' E := by
  obtain ⟨_,c,w⟩ := h.writes
  exact ⟨⟨_, c.weaken ht, w.weaken hp he he'⟩,
    h.slim.mono ((le_add_of_nonneg_right dist_nonneg).trans ht)⟩

lemma mono (h : Approx L X F m s t p e ε E)
    (he : L.Fits s e') (he' : e ≤ e') (ht : ε ≤ ε') :
    Approx L X F m s t p e' ε' E :=
  h.weaken h.fit he (by simpa using he') (by simpa using ht)

lemma relax (h : Approx L X F m s t p (ε • ρ) ε E)
    (hρ : 0 ≤ ρ) (hf : L.Fits s ρ) (he : ε ≤ ε') :
    Approx L X F m s t p (ε' • ρ) ε' E :=
  h.mono (hf.smul ε') (smul_le_smul_of_nonneg_right he hρ) he

end Approx

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
