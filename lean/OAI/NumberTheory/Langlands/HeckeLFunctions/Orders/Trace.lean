module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Pull
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Principal

/-! # Divisor test on a principal tropical term -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Orders
open CategoryTheory FundamentalCurve Sites

variable {k : Type} [Field k] {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P]

/-- Principal adjustment by a unit passing the divisor test. -/
def Trace (L : Orders D P) (s : L.S) (X : D.Test) (p e : P) (E : Trop k (L.O s X)) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∃ u, L.Test s X N p e u ∧ N • E = Trop.prin k u

variable {L : Orders D P} {s t : L.S} {X Y : D.Test}
  {p q e d : P} {E F : Trop k (L.O s X)}

lemma Test.trace {n : ℕ} {u : (L.O s X)ˣ} (h : L.Test s X n p e u) (hn : 0 < n) :
    L.Trace s X p e ((n : ℚ)⁻¹ • Trop.prin k u) :=
  ⟨n, hn, u, h, by rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀, one_smul]
                   exact_mod_cast hn.ne'⟩

namespace Trace
lemma fit (h : L.Trace s X p e E) : L.Fits s p := by
  obtain ⟨_, _, _, h, _⟩ := h
  exact h.fit

lemma fit_err (h : L.Trace s X p e E) : L.Fits s e := by
  obtain ⟨_, _, _, h, _⟩ := h
  exact h.fit_err

lemma pull (h : L.Trace s X p e E) (f : Y ⟶ X) :
    L.Trace s Y p e (Trop.map (L.pull s f).hom E) := by
  obtain ⟨N,hN,_,h,r⟩ := h
  exact ⟨N, hN, _, h.pull f, by rw [← map_nsmul, r, Trop.map_prin]⟩

lemma maps {D' : Display k} {P' : Type} [AddCommGroup P'] [Module ℝ P']
    {L' : Orders D' P'} {s'} {Y : D'.Test}
    {Z : L.O s X ⟶ L'.O s' Y} {p' e' : P'}
    (h : L.Trace s X p e E)
    (hZ : ∀ {N u}, L.Test s X N p e u → L'.Test s' Y N p' e' (unitsMap Z u)) :
    L'.Trace s' Y p' e' (Trop.map Z.hom E) := by
  obtain ⟨N,hN,_,h,r⟩ := h
  exact ⟨N, hN, _, hZ h, by rw [← map_nsmul, r, Trop.map_prin]⟩

variable [Lattice P] [L.Law]

lemma res (h : L.Trace s X p e E) (hst : s ≤ t) :
    L.Trace t X p e (Trop.map (L.res hst X).hom E) :=
  h.maps (fun ht => ht.res hst)

lemma zero : L.Trace s X 0 0 0 :=
  ⟨1, by decide, 1, Test.one, by simp⟩

lemma inc {D} (hD : D ∈ Trop.principals k X.base.unop) :
    L.Trace s X 0 0 (Trop.map (L.inc s X).hom D) := by
  obtain ⟨N,hN,u,hu⟩ := hD
  exact ⟨N,hN,_,Test.inc u, by rw [← map_nsmul, hu, Trop.map_prin]⟩

lemma neg (h : L.Trace s X p e E) : L.Trace s X (-p) e (-E) := by
  obtain ⟨N,hN,_,h,r⟩ := h
  exact ⟨N,hN,_,h.inv, by rw [smul_neg, r, Trop.prin_inv]⟩

lemma add (h : L.Trace s X p e E) (h' : L.Trace s X q d F) :
    L.Trace s X (p+q) (e+d) (E+F) := by
  obtain ⟨N,hN,u,h,r⟩ := h
  obtain ⟨M,hM,v,h',r'⟩ := h'
  have h'' := h'.pow N
  rw [mul_comm] at h''
  exact ⟨M*N, Nat.mul_pos hM hN, u ^ M * v ^ N, by rw [Nat.cast_mul]; exact (h.pow M).mul h'',
    by rw [smul_add, mul_smul, r, mul_comm, mul_smul, r', Trop.prin_mul, Trop.prin_pow, Trop.prin_pow]⟩

lemma add_inc (h : L.Trace s X p e E) {D} (hD : D ∈ Trop.principals k X.base.unop) :
    L.Trace s X p e (E + Trop.map (L.inc s X).hom D) := by
  simpa only [add_zero] using h.add (.inc hD)

lemma smul (h : L.Trace s X p e E) (c : ℚ) :
    L.Trace s X ((c : ℝ) • p) (|(c : ℝ)| • e) (c • E) := by
  obtain ⟨N,hN,u,h,r⟩ := h
  have hc : (c.den : ℚ) * c = (c.num : ℚ) := Rat.den_mul_eq_num c
  refine ⟨N * c.den, Nat.mul_pos hN c.den_pos, u ^ c.num,
    h.scale (by exact_mod_cast hN) (by positivity) ?_, ?_⟩
  · rw [Nat.cast_mul, mul_comm, mul_assoc]
    congr 1
    exact_mod_cast hc.symm
  · rw [mul_smul, ← Nat.cast_smul_eq_nsmul ℚ c.den, smul_smul, hc, Int.cast_smul_eq_zsmul,
      smul_comm, r, Trop.prin_zpow]

variable [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]

lemma weaken (h : L.Trace s X p e E)
    (hq : L.Fits s q) (hd : L.Fits s d) (he : |p - q| + e ≤ d) :
    L.Trace s X q d E := by
  obtain ⟨N,hN,u,h,r⟩ := h
  exact ⟨N,hN,u,h.weaken (by positivity) hq hd he,r⟩

lemma mono (h : L.Trace s X p e E) (hd : L.Fits s d) (he : e ≤ d) :
    L.Trace s X p d E :=
  h.weaken h.fit hd (by simpa using he)

end Trace

variable [Lattice P] [L.Law] {D' : Display k} {P' : Type}
  [AddCommGroup P'] [Module ℝ P'] {L' : Orders D' P'}
  {F : DisplayMap D' D} {φ : P →ₗ[ℝ] P'} {s' : L'.S} {Y : D'.Test}

lemma Transports.trace (a : L.Transports L' F φ s s') {E} (h : L.Trace s (F.obj Y) p e E) :
    L'.Trace s' Y (φ p) (φ e) (Trop.map (a.map Y).hom E) :=
  h.maps (fun ht => a.test ht)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Orders
