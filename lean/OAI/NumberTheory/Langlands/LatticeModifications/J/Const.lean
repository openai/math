module

public import OAI.NumberTheory.Langlands.LatticeModifications.JBasic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.TeichmullerDigits

/-! J-rationality over perfect domains. -/
public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.J
open AG _root_.OAI.NumberTheory.Langlands.Witt Function Polynomial

variable {p : ℕ} [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E}
    {R : Type} [CommRing R] [IsDomain R] [Algebra k R] [ZeroCast R p] [PerfectRing R p]

private lemma entries (x : J p R n σ) (e : E) (i j : Fin n) :
    ∃ y, Laurent.map (algebraMap k R) y = (x.gauge e).val i j := by
  let v (e) := (x.gauge e).val i j
  have cyc (d : ℕ) (a : ℤ) : (v e).digit a ^ p^d = (v ((σ^d) e)).digit a := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, pow_mul, ih, ← Laurent.digit_frob]
      unfold v
      rw [x.fixed_entry, pow_succ']; rfl
  have h (a : ℤ) : (v e).digit a ∈ (algebraMap k R).range := by
    apply (IsAlgClosed.splits (X^(p^orderOf σ)-X)).mem_range_of_isRoot
    · refine (monic_X_pow_sub ?_).ne_zero
      rw [degree_X]
      exact_mod_cast one_lt_pow₀ (Fact.out : p.Prime).one_lt (orderOf_pos σ).ne'
    · simp [IsRoot, cyc (orderOf σ)]
  choose f hf using h
  obtain ⟨b,hb⟩ := Laurent.eventually_digit_zero (v e)
  obtain ⟨y,hy⟩ := Laurent.exists_digit (p := p) f ⟨b, fun a ha => (algebraMap k R).injective
    (by rw [hf, hb _ ha, map_zero])⟩
  exact ⟨y, Laurent.ext_digit (fun _ => by rw [Laurent.digit_map, hy, hf])⟩

lemma map_const_bijective :
    Bijective (map (p := p) (n := n) (σ := σ) (algebraMap k R)) := by
  let f := Laurent.map (p := p) (algebraMap k R)
  have hi : Injective f := by
    intro x y h; apply Laurent.ext_digit
    intro i; apply (algebraMap k R).injective
    simpa only [f, Laurent.digit_map] using congrArg (·.digit i) h
  refine ⟨(fun _ _ e => J.ext (Gauge.map_injective hi (congrArg gauge e))), fun x => ?_⟩
  choose a ha using entries (p := p) (n := n) (σ := σ) (R := R) k
  have m (x) (e) : f.mapMatrix (a x e) = (x.gauge e).val := Matrix.ext (ha x e)
  have hm : Injective (f.mapMatrix (m := Fin n)) :=
    fun _ _ h => Matrix.ext fun i j => hi (congrArg (· i j) h)
  let g : Gauge n E (Laurent p k) := fun e => ⟨a x e, a x⁻¹ e,
    hm (by erw [map_mul,m,m,map_inv,map_one]; exact Units.mul_inv _),
    hm (by erw [map_mul,m,m,map_inv,map_one]; exact Units.inv_mul _)⟩
  refine ⟨J.mk g ?_, J.ext (funext fun e => Units.ext (m ..))⟩
  funext e; apply Units.ext; ext i j : 1
  change Laurent.frob (a x (σ.symm e) i j) = a x e i j
  apply hi
  apply Laurent.ext_digit
  intro d
  unfold f
  rw [Laurent.digit_map, Laurent.digit_frob, map_pow, ← Laurent.digit_map, ha,
    ← Laurent.digit_frob, x.fixed_entry, ha, Equiv.apply_symm_apply]

end OAI.NumberTheory.Langlands.LatticeModifications.J
