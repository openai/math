module

public import OAI.NumberTheory.Langlands.WD.SquareCriterion
public import OAI.NumberTheory.Langlands.WD.EndpointCriterion
public import OAI.NumberTheory.Langlands.WD.PureTheory
import OAI.NumberTheory.Langlands.WD.PureConsequences
import OAI.NumberTheory.Langlands.WD.SquareCriterionClosure
import OAI.NumberTheory.Langlands.WD.EndpointCriterionClosure
import OAI.NumberTheory.Langlands.WD.PureTheoryClosure

/-!
# WD linear algebra propositions (Paper 7)

Collected unconditional propositions. For consumers use cut APIs instead.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD.Results

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]


/-! To specialize to linear algebra with a single Φ, take the cyclic group. -/

@[instance_reducible] def cyclic (Q : ℕ) (hQ : 1 < Q) : WeilDegree (Multiplicative ℤ) where
  q := Q
  one_lt_q := hQ
  deg := Multiplicative.toAdd
  deg_mul _ _ := rfl
  deg_surjective := fun _ => ⟨_, rfl⟩
  continuous_deg := continuous_of_discreteTopology
  compact_ker := show IsCompact ({1} : Set (Multiplicative ℤ)) from isCompact_singleton

section
variable {V : Type} [AddCommGroup V] [Module k V]

open Module End

omit [CharZero k] in
theorem relation_zpow (Q : k) (hQ : Q ≠ 0)
    (F : (End k V)ˣ) (N : End k V) (h : ∀ x, F.val (N x) = Q • N (F.val x))
    (n : ℤ) : ∀ x, (F ^ n).val (N x) = Q ^ n • N ((F ^ n).val x) := by
  let P (i : ℤ) := ∀ x, (F ^ i).val (N x) = Q ^ i • N ((F ^ i).val x)
  have step (i : ℤ) : P (i+1) ↔ P i := by
    have hp : F ^ (i+1) = F * F^i := by rw [add_comm, zpow_add, zpow_one]
    unfold P
    rw [hp, zpow_add₀ hQ, zpow_one]
    simp only [Units.val_mul, mul_apply, ← smul_smul]
    have hi : Function.Injective F.val :=
      Function.LeftInverse.injective (g := F⁻¹.val) (fun x => by simp [← mul_apply])
    exact forall_congr' fun x => by rw [← h, ← map_smul, hi.eq_iff]
  change P n
  induction n using Int.induction_on with
  | zero => simp [P]
  | succ i ih => exact (step _).mpr ih
  | pred i ih => rwa [← step, sub_add_cancel]

/-- Single-operator input as a WD pair, for use in e.g. `square`. -/
def fromScaling (Q : ℕ) (hQ : 1 < Q) [FiniteDimensional k V]
    (F : (End k V)ˣ) (N : End k V) (hn : IsNilpotent N)
    (h : ∀ x, F.val (N x) = (Q:k) • N (F.val x)) :
    letI := cyclic Q hQ; WD k (Multiplicative ℤ) :=
  letI := cyclic Q hQ
  { r := FRep.mk V ((Units.coeHom _).comp (zpowersHom _ F))
    N := N
    nilpotent := hn
    relation := relation_zpow (Q:k) (by exact_mod_cast (show Q ≠ 0 from by omega)) F N h
    openKer := isOpen_discrete _ }

theorem fromScaling_frob (Q : ℕ) (hQ : 1 < Q) [FiniteDimensional k V]
    (F : (End k V)ˣ) (N : End k V) (hn : IsNilpotent N)
    (h : ∀ x, F.val (N x) = (Q:k) • N (F.val x)) :
    letI := cyclic Q hQ
    (fromScaling Q hQ F N hn h).r.ρ (frob (Multiplicative ℤ)) = F.val := by
  let := cyclic Q hQ
  change (F ^ deg (frob (Multiplicative ℤ))).val = _
  rw [deg_frob, zpow_one]

end

variable [IsAlgClosed k]

/-- P7 prop:square. -/
theorem square (D : WD k W) (w : ℝ) (b : ℤ)
    (h : ∀ x ∈ (D.tensor D).coinv.roots (frob W),
        IsIntegral ℤ x ∧ AllNormLe x ((q W : ℝ) ^ w))
    (hd : let E := D.dual.tate b
          ∀ x ∈ (E.tensor E).coinv.roots (frob W),
            IsIntegral ℤ x ∧ AllNormLe x ((q W : ℝ) ^ (2 * b - w))) (j : ℤ) :
    (∀ x ∈ (D.gr j).roots (frob W),
      HasAllNorm x ((q W : ℝ) ^ ((w - j) / 2)) ∧
      IsIntegral ℤ x ∧ IsIntegral ℤ ((q W : k)^b / x)) ∧
    ((D.gr j).dim ≠ 0 → |(j:ℝ)| ≤ min w (2 * b - w)) := by
  have := squareCriterion
  have hg : 0 < deg (frob W) := by simp
  have hp := D.pure_of_squareBound w b hg (fun x hx => by simpa using (h x hx).2)
    (fun x hx => by simpa using (hd x hx).2)
  have hi := D.isIntegral_of_square hg (fun x hx => (h x hx).1)
  have hi' := (D.dual.tate b).isIntegral_of_square hg (fun x hx => (hd x hx).1)
  constructor
  · intro x hx
    have hx' := Multiset.mem_of_le (D.roots_gr_le _ _) hx
    refine ⟨hp j x hx, hi x hx', hi' _ ?_⟩
    rw [r_tate, FRep.roots_tateWeil, Multiset.mem_map, r_dual, FRep.roots_dual]

    exact ⟨x⁻¹, Multiset.mem_map.mpr ⟨x, hx', rfl⟩, by simp [div_eq_mul_inv]⟩
  · intro hj
    refine le_min (hp.grade_bound hg hi hj) ?_
    rw [sub_eq_neg_add]
    apply Pure.grade_bound (hp.dual.tate b) hg hi'
    rwa [gr_tate, FRep.dim_tateWeil, (D.gr_dual _).dim, FRep.dim_dual, dim_gr_neg]

/-- P7 prop:adjacent, filtered result. -/
theorem adjacent {n : ℕ} (D : Fin (n+1) → WD k W) (A : Fin n → WD k W)
    (s : Scale k) (w : Fin n → ℝ)
    (h0 : (D 0).Iso 0) (he : ∀ i, (D i.castSucc).SES (D i.succ) (A i))
    (h : ∀ i, (A i).PureFor s (w i)) (hw : ∀ i j, i < j → w i < w j + 2) :
    (D (Fin.last n)).fss.Iso (pi fun i => (A i).fss) ∧
    (∀ v, (∀ i, w i = v) → (D (Fin.last n)).PureFor s v) := by
  have := pureTheory
  refine ⟨fss_iso_pi D A s w h0 he h hw, fun v hv => pureFor_of_filtration D A h0 he ?_⟩
  intro i
  rw [← hv i]
  exact h i

variable {A B C : WD k W} {s : Scale k} {w : ℝ}

/-- P7 prop:adjacent, unique splitting. -/
theorem unique {i : A.Hom B} {p : B.Hom C} (e : ShortExact i p)
    (ha : A.PureFor s (w+1)) (hc : C.PureFor s w) :
    ∃! f : C.Hom B, Function.RightInverse f p := by
  have := pureTheory
  exact e.existsUnique_section ha hc (by linarith) (by linarith)

/-- P7 two:d:reconstruct. -/
theorem reconstruct (hp : A.PureFor s w) (hd : A.r.dim ≤ B.r.dim)
    (h₁ : B.coinv.roots (frob W) ≤ A.coinv.roots (frob W))
    (h₂ : B.ker.roots (frob W) ≤ A.ker.roots (frob W))
    (hc : B.c2 ≤ A.c2) :
    B.coinv.roots (frob W) = A.coinv.roots (frob W) ∧
    B.ker.roots (frob W) = A.ker.roots (frob W) ∧
    B.PureFor s w ∧
    (A.Fss → Module.End.IsSemisimple (B.coinv.ρ (frob W)) →
      (∀ g, 0 < deg g → A.coinv.char g = B.coinv.char g) → A.Iso B) := by
  have := endpointCriterion
  have := pureTheory
  obtain ⟨x, y, z⟩ := reconstruct_of_endpoints hp hd h₁ h₂ hc
  exact ⟨x, y, z, fun hf => iso_of_endpoints hp hf hd h₂ hc⟩

end OAI.NumberTheory.Langlands.WD.Results
