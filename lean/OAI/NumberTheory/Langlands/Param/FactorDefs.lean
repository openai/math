module

public import OAI.NumberTheory.Langlands.ParamBasic

/-!
# Order and factors

The order on parameters is by addition of summands. Factors are the multiset of simple
summands. Here we give the definitions, independently of representation-theoretic input.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

variable {G : Type*} [Group G] [TopologicalSpace G]

instance : PartialOrder (Param G) where
  le P Q := ∃ R, Q = P + R
  le_refl P := ⟨0, (add_zero P).symm⟩
  le_trans := by
    rintro P Q R ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, add_assoc _ _ _⟩
  le_antisymm := by
    rintro P Q ⟨a, rfl⟩ ⟨b, hb⟩
    have hd := congr_arg dim hb
    rw [dim_add, dim_add] at hd
    have ha : a = 0 := a.dim_eq_zero_iff.mp (by omega)
    rw [ha, add_zero]

instance : CanonicallyOrderedAdd (Param G) where
  exists_add_of_le h := h
  le_self_add _ b := ⟨b, rfl⟩
  le_add_self _ b := ⟨b, add_comm _ _⟩

instance : IsOrderedCancelAddMonoid (Param G) where
  add_le_add_left := by
    rintro P Q ⟨a, rfl⟩ R
    exact ⟨a, add_right_comm _ _ _⟩
  le_of_add_le_add_left := by
    rintro P Q R ⟨a, ha⟩
    rw [add_assoc] at ha
    exact ⟨a, add_left_cancel ha⟩

theorem strictMono_dim : StrictMono (dim (G := G)) := by
  intro P Q h
  obtain ⟨a, rfl⟩ := exists_add_of_le h.le
  rw [dim_add, lt_add_iff_pos_right, dim_pos_iff]
  rintro rfl
  exact h.ne (add_zero P).symm

theorem dim_le {P Q : Param G} (h : P ≤ Q) : P.dim ≤ Q.dim :=
  strictMono_dim.monotone h

theorem eq_of_le_of_dim_le {P Q : Param G} (h : P ≤ Q) (hd : Q.dim ≤ P.dim) : P = Q :=
  h.eq_or_lt.resolve_right (fun hn => hd.not_gt (strictMono_dim hn))

variable {ι : Type*}

/-- Decode a multiset of block labels for P. This will be used with various labellings
of simple parameters, for which the multiset is unique. -/
@[no_expose]
def decode (P : Param G) (f : ι → Param G) (valid : ι → Prop) : Multiset ι :=
  Classical.epsilon (fun m => (∀ i ∈ m, valid i) ∧ (m.map f).sum = P)

theorem decode_spec_of_exists {P : Param G} {f : ι → Param G} {valid : ι → Prop}
    (h : ∃ m : Multiset ι, (∀ i ∈ m, valid i) ∧ (m.map f).sum = P) :
    (∀ i ∈ P.decode f valid, valid i) ∧ ((P.decode f valid).map f).sum = P :=
  Classical.epsilon_spec h

/-- Multiset of simple summands. -/
def factors (P : Param G) : Multiset (Param G) :=
  P.decode id Simple

open Classical in
/-- Multiplicity of P in Q (zero unless P simple). -/
def mult (P Q : Param G) : ℕ :=
  Q.factors.count P

theorem mult_eq_count [DecidableEq (Param G)] (P Q : Param G) :
    P.mult Q = Q.factors.count P := by
  unfold mult
  congr

end OAI.NumberTheory.Langlands.Param
