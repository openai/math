module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Reed
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Select

/-!
# Filling the ledger
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Reed

open CategoryTheory.Langlands


set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U}

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

variable [Serre.Available.{u}]
  {X : Role U r} {b : Audio f C P v} {D : Program} {n : ℕ}

variable (L : Reed X b a N D n)

lemma cap :
    ∃ k, On N U n fun i m => ∀ t ∈ D.launches,
      gap (L.foot t i m) ⊥ ≤ k * (v.width i * X.buck b i) := by
  choose p _ hp using fun t : D.Launch => (L.gem t).rate (N := N) L.play D.P D.Ppos.le n
  obtain ⟨k, hk⟩ := Set.finite_range (fun t => D.P*p t) |>.bddAbove
  refine ⟨k, ?_⟩
  filter_upwards [eventually_all.2 hp] with i hi m hm t ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hk ⟨⟨t, ht⟩, rfl⟩)
    (mul_nonneg (v.width_pos i).le (buck_pos ..).le))
  have h := (hi ⟨t, ht⟩ m hm).bound
  rw [max_eq_left (mul_nonneg (v.width_pos i).le D.Ppos.le)] at h
  rw [gap, inf_bot_eq]
  simp only [rk_bot, sub_zero]
  exact h.trans (le_of_eq (by ring))

lemma stock {δ : ℝ} (hd : 0 < δ) :
    ∃ κ, On N U n fun i m => ∃ s : Finset (L.Mark m),
      s.card * X.cent b i ≤ κ * X.buck b i ∧
      ∀ t ∈ D.launches, ∀ p : L.Mark m,
        gap (p.item t) (head t s p.key) ≤ δ * (v.width i * X.cent b i) := by
  let T := D.Launch × D.Key
  obtain ⟨k, hk⟩ := L.cap
  refine ⟨Fintype.card T * k / (δ/2), ?_⟩
  filter_upwards [hk, eventually_all.2 (fun t : D.Launch => L.near t _ (half_pos hd))]
    with i hk h m hm
  have vp := v.width_pos i
  have cp := X.cent_pos b i
  have pos : 0 < δ * (v.width i * X.cent b i) := by positivity
  let item (t : T) (p : L.Mark m) : X.Tile b i :=
    if t.2 ≤ p.key then p.item t.1 else ⊥
  have near (t) (p) : gap (item t p) (L.foot t.1 i m) ≤
      δ * (v.width i * X.cent b i) / 2 := by
    unfold item
    split
    · exact (h t.1 m hm p).trans (le_of_eq (by ring))
    · exact (gap_nonpos.mpr bot_le).trans (half_pos pos).le
  obtain ⟨s, hs, cov⟩ := select_family item _ pos near (fun t => hk m hm _ t.1.2)
  refine ⟨s, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos hd)]
    apply le_of_mul_le_mul_right _ vp
    refine le_trans ?_ (hs.trans ?_)
    · exact le_of_eq (by ring)
    · exact le_of_eq (by ring)
  · intro t ht p
    have le : s.sup (item (⟨t, ht⟩, p.key)) ≤ head t s p.key := by
      apply Finset.sup_le
      intro q hq
      unfold item
      split
      · exact Finset.le_sup (s := tail s p.key) (f := Mark.item t)
          (Finset.mem_filter.mpr ⟨hq, by assumption⟩)
      · exact bot_le
    specialize cov (⟨t, ht⟩, p.key) p
    rw [show item _ p = p.item t from ite_eq_left le_rfl] at cov
    exact (gap_anti_right le _).trans cov

omit [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available] in
lemma choiceOn {A : ∀ i, Pass N i → Type*} [∀ i m, Nonempty (A i m)]
    {p : ∀ i m, A i m → Prop} (h : On N U n fun i m => ∃ x, p i m x) :
    ∃ f : ∀ i m, A i m, On N U n fun i m => p i m (f i m) := by
  refine ⟨fun i m => Classical.epsilon (p i m), ?_⟩
  exact h.mono fun i hi m hm => Classical.epsilon_spec (hi m hm)

lemma ledger {δ : ℝ} (hd : 0 < δ) : Nonempty (L.Ledger δ) := by
  obtain ⟨κ, h⟩ := L.stock hd
  obtain ⟨s, hs⟩ := choiceOn h
  exact ⟨s, ⟨κ, hs.mono fun i hi m hm => (hi m hm).1⟩, hs.mono fun i hi m hm => (hi m hm).2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Reed
