module
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Groove

/-! # Propagation to all packets -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test
open _root_.CategoryTheory Limits

variable {κ : Type} (S : Test κ)

/-- Groove plus rank splitting before quotient. -/
structure Scalene : Prop where
  nonneg (p) : 0 ≤ S.rank p
  groove (p q) : S.label p = S.label q → S.rank p = S.rank q →
    Relation.EqvGen S.Groove p q
  split (z) (r s : ℝ) : 0 ≤ r → 0 ≤ s →
    ∃ p q, ∃ c : BinaryBicone p q,
      c.fst ≫ c.inl + c.snd ≫ c.inr = 𝟙 _ ∧
      S.label p = z ∧ S.label q = z ∧ S.label c.pt = z ∧
      S.rank p = r ∧ S.rank q = s ∧ S.rank c.pt = r+s

variable {S} (good : S.Scalene) (P : S.Packet → Prop)

lemma Scalene.grooved (h : S.Scalene) : S.Grooved :=
  fun a b l i j => h.groove a b l (i.trans j.symm)

/-- A condition on packets stable by retracts and biproducts. -/
def ClosedTotals :=
  ∀ {ι : Type} [Fintype ι] (p : S.Packet) (q : ι → S.Packet),
    (∀ i, S.label (q i) = S.label p) →
    ∀ (u : ∀ i, p ⟶ q i) (v : ∀ i, q i ⟶ p), (∑ i, u i ≫ v i) = 𝟙 p →
    (∀ i, P (q i)) → P p

variable (tot : ClosedTotals P)
include tot


private lemma pair {p q : S.Packet} (c : BinaryBicone p q)
    (e : c.fst ≫ c.inl + c.snd ≫ c.inr = 𝟙 _)
    (l : S.label p = S.label c.pt) (k : S.label q = S.label c.pt) :
    P c.pt ↔ P p ∧ P q := by
  refine ⟨fun h => ⟨?_,?_⟩, fun h => ?_⟩
  · exact tot (ι := Unit) p (fun _ => c.pt) (fun _ => l.symm)
      (fun _ => c.inl) (fun _ => c.fst) (by simp) fun _ => h
  · exact tot (ι := Unit) q (fun _ => c.pt) (fun _ => k.symm)
      (fun _ => c.inr) (fun _ => c.snd) (by simp) fun _ => h
  · let a (b : Bool) := if b then p else q
    let u : ∀ b, c.pt ⟶ a b
      | true => c.fst
      | false => c.snd
    let v : ∀ b, a b ⟶ c.pt
      | true => c.inl
      | false => c.inr
    refine tot _ a ?_ u v ?_ ?_
    · rintro (_|_)
      · exact k
      · exact l
    · rw [Fintype.sum_bool]
      exact e
    · rintro (_|_)
      · exact h.2
      · exact h.1

include good

variable (groove : ∀ {p q}, Relation.EqvGen S.Groove p q → P p → P q)
include groove


omit good tot groove in
private lemma sweep (W : ℝ → Prop) (one : W 1)
    (add : ∀ r s, 0 ≤ r → 0 ≤ s → (W (r+s) ↔ W r ∧ W s))
    (r : ℝ) (hr : 0 ≤ r) : W r := by
  have nat (n : ℕ) : W n := by
    induction n with
    | zero =>
        rw [Nat.cast_zero]
        exact ((add 0 1 le_rfl zero_le_one).mp (by simpa)).1
    | succ n ih =>
        rw [Nat.cast_succ]
        exact (add _ _ (Nat.cast_nonneg _) zero_le_one).mpr ⟨ih,one⟩
  obtain ⟨n,hn⟩ := exists_nat_gt r
  have h : W (r+(n-r)) := by rw [add_sub_cancel]; exact nat n
  exact ((add _ _ hr (sub_nonneg.mpr hn.le)).mp h).1

lemma Scalene.all (one : ∀ p, S.rank p = 1 → P p)
    (p) : P p := by
  let W := fun r => ∀ q, S.label q = S.label p → S.rank q = r → P q
  have iff_at {q} {r} (h : S.label q = S.label p) (k : S.rank q = r) :
      W r ↔ P q :=
    ⟨fun a => a _ h k, fun a s l t =>
      groove (good.groove q s (h.trans l.symm) (k.trans t.symm)) a⟩
  refine sweep W (fun _ _ h => one _ h) ?_ _ (good.nonneg p) p rfl rfl
  intro r s hr hs
  obtain ⟨_,_,c,e,u,v,w,i,j,k⟩ := good.split (S.label p) r s hr hs
  rw [iff_at w k,iff_at u i,iff_at v j]
  exact pair P tot c e (u.trans w.symm) (v.trans w.symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Test
