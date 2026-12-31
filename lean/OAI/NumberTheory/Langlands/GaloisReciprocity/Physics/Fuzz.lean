module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Projection
import OAI.NumberTheory.Langlands.GaloisReciprocity.Bell

/-!
# Fuzzy prediction and script incidence

Uniform prediction estimate `Fuzz` at working word temperature, for
prediction up to small lists.

If every sample-pair indistinguishable by the first script remains so
for the second, then in particular we can use this to predict the
second hot output from the first with a small list of shifts.

Pass the resulting angle bound to projected scripts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics

open ArithmeticGeometry.Langlands SetTheory.Langlands

open EN Noise Fwd _root_.Filter

class Fuzz : Prop where
  predict (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ {S} {C : Climate S}, C.Valid →
      ∀ {A B D : Alphabet} [AddCommGroup D]
        (p : Port B A) (q : Port D A) (f : B → D),
      Few (listSize k ^ n) (fun x ↦ q.get x - f (p.get x)) →
      let t := temp (Word K k)
      t^2 * Real.log (Nat.card D) - ε ≤ pairing (C.tag p t) (C.tag q t)

namespace Calendar.Script

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Setup E K} {υ I : Type} [Fintype υ]
  {c : Calendar s υ I}
  {ι m n : Type} [Fintype ι] [Fintype m] [Fintype n]
  (p : c.Script ι m) (q : c.Script ι n) (b b' : Ori)

variable {A B : c.Pane → Alphabet} [∀ a, AddCommGroup (A a)] [∀ a, AddCommGroup (B a)]

private def still (u : ∀ a, Port (A a) (c.Heart ι a)) (x y : c.PulseInput ι) : Prop :=
  c.Small (fun a t ↦ (u a).get (x a t) - (u a).get (y a t))

private theorem eventually_ready [hc : Fact c.Valid] :
    ∀ᶠ a in c.all, (c.d a.1).Ready :=
  c.eventually_all.mpr (hc.out.eventually.mono fun _ hi _ ↦ hi.ready)

variable [hc : Fact c.Valid] [Fuzz]

private theorem hot (u : ∀ a, Port (A a) (c.Heart ι a))
    (v : ∀ a, Port (B a) (c.Heart ι a)) (h : ∀ x y, still u x y → still v x y)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ a in c.all,
      let t := temp (c.W a)
      let C := (c.d a.1).C
      t^2 * Real.log (Nat.card (B a)) - ε ≤ pairing (C.tag (u a) t) (C.tag (v a) t) := by
  choose x hx using fun a ↦ exists_surjective_nat (c.Heart ι a)
  let z (a : c.Pane) := (u a).put (x a 0)
  let y a s := z a ((u a).get (x a s))
  have hx' : still u x y := Small.of_zero
    (Eventually.of_forall fun _ ↦ funext fun _ ↦ by simp [y,z])
  obtain ⟨n,hn⟩ := h x y hx'

  have hl : Tendsto (fun a ↦ (c.d a.1).k) c.all atTop :=
    hc.out.large.comp tendsto_comap
  filter_upwards [hn, hl.eventually (Fuzz.predict K n ε he), eventually_ready] with a ha hp hv
  refine hp hv.climate (u a) (v a) ((v a).get ∘ z a) ?_
  refine Few.of_subset (fun w ↦ ?_) ha
  obtain ⟨s,rfl⟩ := hx a w
  exact ⟨s,rfl⟩

omit [Fact c.Valid] [Fuzz] in
private theorem high_eq (a : c.Pane) (h : (c.d a.1).Ready) :
    let C := (c.d a.1).C
    let t := temp (c.W a)
    C.tag (p.main .high a) (-t) = C.thermal (c.Heart ι a) (-t) + C.tag (p.back a) t := by
  intro C t
  have he := h.climate.tag_via_compl (p.main .high a).piece (-t)
  rw [Port.piece_port, neg_neg] at he
  rw [he, h.climate.tag_eq_hot (q := p.back a) (temp_nonneg _)]
  intro x y
  rw [back_iff]
  rw [Port.orbit_iff_compl, Piece.get_port, Piece.get_port]

private theorem cold (v : ∀ a, Port (B a) (c.Heart ι a))
    (h : ∀ x y, p.Quiet .high x y → still v x y) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ a in c.all,
      let t := temp (c.W a)
      let C := (c.d a.1).C;
      -ε ≤ pairing (C.tag (p.main .high a) (-t)) (C.tag (v a) t) := by
  filter_upwards [hot p.back v h ε he, eventually_ready] with a ha hv
  dsimp only at ha ⊢
  rw [p.high_eq a hv]
  apply le_trans _ (Rack.pairing_add_ge ..)
  rw [pairing_comm, hv.climate.pairing_tag_thermal, mul_neg, neg_mul, ← sq]
  linarith only [ha]

variable [DecidableEq ι] (l : ι → ℕ)

theorem low_imp (h : ∀ x y, p.Quiet .low x y → q.Quiet .low x y) :
    Fintype.card n ≤ pairing (p.project .low l) (q.project .low l) := by
  apply p.pairing_ge
  intro w hw
  filter_upwards [hot (p.main .low) (q.main .low) h _ (sub_pos.mpr hw), eventually_ready]
    with a ha hv
  have := hv.W_nontrivial
  rw [score, score, Rack.pairing_run]
  refine le_trans ?_ ha
  change w ≤ temp _ ^ 2 * Real.log (Nat.card (n → c.W a)) - _
  rw [temp_sq_mul_card_fun, sub_sub_cancel]

theorem mixed_imp (h : ∀ x y, p.Quiet .high x y → q.Quiet .low x y) :
    0 ≤ pairing (p.project .high l) (q.project .low l) := by
  apply p.pairing_ge
  intro w hw
  filter_upwards [p.cold (q.main .low) h _ (neg_pos.mpr hw)] with a ha
  rw [score, score, Rack.pairing_run]
  exact (neg_neg w).symm.le.trans ha

theorem high_imp (h : ∀ x y, p.Quiet .high x y → q.Quiet .high x y) :
    Fintype.card m ≤ pairing (p.project .high l) (q.project .high l) := by
  apply p.pairing_ge
  intro w hw
  filter_upwards [p.cold q.back h _ (sub_pos.mpr hw), eventually_ready] with a ha hv
  have := hv.W_nontrivial
  rw [score, score, Rack.pairing_run, pole, q.high_eq a hv]
  apply le_trans _ (Rack.pairing_add_right_ge ..)
  rw [hv.climate.pairing_tag_thermal, neg_mul_neg, ← sq]
  refine le_trans ?_ (add_le_add le_rfl ha)
  change w ≤ temp _ ^ 2 * Real.log (Nat.card (m → c.W a)) + _
  rw [temp_sq_mul_card_fun, ← sub_eq_add_neg, sub_sub_cancel]
variable {p q b} {κ : Type} [Fintype κ] [Thermal]
  {R T : c.Keys κ} {v : m → c.Pin κ ι} {w : n → c.Pin κ ι}

theorem Means.sublist (hp : p.Means R b v) (hq : q.Means R b w) (h : c.Sublist v w) :
    Fintype.card m ≤ pairing (p.project b l) (q.project b l) := by
  cases b with
  | low =>
    rw [pairing_comm]
    exact q.low_imp p l fun x y hxy ↦ (hp x y).mpr (((hq x y).mp hxy).low_sub h)
  | high =>
    exact p.high_imp q l fun x y hxy ↦ (hq x y).mpr (((hp x y).mp hxy).high_sub h)

theorem Means.cross (hp : p.Means R .low v) (hq : q.Means T .high w)
    (h : c.CutAcross R T v w) :
    0 ≤ pairing (p.project .low l) (q.project .high l) := by
  rw [pairing_comm]
  exact q.mixed_imp p l fun x y hxy ↦ (hp x y).mpr (((hq x y).mp hxy).cross h)

theorem Means.unique_of_sublist (hp : p.Means R b v) (hq : q.Means R b w)
    (h : c.Sublist v w) (hle : Fintype.card n ≤ Fintype.card m) :
    p.project b l = q.project b l := by
  have h₁ := hp.sublist l hq h
  rw [pairing, speed, speed] at h₁
  have h₂ : (Fintype.card n : ℝ) ≤ Fintype.card m := by exact_mod_cast hle
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  apply le_antisymm _ (sq_nonneg _)
  linarith

theorem Means.unique {q : c.Script ι m} (hp : p.Means R b v) (hq : q.Means R b v) :
    p.project b l = q.project b l := by
  classical
  refine hp.unique_of_sublist l hq (fun i ↦ ?_) le_rfl
  exact ⟨fun j ↦ if i = j then 1 else 0, by simp⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar.Script
