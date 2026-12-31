module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Sensor

/-!
Binary trees price a change of gates independently on each label, by
paying for overlap at each split. Keep an integrated witness for the
**total** local error, to allow using different comparison gates at each
evaluation point without any measurable choice.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Sensor

open _root_.MeasureTheory Shutter

variable {K : Sky} {S : Static} {F : Surface K S} {X : Shape K}
    {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {ι : Type} [DecidableEq ι]
    (s : Sensor F X μ) (a : Stamps K ι)

/-- A budget for splitting along the tags in u down to single cells.
Index ℕ bounds depth; real index allows for the scalar unlocalized
remainder. -/
inductive Tree : Finset ι → ℕ → ℝ → Prop where
  | leaf {u n C} (hu : u.card ≤ 1) (hC : 0 ≤ C) : Tree u n C
  | graft {u v n C D G}
      (hl : Tree u n C) (hr : Tree v n D) (hd : Disjoint u v)
      (h : ∀ A, C + D + s.rest ((a.part u).cut (⊤ : (F.slot X).Cut A))
        ((a.part v).cut ⊤) ≤ G) :
      Tree (u ∪ v) (n+1) G

variable {A : Alphabet}

/-- Cuts equivalent locally for the purpose of overlap. -/
def Similar (e : E) (x z : (F.slot X).Cut A) : Prop :=
  ∀ p q : Shutter K,
    s.ol (p.cut z) (q.cut z) e = s.ol (p.cut x) (q.cut x) e

variable {s a} {L : ℝ}

theorem Tree.witness {u : Finset ι} {n : ℕ} {C : ℝ}
    (h : s.Tree a u n C) (hs : s.Responds L) (hL : 0 ≤ L) (hf : F.SlotLaw)
    (hr : X.Regular) (hu : ∀ v, ((a.part v).shape X).Regular)
    {x y : (F.slot X).Cut A} (hx : Paid x) (hy : Paid y)
    (he : ∀ i, charge ((a.part {i}).cut y) = charge ((a.part {i}).cut x)) :
    ∃ f : E → ℝ, Integrable f μ ∧
      charge ((a.part u).cut y) - charge ((a.part u).cut x) ≤ C + (∫ e, f e ∂μ) ∧
      ∀ (e : E) z, s.Similar e x z →
        f e ≤ n * L * rdist ((a.part u).cut z) ((a.part u).cut y) := by
  have px (u) := paid_cut hf _ hr (hu u) hx
  have py (u) := paid_cut hf _ hr (hu u) hy
  have pt (u) := paid_cut (A := A) hf _ hr (hu u) paid_top
  induction h with
  | @leaf u n C h hC =>
    refine ⟨fun _ => 0, integrable_zero .., ?_,
      fun _ _ _ => mul_nonneg (by positivity) (rdist_nonneg ..)⟩
    rcases h.eq_or_lt with h|h
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
      simpa [he]
    rw [Finset.card_eq_zero.mp (by omega : u.card = 0)]
    simpa [bot_cut hf]
  | @graft u v n C D G _ _ hd h ih ih' =>
    obtain ⟨f,hf₀,hf₁,hf₂⟩ := ih
    obtain ⟨g,hg₀,hg₁,hg₂⟩ := ih'
    have hd' := a.disjoint hd
    refine ⟨fun e => f e + g e + (s.ol ((a.part u).cut x) ((a.part v).cut x) e -
      s.ol ((a.part u).cut y) ((a.part v).cut y) e),
      (hf₀.add hg₀).add ((hs.int ..).sub (hs.int ..)), ?_, ?_⟩
    · simp only
      rw [integral_add _ _,
        integral_add hf₀ hg₀, integral_sub (hs.int ..) (hs.int ..),
        a.union, sup_cut _ _ hf, sup_cut _ _ hf]
      have hx' := (add_le_add_right (hs.rest_mono (px u) (px v) (pt u) (pt v)
        (cut_disjoint _ _ hf _ hd' _) (cut_mono _ le_top) (cut_mono _ le_top)) _).trans (h A)
      have hy' := hs.rest_nn (py u) (py v) (cut_disjoint _ _ hf _ hd' _)
      unfold rest defect at hx' hy'
      linarith only [hx', hy', hf₁, hg₁]
      · exact hf₀.add hg₀
      · exact (hs.int ..).sub (hs.int ..)
    · intro e z hz
      simp only
      rw [a.union, rdist_split hf z y _ _ hd', ← hz]
      push_cast
      exact (add_le_add (add_le_add (hf₂ e z hz) (hg₂ e z hz))
        (hs.lip ..)).trans (le_of_eq (by ring))

theorem Tree.pay_cut [IsProbabilityMeasure μ] [Fintype ι] [Nonempty ι]
    {n : ℕ} {C P : ℝ}
    (h : s.Tree a Finset.univ n C) (hs : s.Responds L) (hL : 0 ≤ L) (hf : F.SlotLaw)
    (hr : X.Regular) (hu : ∀ v, ((a.part v).shape X).Regular)
    (x : (F.slot X).Flag A) (g : ι → Equiv.Perm A) (t : ℝ)
    (he : ∀ e, ∃ z, s.Similar e (x.ge t) z ∧ rdist z (((a.pixel X).rotate g x).ge t) ≤ P) :
    (F.fee X).bill (((a.pixel X).rotate g x).ge t) ≤
      (F.fee X).bill (x.ge t) + ↑(C + n * L * P : ℝ) := by
  rcases lt_or_eq_of_le (le_top (a := (F.fee X).bill (x.ge t))) with hx|hx
  swap; · rw [hx, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
          exact le_top
  let y := (a.pixel X).rotate g x
  have hy : Paid (y.ge t) := rotate_finite hf _ _ _ _ hr (fun i => hu {i}) hx
  have heq (i) : charge ((a.part {i}).cut (y.ge t)) = charge ((a.part {i}).cut (x.ge t)) := by
    have h' := cut_rot hf (a.pixel X) x g t a (a.pixels X)
      (a.part {i}) i (fun _ hz => Finset.mem_singleton.mp hz)
    simp [y, h', charge]
  obtain ⟨f,hf₀,hf₁,hf₂⟩ := h.witness hs hL hf hr hu hx hy heq
  simp only [Stamps.univ, top_cut hf] at hf₁ hf₂
  rw [← Paid.coe_charge hx, ← hy.coe_charge, ← EReal.coe_add, EReal.coe_le_coe_iff, add_comm]
  apply sub_le_iff_le_add.mp
  refine hf₁.trans (add_le_add le_rfl ?_)
  have hle (e) : f e ≤ n * L * P := by
    obtain ⟨z,hz,hp⟩ := he e
    exact (hf₂ e z hz).trans (mul_le_mul_of_nonneg_left hp (by positivity))
  simpa using integral_mono hf₀ (integrable_const _) hle

/-- Build a balanced tree given a potential covering the splits. -/
theorem balanced {u : Finset ι} (pot : Finset ι → ℝ)
    (hp : ∀ v ⊆ u, 0 ≤ pot v)
    (h : ∀ v ⊆ u, ∀ w ⊆ u, Disjoint v w → ∀ A, pot v + pot w +
      s.rest ((a.part v).cut (⊤ : (F.slot X).Cut A)) ((a.part w).cut ⊤) ≤ pot (v ∪ w))
    (n : ℕ) (hu : u.card ≤ 2 ^ n) : s.Tree a u n (pot u) := by
  induction n generalizing u with
  | zero => exact .leaf (by simpa using hu) (hp _ le_rfl)
  | succ n ih =>
    obtain ⟨v,hv,hc⟩ := Finset.exists_subset_card_eq (min_le_left u.card (2^n))
    have hw : u \ v ⊆ u := Finset.sdiff_subset
    have hc' : (u \ v).card ≤ 2^n := by
      rw [Finset.card_sdiff_of_subset hv]
      rw [pow_succ] at hu
      omega
    have use (w) (hw : w ⊆ u) (hc : w.card ≤ 2^n) : s.Tree a w n (pot w) :=
      ih (fun _ h => hp _ (h.trans hw)) (fun _ h₁ _ h₂ => h _ (h₁.trans hw) _ (h₂.trans hw)) hc
    have hd : Disjoint (u \ v) v := Finset.sdiff_disjoint
    simpa [Finset.sdiff_union_of_subset hv] using
      Tree.graft (use _ hw hc') (use _ hv (by omega)) hd (h _ hw _ hv hd)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Sensor
