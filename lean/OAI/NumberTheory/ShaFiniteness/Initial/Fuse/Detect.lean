module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Rebate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.WC.Bundle
open Filter Topology OAI.NumberTheory.HeckeWeil.AR
open Stage Stage.Obj Tower WC WC.Bundle

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
variable (A B : W.Bundle)

/-- Discrepancy closure of cuts of finite degree. -/
def Substantial (X : A.obj.Cut) : Prop :=
  X ∈ closure {x | A.Good x}

variable {A B} {X X' : A.obj.Cut} {Y : B.obj.Cut}
variable {v : V} {f : A.obj ⟶ₒ B.obj} {g : A.loc v ⟶ₜ B.loc v}

omit [W.Sound] in
theorem Good.substantial (hx : A.Good X) : A.Substantial X := subset_closure hx

theorem Rational.map_substantial (h : A.Rational B f) (hx : A.Substantial X) :
    B.Substantial (f.map X) :=
  Set.MapsTo.closure (fun _ hi => h.map hi) f.continuous_map hx

theorem Substantial.sup (hx : A.Substantial X) (hx' : A.Substantial X') :
    A.Substantial (X ⊔ X') := by
  exact map_mem_closure₂ (f := (· ⊔ ·)) (continuous_fst.sup continuous_snd) hx hx'
    (fun _ hi _ hj => Good.sup hi hj)

variable (A) in
theorem gap_trace_le (v : V) {d : ℝ} (hd : 0 ≤ d) (X X' : A.obj.Cut) :
    gap (A.trace v d X) (A.trace v d X') ≤ gap X X' * d := by
  rw [gap_eq, gap_eq, sub_mul, A.len_trace v hd, ← A.len_trace v hd (X ⊓ X')]
  exact sub_le_sub_left (len_mono (le_inf
    (A.trace_mono _ _ inf_le_left) (A.trace_mono _ _ inf_le_right))) _

private theorem detect_good (h : A.Rational B f) (p : A.Spec B f v g)
    (hx : A.Good X) (hy : B.Good Y) {c : ℝ}
    (hb : ∀ d > 0,
      gap ((p.bar d).map (A.trace v d X)) (B.trace v d Y) ≤ c * d) :
    gap (f.map X) Y ≤ c := by
  obtain ⟨HK, HI⟩ := h.grade hx hy
  obtain ⟨k, hk⟩ := h
  by_contra! he
  have hf := mul_pos (W.pos v) (sub_pos.mpr he)
  obtain ⟨d, hd, hbig⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_id.const_mul_atTop hf).eventually
      (eventually_gt_atTop (A.price (X ⊓ f.comap Y) + B.price (f.map X ⊔ Y) + k
        - (A.price X + B.price Y))))).exists
  simp only [id_eq] at hbig
  have e := hk.test p X Y d
  simp only [hx.price, hy.price, HK.price, HI.price, ← WithBot.coe_add, WithBot.coe_le_coe,
    p.defect_eq_gap X Y hd.le] at e
  linarith only [e, hbig, mul_le_mul_of_nonneg_left (hb d hd) (W.pos v).le]

theorem detect (h : A.Rational B f) (p : A.Spec B f v g)
    (hx : A.Substantial X) (hy : B.Substantial Y) {c : ℝ}
    (hb : ∀ d > 0,
      gap ((p.bar d).map (A.trace v d X)) (B.trace v d Y) ≤ c * d) :
    gap (f.map X) Y ≤ c := by
  have hs : IsClosed {z : A.obj.Cut × B.obj.Cut |
      gap (f.map z.1) z.2 ≤ gap z.1 X + (c + gap Y z.2)} :=
    isClosed_le (continuous_gap.comp ((f.continuous_map.comp continuous_fst).prodMk continuous_snd))
      (by fun_prop)
  have k : (X, Y) ∈ closure ({x | A.Good x} ×ˢ {y | B.Good y}) := by
    rw [closure_prod_eq]; exact ⟨hx, hy⟩
  refine (show gap (f.map X) Y ≤ gap X X + (c + gap Y Y) from
    closure_minimal ?_ hs k).trans_eq (by simp)
  rintro ⟨x, y⟩ ⟨hx', hy'⟩
  refine detect_good h p hx' hy' ?_
  intro d hd
  rw [add_mul, add_mul]
  exact (gap_triangle ..).trans (add_le_add
    (((p.bar d).gap_map_le_map ..).trans (A.gap_trace_le v hd.le x X))
    ((gap_triangle ..).trans (add_le_add (hb d hd) (B.gap_trace_le v hd.le Y y))))

end OAI.NumberTheory.ShaFiniteness.WC.Bundle
