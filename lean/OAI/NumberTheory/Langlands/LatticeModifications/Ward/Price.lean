module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ward.Upper.Energy

/-!
# Saturation through scalars (Paper 4)

Weak effective fees are trapped between zero and scalar levels.
Hence, given the tail bound, exact energy is equivalent to the scalar law.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ward

open AG Wall

variable {R : Roster} {S : Shape R} {O : Layer S}
  {M : Farm O} {X : Type*} {w : Ward M X} {D : Set X}

noncomputable def cost (w : Ward M X) : ℝ := w.σ * w.C.gross w.L
noncomputable def const (w : Ward M X) (c : ℝ) : VDivR M.param :=
  (c/w.depth) • VDivR.scalar _

@[simp] lemma polar_const (w : Ward M X) (c) : w.polar (w.const c) = w.L := by
  simp [polar,const]

@[simp] lemma eval_const (w : Ward M X) (c) (y : M.param.Touch) :
    y.eval (w.const c) = c/w.depth := by
  simp [const]

variable [TopologicalSpace X]
  {A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
  {P : Surface X A}
  {d : VDivR M.param} {c : ℝ}

namespace Ready
variable (h : w.Ready D)
include h

lemma fee_const (c x) (hx : x ∈ D) : w.fee (w.const c) x = c := by
  rw [Ward.const,h.smul _ _ x hx,h.scalar x hx,div_mul_cancel₀ _ h.depth_pos.ne']

lemma tab_const (r : P.Rich D) (c) : w.tab P D (w.const c) = P.env D (fun _ => c) :=
  ((h.forms r _).congr fun _ hx => h.fee_const c _ hx).env.symm

lemma delta_const (c) : w.σ * w.C.delta w.depth w.L 0 (w.const c) = c * w.cost := by
  have t := h.honest.delta_scalar w.depth w.L 0 (c/w.depth)
  rw [zero_add] at t
  rw [Ward.const,t,cost]
  field_simp [h.depth_pos.ne']

lemma bill_le {J} (hw : J ∈ M.special.gd.weak) (d e) :
    w.bill J d e ≤ w.σ * w.C.gross J := by
  rw [bill,Farm.Crop.gross]
  apply mul_le_mul_of_nonneg_left _ h.nonneg
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · exact le_rfl
  · exact h.honest.load_nonneg (Farm.mild_of_weak hw _)

end Ready

omit [TopologicalSpace X] in
lemma bill_add (w : Ward M X) (J d e f) :
    w.bill J (d + f) (e + f) = w.bill J d e := by
  simp [bill]

omit [TopologicalSpace X] in
lemma bill_dip (w : Ward M X) (J d e t) :
    w.bill J (w.dip t d) (w.dip t e) = w.bill J d e :=
  w.bill_add ..

lemma Upper.tail_const (h : w.Upper P D)
    {J} (hw : J ∈ M.special.gd.weak) (hl : J - w.L ∈ M.special.gd.weak)
    (c : ℝ) : TailLE (P.env D fun _ => c) ⊥ (w.σ * w.C.gross J) := by
  rw [← h.tab_const h.rich, ← h.tab_zero P]
  exact (h.tail _ _ hw (by rwa [polar_const])).mono (h.bill_le hw _ _)


lemma Upper.height_le (h : w.Upper P D) (bot : rk (⊥:A) = 0)
    (hl : w.L ∈ M.special.gd.weak) (hc : 0 ≤ c) :
    rk (P.env D fun _ => c) ≤ c * w.cost := by
  have hu := h.rank (d := 0) (e := w.const c)
    (by rwa [polar_zero]) (by rwa [polar_const])
    (fun i => by rw [map_zero,eval_const]; exact div_nonneg hc h.depth_pos.le)
  rwa [h.tab_zero,bot,sub_zero,h.tab_const h.rich,h.delta_const] at hu

lemma Upper.shelf_of (h : w.Upper P D) (bot : rk (⊥:A) = 0)
    (hl : w.L ∈ M.special.gd.weak)
    (low : ∀ c : ℝ, 0 < c → c * w.cost ≤ rk (P.env D fun _ => c)) :
    P.Shelf D w.cost := by
  refine ⟨h.rich, ?_, ?_⟩
  · convert (h.soft (w.const 1)).isOpen 0 le_rfl
    exact Set.ext fun x => ⟨fun hx => ⟨hx, by rw [h.fee_const 1 x hx]; norm_num⟩, And.left⟩
  · intro c hc
    rcases hc.eq_or_lt with rfl | hc'
    · rw [P.env_free fun _ _ => le_rfl,bot,zero_mul]
    · exact le_antisymm (h.height_le bot hl hc) (low c hc')

namespace Full
variable (h : w.Full P D)
include h

lemma paid_const (hc : 0 ≤ c) : w.PaidUpThrough P D (w.const c) := by
  refine h.paid ?_ h.weak (by simpa using h.weak) ?_
  · have z := h.shelf.height le_rfl
    rwa [P.env_free fun _ _ => le_rfl,zero_mul] at z
  · rw [h.delta_const,h.tab_const h.rich,h.shelf.height hc]; exact le_rfl


lemma rank_price (hw : w.polar d ∈ M.special.gd.weak)
    (hd : ∀ i, 0 ≤ (w.C.row i).eval d) :
    rk (w.tab P D d) = w.σ * w.C.delta w.depth w.L 0 d := by
  obtain ⟨b,hb⟩ := (Set.finite_range fun i => (w.C.row i).eval d * w.depth).bddAbove
  refine h.paid_const (le_max_right b 0) d hw fun i => ⟨hd i, ?_⟩
  rw [eval_const,le_div_iff₀ h.depth_pos]
  exact le_trans (hb (Set.mem_range_self i)) (le_max_left ..)

lemma price (hd : VDivR.Effective d) (hw : w.polar d ∈ M.special.gd.weak) :
    rk (w.tab P D d) = w.σ * w.C.delta w.depth w.L 0 d :=
  h.rank_price hw fun i => (w.C.row i).eval_nonneg hd

lemma through (cap) : w.PaidUpThrough P D cap :=
  fun _ hw hd => h.rank_price hw fun i => (hd i).1

end Full
end OAI.NumberTheory.Langlands.LatticeModifications.Ward
