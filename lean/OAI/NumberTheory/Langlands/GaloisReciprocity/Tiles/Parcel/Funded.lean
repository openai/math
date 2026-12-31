module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Coupon
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.MildOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Assets
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps

/-!
# Moderate coupons

`Funded` means having tickets at moderate coefficient.
Consequences: mild tails; cheap approximation; and a fixed
precision gradient useful for sorting.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Analysis.Langlands

open Real Logic.Langlands.Pulse


variable [Scope] [Clock]
  {L : ∀ [Tick], Mill} {s : ∀ [Tick], Side} {b : ∀ [Tick], Band}
  {A B : ∀ [Tick], Alphabet} {x y : ∀ [Tick], (L.slot s b).Flag A} {K : ℕ}

def Funded (K : ℕ) (x : ∀ [Tick], (L.slot s b).Flag A) : Prop :=
  ∃ c : ∀ [Tick], ℝ, Moderate base (glim c) ∧ Often (Ticket K c x)

lemma ticket_bound {c : ∀ [Tick], ℝ} (t : Often (Ticket K c x)) :
    glim (dist x 0) ≤ 2 * glim c := by
  pulse [t] with t; exact t.dist_zero cap_ge

lemma ticket_limited {c : ∀ [Tick], ℝ} (t : Often (Ticket K c x))
    (m : Limited (glim c)) :
    Limited (glim (dist x 0)) := by
  refine ((limited_ofNat 2).mul m).of_le ?_ (ticket_bound t)
  pulse; exact dist_nonneg

namespace Funded

lemma tame (h : Funded K x) : Tame x := by
  obtain ⟨c,m,t⟩ := h
  refine tame_iff.mpr (((limited_ofNat 2).moderate.mul m).of_le ?_ (ticket_bound t))
  pulse; exact dist_nonneg

lemma run (h : Funded K x) (f : ∀ [Tick], Port A B) :
    Funded K ((L.slot s b).run f x) := by
  obtain ⟨_,m,t⟩ := h
  exact ⟨_,m,by pulse [t] with h; exact h.run f⟩

lemma add (h : Funded K x) (g : Funded K y) : Funded K (x+y) := by
  obtain ⟨c,m,t⟩ := h
  obtain ⟨d,n,v⟩ := g
  exact ⟨c+d,by rw [glim_add]; exact m.add n,by pulse [t,v] with h g; exact h.add g⟩

lemma scale (h : Funded K x) {a : ∀ [Tick], ℝ}
    (pos : 0 ≤ glim a) (m : Moderate base (glim a)) :
    Funded K (x.scale a) := by
  obtain ⟨c,n,t⟩ := h
  exact ⟨a*c,by rw [glim_mul]; exact m.mul n,by pulse [pos,t] with p h; exact h.scale p⟩

private lemma one (h : Funded K x) :
    ∃ c : ∀ [Tick], ℝ, Moderate base (glim c) ∧ 1 ≤ glim c ∧ Often (Ticket K c x) := by
  obtain ⟨c,n,t⟩ := h
  refine ⟨c+1,by rw [glim_add, glim_one]; exact n.add moderate_one,?_,?_⟩
  · pulse [t] with h; exact le_add_of_nonneg_left h.nonneg
  · pulse [t] with h; exact h.mono (le_add_of_nonneg_right zero_le_one)

/-- At any width r up to cap, get approximation with r-weighted
error moderate. -/
private lemma get (h : Funded K x) {r : ∀ [Tick], ℝ} (hr : Wide r)
    (le : Often (r ≤ cap)) :
    ∃ (u : ∀ [Tick], (L.slot s b).Flag A) (c : ∀ [Tick], ℝ), Moderate base (glim c) ∧
      Moderate base (glim (dist x u * r)) ∧ Hazy x u ∧
      Often (u.InRange (-r) r ∧ (L.fee s b).pay u ≤ ↑(c * book K L s b : ℝ)) := by
  obtain ⟨c,m,l,t⟩ := h.one
  obtain ⟨u,p⟩ := Often.choose (p := fun u : (L.slot s b).Flag A =>
      dist x u * r ≤ c*c ∧ u.InRange (-r) r ∧
        (L.fee s b).pay u ≤ ↑(c * book K L s b : ℝ)) (by
    pulse [l,t,hr.top m,le] with l t lo hi
    have pc := zero_lt_one.trans_le l
    have pr := pc.trans_le lo
    obtain ⟨u,b,d,g⟩ := t.proxy (r/c) ((one_le_div pc).mpr lo)
      ((div_le_self pr.le l).trans hi)
    rw [mul_div_cancel₀ _ pc.ne'] at b
    rw [div_div_eq_mul_div, le_div_iff₀ pr] at d
    exact ⟨u,d,b,g⟩)
  have d : Moderate base (glim (dist x u * r)) := by
    refine (m.mul m).of_le ?_ ?_
    · pulse [hr.pos] with e; exact mul_nonneg dist_nonneg e.le
    · pulse [p] with p; exact p.1
  refine ⟨u,c,m,d,hazy_iff.mpr ?_,by pulse [p] with p; exact p.2⟩
  rw [glim_mul] at d
  simpa [hr.pos.ne'] using d.mul_negligible hr.invNegl

lemma mild (h : Funded K x) : Mild x := by
  refine ⟨h.tame, fun {r} hr => ?_⟩
  rcases le_total (glim r) (glim cap) with hr'|hr'
  · obtain ⟨u,_,_,_,e,p⟩ := h.get hr (by pulse [hr'] with g; exact g)
    exact ⟨u,e,by pulse [p] with p; exact p.1⟩
  · obtain ⟨u,_,_,_,e,p⟩ := h.get wide_cap (by pulse; exact le_rfl)
    exact ⟨u,e,by pulse [hr',p] with q p; exact p.1.mono (neg_le_neg q) q⟩

lemma proxy (h : Funded K x) (hw : Often L.Works) (hb : Bench L s b) :
    ∃ u : ∀ [Tick], (L.slot s b).Flag A,
      Moderate base (glim (dist x u * cap)) ∧ Hazy x u ∧ Fits u ∧
      Costs rate (b.vol s) ((L.fee s b).toll cap u) := by
  obtain ⟨u,c,m,d,e,p⟩ := h.get wide_cap (by pulse; exact le_rfl)
  refine ⟨u,d,e,?_,?_⟩
  · unfold Fits; pulse [p] with p; exact p.1
  obtain ⟨t,n,g⟩ := hb.total hw
  have mc : Moderate rate (glim cap) := glim_cap ▸ moderate_self
  let q : ∀ [Tick], ℝ := ((1 + cap)*b.w⁻¹)^K + cap*t
  have mq : Moderate rate (glim q) := by
    unfold q; rw [glim_add, glim_pow, glim_mul, glim_add, glim_one, glim_mul]
    exact (((moderate_one.add mc).mul hb.width).pow _).add (mc.mul n)
  refine ⟨|c| * q + cap*t,?_,?_⟩
  · rw [glim_add, glim_mul, glim_abs, glim_mul cap]
    exact ((between.subpower.moderate.trans m).abs.mul mq).add (mc.mul n)
  pulse [p,g,hb.good] with p g good
  have nn := zero_le_one.trans cap_ge
  have high := mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp g) nn
  have wb : book K L s b ≤ q * b.vol s := by
    unfold q book Band.cost
    rw [div_eq_mul_inv, add_mul _ _ (b.vol _), mul_assoc cap, mul_comm (b.vol _)]
    exact add_le_add le_rfl high
  have pos := (mul_nonneg nn (L.fee s b).total_nonneg).trans (book_ge K _ good)
  rw [Fee.toll, add_mul, mul_assoc |c|, mul_assoc cap, EReal.coe_add]
  exact add_le_add (p.2.trans (EReal.coe_le_coe_iff.mpr
    (mul_le_mul (le_abs_self _) wb pos (abs_nonneg _)))) (EReal.coe_le_coe_iff.mpr high)

lemma cheap (h : Funded K x) (hw : Often L.Works) (hb : Bench L s b) : Cheap x := by
  obtain ⟨u,_,p⟩ := h.proxy hw hb
  exact ⟨h.tame,u,p⟩

/-- Finite array of tickets: can bound coefficients uniformly. -/
lemma uniform {ι : ∀ [Tick], Type*} [∀ [Tick], Fintype ι] [∀ [Tick], Nonempty ι]
    {f : ∀ [Tick], ι → (L.slot s b).Flag A}
    (h : ∀ i : ∀ [Tick], ι, Funded K (f i)) :
    ∃ c : ∀ [Tick], ℝ, Moderate base (glim c) ∧ Often (∀ i, Ticket K c (f i)) := by
  obtain ⟨i,p⟩ := Often.choose (p := fun i => ∀ c, Ticket K c (f i) →
      ∀ j, Ticket K c (f j)) (by
    pulse
    obtain ⟨i,_,m⟩ := Finset.exists_minimalFor (fun i => {c | Ticket K c (f i)}) _
      Finset.univ_nonempty
    refine ⟨i,fun c t j => ?_⟩
    by_contra nt
    have s' : {d | Ticket K d (f j)} ⊆ {d | Ticket K d (f i)} := by
      intro d (v : Ticket _ _ _)
      rcases le_total c d with q|q
      · exact t.mono q
      · exact (nt (v.mono q)).elim
    exact nt (m (Finset.mem_univ j) s' t))
  obtain ⟨c,m,t⟩ := h i
  exact ⟨c,m,by pulse [p,t] with p t; exact p _ t⟩

end Funded

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
