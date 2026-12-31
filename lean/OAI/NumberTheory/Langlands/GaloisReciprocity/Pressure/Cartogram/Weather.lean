module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Cartogram

/-!
# Cartogram payouts with unloaded or high-loaded blocks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open ArithmeticGeometry.Langlands.Marker _root_.Finset
open scoped Classical
variable {p : Nat.Primes} {F : GField} {ι W : Type} [Fintype ι] [AddCommGroup W] [Finite W]
  {I : Type} [Fintype I]

namespace Cartogram

variable (a : Cartogram I)
  (P : Port p F ι W) (v : FinPlace F) (c : I → Port.BillLeaf F ι W) (r : Rates) (l : ℝ)

def Clean : Prop := ∀ ⦃i j⦄, a.E.r i j → (c i).tag = (c j).tag

structure Wet : Prop where
  mild : 2 * (a.ht * a.n) * r.round.Q^2 ≤ r.ε
  covers (i) {J : Type} [Fintype J] {f : J → I} : Tray (a.E.r i) f →
    P.Covers v (c ∘ f) r l (a.bunch c i)

structure Calm (A B fee : ℝ) : Prop extends a.Approved v c r A B where
  fee₀ : 0 ≤ fee
  pays : a.tab r ≤ fee
  sticker i : fee + r.rate + 3*r.ε ≤ (c i).fee
  rainy : a.Clean c ∨ a.Wet P v c r l

/-- top high; tau = ht × #high. -/
structure Storm (A B fee : ℝ) (d : ℕ) (top : I) (tau e : ℝ)
    : Prop extends a.Approved v c r A B where
  fee₀ : 0 ≤ fee
  copies : 0 < d
  pays : a.tab r ≤ fee + tau * (d:ℝ)⁻¹
  ratio_one : tau ≤ 1

  card : tau = a.ht * Nat.card {i // (c i).x = (c top).x}
  price i : (c i).x = (c top).x → fee + r.rate + 3*r.ε ≤ (c i).fee
  plus i : (c i).x ≠ (c top).x → fee + 1 + r.rate + 3*r.ε ≤ (c i).fee
  high i : (c i).x = (c top).x → (c i).amp = (c top).amp
  toward i j : (c j).x = (c top).x → a.d i j = scale v.p (c i).x * a.ht
  clean : a.Clean c
  tolerance : 0 ≤ e
  accuracy : A * e ≤ r.ε
  cloud : ∃ u V, P.Voltage r.round.f u d V e ∧
    (∀ i, (c i).x = (c top).x → u.Covers (c i).tag) ∧
    (∀ i, (c i).x ≠ (c top).x → u.Cross (c i).tag)

variable {a P v c r l} {A B fee : ℝ}

namespace Calm

variable (g : a.Calm P v c r l A B fee) (h : P.Safe v c r l)
include g h

lemma funded : a.Funded v c r (fun _ => fee) 0 0 0 := by
  have hr i := (mul_pos (h.pos i) (scale_pos v.p (c i).x)).le
  refine ⟨fun _ _ _ => rfl, fun _ => ⟨le_rfl,zero_le_one⟩,
    fun _ => g.fee₀,fun _ => le_rfl, fun _ => g.sticker _, fun i => ?_,fun i => ?_⟩
  · rw [Pi.zero_apply,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_left g.pays (hr i)
  · rw [mul_zero]
    exact mul_nonneg (hr i) h.error

theorem fair [Nonempty I] : P.Fair v c r l := by
  have hf := g.funded h
  let i : I := Classical.ofNonempty
  intro x
  refine Port.Offer.fair (u := (c i).tag)
    ⟨g.plan hf h.toFits h.rho, h.watt_unit (h.raw i) h.fits,hf.warm_book g.toSound,fun j => ?_⟩ h
  have empty : (a.book v c (fun _ => fee) 0 0).bonus j = 0 := by simp [Book.bonus,book]
  rcases g.rainy with hc | hw
  · exact .inl ⟨fun i k => hc (who_eq.mp (i.prop.trans k.prop.symm)),fun f => (f empty).elim⟩
  refine .inr ⟨empty,fun k => ?_,hw.covers _ (tray j.out_eq)⟩
  simp only [book,Leaf.rod]
  rw [g.face (a.E.refl k.out)]
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left hw.mild (mul_nonneg (h.pos _).le (scale_pos ..).le))
  ring

end Calm

def switch (c : I → Port.BillLeaf F ι W) (top : I) (s t : ℝ) (i : I) :=
  if (c i).x = (c top).x then s else t

namespace Storm

variable {d : ℕ} {top : I} {tau e : ℝ} (g : a.Storm P v c r A B fee d top tau e)
include g

lemma inv : (d:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast g.copies)

lemma ratio_sq : tau * (d:ℝ)⁻¹ ≤ 1 :=
  (mul_le_of_le_one_left (by positivity) g.ratio_one).trans g.inv

lemma cross (z : ℝ) (i : I) :
    a.bonus c (switch c top z 0) i = scale v.p (c i).x * (c top).amp * (tau*z) := by
  simp only [bonus, switch, apply_ite, mul_zero]
  rw [← sum_filter]
  calc
    _ = ∑ _j ∈ univ.filter (fun j => (c j).x = (c top).x),
      scale v.p (c i).x * a.ht * ((c top).amp * z) := by
        refine sum_congr rfl fun j hj => ?_
        have e := (mem_filter.mp hj).2
        rw [g.toward i j e,g.high j e]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,g.card,Nat.card_eq_fintype_card,Fintype.card_subtype]
      ring

lemma sticker {i j} (h : a.E.r i j) :
    switch c top fee (fee+1) i + r.rate + 3*r.ε ≤ (c j).fee := by
  rw [switch,g.x h]
  split
  · exact g.price j ‹_›
  · exact g.plus j ‹_›

variable (h : P.Safe v c r l)
include h

lemma warm (i : I) :
    a.bonus c (switch c top (d:ℝ)⁻¹ 0) i * e ≤ (c i).rod v.p * r.ε := by
  have hs := scale_pos v.p (c i).x
  have hr := h.pos i
  have ha := h.pos top
  have he := g.tolerance
  rw [g.cross,Leaf.rod]
  calc
    _ ≤ scale v.p (c i).x * (c top).amp * e := by
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) g.ratio_sq) he
    _ ≤ scale v.p (c i).x * (A * (c i).amp) * e := by gcongr; exact g.ratio i top
    _ ≤ _ := by
      rw [show _ * (A * _) * e = (c i).amp * scale v.p (c i).x * (A*e) by ring]
      gcongr; exact g.accuracy

lemma funded :
    a.Funded v c r (switch c top fee (fee+1))
      (switch c top (d:ℝ)⁻¹ 0) (switch c top 1 0) e := by
  have := g.fee₀
  refine ⟨?_,fun _ => ?_,fun _ => ?_,fun _ => ?_,g.sticker,fun i => ?_,g.warm h⟩
  · intro i j he; rw [switch,switch,g.x he]
  · unfold switch; split; exact ⟨by positivity,g.inv⟩; exact ⟨le_rfl,zero_le_one⟩
  · unfold switch; split <;> positivity
  · unfold switch; split <;> positivity
  rw [g.cross]
  refine (mul_le_mul_of_nonneg_left g.pays
    (show 0 ≤ (c i).rod v.p from (mul_pos (h.pos i) (scale_pos ..)).le)).trans ?_
  simp only [Leaf.rod,switch]
  split
  · rw [g.high i ‹_›]
    exact (by ring : _ = _).le
  · rw [mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_left (by gcongr;exact g.ratio_sq)
      ((mul_pos (h.pos _) (scale_pos ..)).le)

theorem fair : P.Fair v c r l := by
  obtain ⟨u,V,hv,hi,lo⟩ := g.cloud
  have hf := g.funded h
  intro x
  refine Port.Offer.fair
    ⟨g.plan hf h.toFits h.rho,hv.watt,hf.warm_book g.toSound,fun j => ?_⟩ h
  refine .inl ⟨fun i k => g.clean (who_eq.mp (i.prop.trans k.prop.symm)),fun _ i => ?_⟩
  simp only [book,switch,← g.x (here i.prop)]
  split
  · exact hv.high (h.raw _) (hi _ ‹_›)
  · exact hv.low (h.raw _) (lo _ ‹_›)

end Storm

end Cartogram
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
