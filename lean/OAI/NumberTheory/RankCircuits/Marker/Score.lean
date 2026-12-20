module
public import OAI.NumberTheory.RankCircuits.Marker.Live
public import OAI.NumberTheory.RankCircuits.Marker.Dilation
import Mathlib.Logic.Equiv.Fintype

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq
open Matrix

abbrev ScoreVec := Marker ⟶ᵢ ℝˢ

/-- Active count. -/
@[internal] def voice (x : ScoreVec) : ℝˢ :=
  ★((Nat.card {i // x i ≠ 0} : ℝ))

@[internal] def Apart (x y : ScoreVec) : Prop :=
  ∀ i, x i = 0 ∨ y i = 0

@[internal] def noteCap : ℝˢ := hlog (Q 100)

@[scoped trop_trigger noteCap] theorem noteCap_size :
    1 ≺ noteCap ∧ 1 ≺ₐ[noteCap] U ∧ 0 ≤ noteCap := by
  unfold noteCap; trop

/-- Admissible diagonal drive for SYNC at a given nonzero-count budget. -/
@[internal] def ScoreOK (k : ℕˢ) (a : ℝˢ) (x : ScoreVec) : Prop :=
  voice x ≤ a ∧ htotal x = 0 ∧ (∀ i, i ∉ pool k → x i = 0) ∧ (∀ i, |x i| ≤ noteCap)

/-- Main sparse budget. -/
@[internal, trop_unfold] def scoreBudget : ℝˢ := Q 475

@[simp] theorem voice_zero : voice 0 = 0 := by standardize; simp
@[scoped trop_trigger voice] theorem voice_nonneg (x : ScoreVec) : 0 ≤ voice x := by
  standardize; positivity

@[simp] theorem voice_neg (x : ScoreVec) : voice (-x) = voice x := by standardize; simp

theorem voice_add (x y : ScoreVec) : voice (x+y) ≤ voice x + voice y := by
  standardize
  norm_cast
  rw [← Nat.card_sum]
  classical
  let f : {i // (x+y) i ≠ 0} → {i // x i ≠ 0} ⊕ {i // y i ≠ 0} :=
    fun ⟨i,h⟩ => if e : x i = 0 then .inr ⟨i,by simpa [e] using h⟩ else .inl ⟨i,e⟩
  refine Nat.card_le_card_of_injective f ?_
  rintro ⟨i,_⟩ ⟨j,_⟩
  dsimp [f]; split <;> split <;> simp

theorem voice_sub (x y : ScoreVec) : voice (x-y) ≤ voice x + voice y := by
  simpa [sub_eq_add_neg] using voice_add x (-y)

theorem score_zero (k : ℕˢ) {a : ℝˢ} (ha : 0 ≤ a) : ScoreOK k a 0 := by
  simp [ScoreOK,ha,noteCap_size.2.2]

variable {k : ℕˢ} {a b c : ℝˢ} {x y : ScoreVec}

theorem ScoreOK.mono (h : ScoreOK k a x) (le : a ≤ b) : ScoreOK k b x :=
  ⟨h.1.trans le,h.2⟩

theorem Apart.symm (h : Apart x y) : Apart y x := fun i => (h i).symm
theorem Apart.neg (h : Apart x y) : Apart x (-y) := fun i => by simpa using h i

theorem ScoreOK.neg (h : ScoreOK k a x) : ScoreOK k a (-x) := by
  simpa [ScoreOK] using h

theorem ScoreOK.add (hx : ScoreOK k a x) (hy : ScoreOK k b y) (d : Apart x y)
    (le : voice x + voice y ≤ c) : ScoreOK k c (x+y) := by
  refine ⟨(voice_add ..).trans le, by rw [htotal_add,hx.2.1,hy.2.1,add_zero],
    fun i hi => by simp [hx.2.2.1 i hi,hy.2.2.1 i hi],fun i => ?_⟩
  rcases d i with e | e
  · simpa [e] using hy.2.2.2 i
  · simpa [e] using hx.2.2.2 i

theorem ScoreOK.sub (hx : ScoreOK k a x) (hy : ScoreOK k b y) (d : Apart x y)
    (le : voice x + voice y ≤ c) : ScoreOK k c (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg d.neg (by simpa using le)

theorem ScoreOK.dil_off (hx : ScoreOK k a x) : FixedOff (pool k) (dil x) :=
  NSA.dil_off _ _ hx.2.2.1

private theorem pitch {t : ℝˢ} (h : |t| ≤ noteCap) :
    0 ≤ hexp (t / 2) ∧ hexp (t / 2) ≤ Q 100 := by
  have p : 0 < Q 100 := by trop
  have le : t/2 ≤ hlog (Q 100) := by unfold noteCap at h; linarith [abs_nonneg t,le_abs_self t]
  standardize with p le
  exact ⟨(Real.exp_pos _).le, (Real.exp_le_exp_of_le le).trans_eq (Real.exp_log p)⟩

theorem ScoreOK.exp (h : ScoreOK k a x) (i : Marker) :
    0 ≤ hexp (x i / 2) ∧ hexp (x i / 2) ≤ Q 100 := pitch (h.2.2.2 i)

theorem ScoreOK.dil_mild (h : ScoreOK k a x) : Mild gS (dil x) := by
  have hc : (hcard Marker : ℝˢ) = m := by
    rw [← markerCount_cast]; standardize; rw [Nat.card_fin]
  have f (z : ScoreVec) (hz : ScoreOK k a z) : gS.Mod (hfrob (hm (dil z))) := by
    refine hfrob_mod (by trop) (by trop) fun i j => ?_
    rw [dil_entry]; split <;> trop [hz.exp i]
  exact ⟨f x h, by rw [← dil_neg]; exact f _ h.neg⟩

theorem ScoreOK.dil_det (h : ScoreOK k a x) : hdet (hm (dil x)) = 1 := by
  rw [NSA.dil_det,h.2.1,zero_div]
  standardize; exact Real.exp_zero

@[internal] def reshuffle (r : HPerm Marker) (x : ScoreVec) : ScoreVec :=
  ★(x ∘ r.symm)

@[simp] theorem reshuffle_apply (r : HPerm Marker) (x : ScoreVec) (i : Marker) :
    reshuffle r x i = x (r⁻¹ i) := by standardize; rfl

theorem reshuffle_eq (r : HPerm Marker) (x : ScoreVec) :
    reshuffle r x = hmvec (hm (reorder r)) x :=
  arr_ext fun i => by rw [reshuffle_apply,reorder_apply]

@[simp] theorem voice_reshuffle (r : HPerm Marker) (x : ScoreVec) :
    voice (reshuffle r x) = voice x := by
  standardize
  exact congrArg _ (Nat.card_congr (r.symm.subtypeEquiv (fun _ => Iff.rfl)))

theorem ScoreOK.reshuffle (h : ScoreOK k a x) (r : HPerm Marker)
    (off : ∀ i, i ∉ pool k → r i = i) : ScoreOK k a (reshuffle r x) := by
  refine ⟨(voice_reshuffle ..).trans_le h.1, by rw [reshuffle_eq,reorder_total,h.2.1],
    fun i hi => ?_, fun i => by rw [reshuffle_apply]; exact h.2.2.2 _⟩
  rw [reshuffle_apply,← off i hi,HPerm.inv_apply_self]
  exact h.2.2.1 i hi

private theorem displace {I : Type*} [Finite I] (p : I → Prop) (x y : I → ℝ)
    (hy : ∀ i, ¬p i → y i = 0)
    (room : Nat.card {i // x i ≠ 0} + Nat.card {i // y i ≠ 0} ≤ Nat.card (Subtype p)) :
    ∃ r : I ≃ I, (∀ i, ¬p i → r i = i) ∧ (∀ i, x i = 0 ∨ y (r.symm i) = 0) := by
  classical
  let z (i : Subtype p) := x i ≠ 0
  have le : Nat.card {i // z i} ≤ Nat.card {i // x i ≠ 0} :=
    Nat.card_le_card_of_injective (fun i => ⟨i.val,i.prop⟩)
      fun _ _ h => by
        have h' := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext h')
  have c : Nat.card {i // y i ≠ 0} ≤ Nat.card {i // ¬z i} := by
    rw [← Nat.card_congr (Equiv.sumCompl z),Nat.card_sum] at room
    omega
  let := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at c
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le c
  let f (i : {i // y i ≠ 0}) : Subtype p :=
    ⟨i.val, by by_contra h; exact i.prop (hy i h)⟩
  have fi : Function.Injective f := by
    intro i j h
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  obtain ⟨s,hs⟩ := Equiv.Perm.exists_extending_pair f (Subtype.val ∘ e) fi
    (Subtype.val_injective.comp e.injective)
  let r := s.extendDomain (Equiv.refl (Subtype p))
  refine ⟨r, fun _ hi => s.extendDomain_apply_not_subtype _ hi, ?_⟩
  suffices a : ∀ i, x (r i) = 0 ∨ y i = 0 from fun i => by simpa using a (r.symm i)
  intro i
  by_cases h : y i = 0
  · exact Or.inr h
  left
  have g : r i = ((e ⟨i,h⟩).val : I) := by
    have g := s.extendDomain_apply_image (Equiv.refl (Subtype p)) (f ⟨i,h⟩)
    rw [hs] at g; exact g
  rw [g]
  exact not_not.mp (e ⟨i,h⟩).prop

theorem exists_apart_reshuffle (x : ScoreVec) (hk : RetireOK k) (hy : ScoreOK k a y)
    (room : voice x + voice y ≤ m/2) :
    ∃ r : HPerm Marker, (∀ i, i ∉ pool k → r i = i) ∧ Apart x (reshuffle r y) := by
  have vol := room.trans hk.plenty
  have off := hy.2.2.1
  standardize with off vol
  exact displace _ x y off (by exact_mod_cast vol)

end OAI.NumberTheory.RankCircuits.Igneous
