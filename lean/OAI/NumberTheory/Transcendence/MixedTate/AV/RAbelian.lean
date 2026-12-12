module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.RNegative

/-! An abelian variety as a pure 1-motive. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.AGp

open Groups AlgebraicGeometry Matrix

variable {A : AGp (Sp qbar)} {n m : Type}

namespace Frame

variable (f : A.Frame n)

@[implicit_reducible] def one : f.av.motive.Frame n where
  E := f.av.motive.ofVecExt f.E
  univ := (OneMotive.ofVecExt_universal _).mpr f.univ
  B := f.av.motive.bettiLattice.trans f.mark.rat.symm
  D := f.D

lemma latticeQ_one : f.one.latticeQ = f.mark.rat := by
  change (f.av.motive.bettiLattice.trans _).symm.trans _ = _
  ext v
  simp

variable [Fintype n]

lemma W_one : f.one.W = f.W := by
  funext w
  rcases lt_or_ge w (-1) with hw|hw
  · have h : f.one.W (-2) = ⊥ := by
      rw [f.one.W_neg_two]
      apply bot_unique
      rw [Submodule.span_le]
      rintro _ ⟨x,⟨hx,hp⟩,rfl⟩
      change (CategoryTheory.CategoryStruct.id A).d qbarPt _ = 0 at hp
      simp at hp
      rw [show x = 0 from Lambda.ext hp hx, map_zero]
      exact Submodule.zero_mem _
    rw [W, ite_eq_right (not_le.mpr hw)]
    exact bot_unique ((f.one.W_mono (show w ≤ -2 by omega)).trans h.le)
  · rw [W, ite_eq_left hw]
    exact top_unique (f.one.W_neg_one_eq_top.ge.trans (f.one.W_mono hw))

variable [DecidableEq n]

lemma period_one : f.one.period = f.mark.period := by
  have b := IsBaseChange.pi _ (fun _ : n => IsBaseChange.linearMap ℚ ℂ)
  refine LinearMap.ext (fun x => ?_)
  induction x using b.inductionOn with
  | smul => simp [*]
  | add => simp [*]
  | tmul v =>
    change f.one.period (fun i => (v i : ℂ)) = f.mark.period (fun i => (v i : ℂ))
    rw [Mark.period_rat, ← OneMotive.Frame.latticeQ_val, latticeQ_one]

lemma F_one : f.one.F = f.F := by
  unfold F OneMotive.Frame.F
  rw [period_one]

lemma change_one (e : A.Frame m) : f.one.change e.one = f.change e := by
  have h : f.one.B.symm.trans e.one.B = f.mark.rat.trans e.mark.rat.symm := by
    ext v
    simp [one]
  rw [OneMotive.Frame.change, h]
  rfl

variable [ExpTheory]

lemma model_one_iff {X : HSys n} : f.one.Model X ↔ f.Model X := by
  constructor
  · intro h
    exact ⟨by rw [h.action, W_one, F_one], fun v => by rw [← period_one]; exact h.proj v, h.memQ⟩
  · intro h
    exact f.one.model_of_mem (by rw [h.action, W_one, F_one])
      (fun v => by rw [period_one]; exact h.proj v) h.mem

variable {f} in
lemma Model.one {X : HSys n} (h : f.Model X) : f.one.Model X :=
  f.model_one_iff.mpr h

end Frame

variable [ExpTheory] [Fintype n] [DecidableEq n]

lemma Realizes.one {X : HSys n} (h : A.Realizes X) : h.av.motive.Realizes X :=
  h.choose_spec.one.realizes

variable [DeligneForOne]

lemma Frame.Model.t_formula {f : A.Frame n} {X : HSys n}
    (h : f.Model X) (t : HT) :
    (X.T t).val =
      (((t.1 : ℂ)⁻¹ + (t.2 : ℂ)⁻¹) / 2) • 1 +
      (((t.1 : ℂ)⁻¹ - (t.2 : ℂ)⁻¹) / (2 * Complex.I)) • f.mark.J.map Complex.ofReal := by
  let b := f.one.mhs
  have w : b.W (-1) = ⊤ := f.one.W_neg_one_eq_top
  have wb : b.W (-1-1) = ⊥ := by
    change f.one.W (-1-1) = _
    rw [f.W_one]
    norm_num [Frame.W]
  have ft : b.F (-1) = ⊤ := by
    change f.one.F (-1) = _
    simp [OneMotive.Frame.F]
  have hf (x : n → ℂ) (hx : x ∈ b.F 0) :
      (f.mark.J.map Complex.ofReal) *ᵥ x = (-Complex.I) • x := by
    apply f.mark.period_eq_zero_iff.mp
    rw [← f.period_one]
    exact f.one.mem_F_zero.mp hx
  have hg (x : n → ℂ) (hx : x ∈ conjSub (b.F 0)) :
      (f.mark.J.map Complex.ofReal) *ᵥ x = Complex.I • x := by
    have e := congrArg star (hf (star x) hx)
    rw [star_mulVec, show (f.mark.J.map Complex.ofReal)ᴴ = (f.mark.J.map Complex.ofReal)ᵀ
      by ext; simp, vecMul_transpose] at e
    simpa [star_smul] using e
  rw [h.one.action]
  change (b.action t).val = _
  refine mulVec_injective (funext fun v => ?_)
  have hs := b.opposed.spanning (-1) 0 0 (by decide)
  rw [wb, w, top_inf_eq, top_inf_eq, bot_sup_eq] at hs
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (hs (Submodule.mem_top (x := v)))
  rw [mulVec_add, mulVec_add]
  congr 1
  · have hx' : x ∈ b.piece (0,-1) :=
      ⟨⟨by simp [w],hx⟩, Submodule.mem_sup_left ⟨by simp [w], by simp [ft]⟩⟩
    rw [mem_hodgeSpace.mp (DeligneForOne.action b _ hx') t,
      add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hf x hx, smul_smul, ← add_smul]
    congr 1
    simp only [hodgeChar_apply, zpow_zero, zpow_neg, zpow_one]
    field_simp
    ring
  · have hy' : y ∈ b.piece (-1,0) :=
      ⟨⟨by simp [w],by simp [ft]⟩, Submodule.mem_sup_left ⟨by simp [w],hy⟩⟩
    rw [mem_hodgeSpace.mp (DeligneForOne.action b _ hy') t,
      add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hg y hy, smul_smul, ← add_smul]
    congr 1
    simp only [hodgeChar_apply, zpow_zero, zpow_neg, zpow_one]
    field_simp
    ring

end OAI.NumberTheory.Transcendence.AGp
