module
public import OAI.NumberTheory.RankCircuits.Ukulele.Decay
public import OAI.NumberTheory.RankCircuits.Ukulele.Detach

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Uke Igneous NSA Growth HX ScaleSeq
set_option synthInstance.maxSize 4096
variable (z : Archive)

private theorem unlock {a b : (z.main.X hiSlot).End} (h : IsUnit (a*b)) :
    IsUnit a := by
  rw [Hom.isUnit_iff] at *
  refine Hom.Surjective.bijective (fun i x => ?_) le_rfl
  obtain ⟨y,g⟩ := h.2 x
  exact ⟨_,(Hom.mul_apply a b y).symm.trans g⟩

/-- Roomier than the budget required of Ukulele. -/
@[trop_unfold] def Long (x : ℝˢ) := x ≺ₐ[heightS.v] radixCopies

private theorem dg_small (E : EC.Env) : heightS.Mod (field E).dg := by
  rw [show (field E).dg = (hcard (field E).arch : ℝˢ) by
    standardize; simp [Arch,NumberField.Embeddings.card,Nat.card_eq_fintype_card]]
  trop [arch_card E]

/-- Short fret covers norm bound. -/
private theorem timing (x : ℝˢ) (p : 0 ≤ x) (h : Long x) :
    ∃ t : ℕˢ, z.k.dg * x ≤ t * hlog z.scope.radix ∧
      (t : ℝˢ) ≺ₐ[z.main.G.v] radixCopies := by
  have n : 0 ≤ z.k.dg * x := by trop
  obtain ⟨t,u,v⟩ : ∃ t : ℕˢ, z.k.dg * x ≤ t ∧ (t : ℝˢ) ≤ z.k.dg * x + 1 := by
    standardize with n; exact ⟨_,Nat.le_ceil _, (Nat.ceil_lt_add_one n).le⟩
  exact ⟨t,u.trans (le_mul_of_one_le_right (n.trans u) (by trop [z.scope.log_bounds])),
    by trop [dg_small z.E]⟩

theorem home_nn (x : z.k.K) : 0 ≤ NF.home x := by standardize; exact house_nonneg _

private theorem chord_plus {x y : z.k.K} (a : NF.Whole x) (b : NF.Whole y) :
    z.chords.root (x+y) = z.chords.root x + z.chords.root y := by
  unfold Sound.root
  rw [← z.chords.add (Sound.ok a) (Sound.ok b)]
  exact congrArg z.chords.play (by standardize; rw [add_smul])

private theorem whole_times {x y : z.k.K} (a : NF.Whole x) (b : NF.Whole y) :
    NF.Whole (x*y) := by standardize with a b; exact a.mul b

/-- Unit by factoring short fret modulo silent one. -/
theorem whole_unit (x : z.k.K) (a : NF.Whole x) (ne : x ≠ 0) (b : Long (NF.home x)) :
    IsUnit (z.chords.root x) := by
  obtain ⟨t,r,h⟩ := z.timing _ (z.home_nn x) b
  obtain ⟨y,w,i,j,e⟩ : ∃ y w, NF.Whole y ∧ NF.Whole w ∧
      z.fret t = x*y + z.fret radixCopies * w := by
    standardize with a ne r
    exact clicks a ne ⟨_,rfl⟩ _ r
  have f := z.fret_unit t h
  have q := z.fret_whole radixCopies
  rw [e,z.chord_plus (z.whole_times a i) (z.whole_times q j),
    z.chords.root_mul a i,z.chords.root_mul q j,z.fret_silent,zero_mul,add_zero] at f
  exact z.unlock f

/-- Integral Active matrices of full rank within reach give units,
by determinant. -/
theorem chords_unit {A : ActiveMat z.E} (a : NF.OK A) (h : NF.Full A)
    (b : Long (NF.ht A)) : IsUnit (z.chords.play A) := by
  obtain ⟨x,B,n,w,u,i,e⟩ : ∃ (x : z.k.K) (B : ActiveMat z.E), x ≠ 0 ∧ NF.Whole x ∧
      NF.home x ≤ hcard (Active z.E) * ((hcard (Active z.E) : ℝˢ) + NF.ht A) ∧
      NF.OK B ∧ A*B = NF.scalar _ x := by
    have g : HFinite (Active z.E) := inferInstance
    standardize with g a h
    exact @detach _ _ _ _ (_) (_) _ a h
  refine z.unlock (b := z.chords.play B) ?_
  rw [← z.chords.mul a i,e]
  exact z.whole_unit x w n (by trop only [b,u,z.home_nn x,active_card z.E])

end OAI.NumberTheory.RankCircuits.Archive
