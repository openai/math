module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Rep
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Store.Emit
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.RepBasic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {A Y : Type} [Fintype A] {C : Ac} [Abel C] [Measured C]
  {P : Slabs C A} {s : Site A Y} {g : ∀ H, Grain Y (P.slab H)}

namespace Store

variable (L : Store P s g)
  (X : ℝ → Band Y → Win C) (e : ∀ w J H, Mor (X w J) (P.slab H))
  (r : ∀ w J, 0 ≤ w → s.Fits J → Rep s g w J (X w J) (e w J))

include L r

private theorem sending (w J u K) :
    ∃ f : Mor (X w J) (X u K), 0 ≤ w → w ≤ u → J ≤ K → s.Fits K →
      ∀ ⦃H⦄, 0 ≤ H → f ≫ₐ e u K H = e w J H := by
  by_cases ok : 0 ≤ w ∧ w ≤ u ∧ J ≤ K ∧ s.Fits K
  · obtain ⟨hw, hu, le, hK⟩ := ok
    have src := r _ _ hw (hK.down le)
    have tgt := r _ _ (hw.trans hu) hK
    obtain ⟨f, eq⟩ := tgt.factor (e w J) (fun hH a b => (src.range hH a b).le.trans
      ((L.grain hH).mono hw hu le hK a b)) src.pad
    exact ⟨f, fun _ _ _ _ => eq⟩
  · exact ⟨0, fun a b c d => (ok ⟨a,b,c,d⟩).elim⟩

private theorem motion (x : Option A → ℝ) (w J) :
    ∃ f : Mor (X w J) (X w J), ∀ ⦃H K⦄, Increment H K x → 0 ≤ w → s.Fits J →
      f ≫ₐ e w J K = e w J H ≫ₐ P.shrink H K x := by
  by_cases ok : 0 ≤ x ∧ 0 ≤ w ∧ s.Fits J
  swap
  · exact ⟨0, fun _ _ a b c => (ok ⟨a.nonneg,b,c⟩).elim⟩
  obtain ⟨hx, hw, hJ⟩ := ok
  have rz := r _ _ hw hJ
  refine Exists.imp ?_ (rz.factor (fun H => e w J (H+width x) ≫ₐ P.shrink _ H x) ?_ ?_)
  · intro f eq H K inc _ _
    rw [inc.eq]; exact eq inc.small
  · intro H hH a b
    have i := Increment.target hx hH
    rw [Mor.seg_seq, Mor.range_seq, rz.range i.big]
    exact (L.step i).push hw hJ a b
  · intro H K hK le
    have i := Increment.target hx (hK.trans le)
    have j := Increment.target hx hK
    have le' := add_le_add_left le (width x)
    rw [← rz.pad j.big le', Mor.seq_assoc, Mor.seq_assoc]
    unfold Slabs.pad
    rw [L.trans i (.pad hK le), L.trans (.pad j.big le') j, add_sub_add_right_eq_sub,
      add_comm x]

omit r in
theorem exists_core [Finite Y] [Nonempty Y] : ∃ Q, Core s g Q := by
  choose X e r using L.emitter
  choose send eq using L.sending X e r
  choose T te using L.motion X e r
  exact ⟨⟨X, fun H w J => e w J H, send, T⟩, L, fun hw hJ => r _ _ hw hJ,
    fun hw hu le hK hH => eq _ _ _ _ hw hu le hK hH, fun hx => te _ _ _ hx⟩

end Store
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
