module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Task.Priced
import OAI.NumberTheory.Langlands.Jordan.Subdivision

/-!
# A headwind of tiny tasks

First choose identity neighborhood, then a positive-measure Jordan subset,
then a sufficiently small aperture.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open ArithmeticShtukas Mountain Filter _root_.Topology _root_.MeasureTheory

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F) (q : ℚ)

def headwind : Filter (Mountain.Task (Worth.Mask S)) where
  sets := {D | ∃ V ∈ 𝓝 (1 : Offset S.n F), ∀ Ω : Worth.Mask S, (Ω : Set _) ⊆ V →
    0 < Worth.mass Ω Ω → ∀ᶠ a in 𝓝[>] 0, (⟨a,q,Ω⟩ : Mountain.Task (Worth.Mask S)) ∈ D}
  univ_sets := ⟨_,univ_mem, fun _ _ _ => .of_forall fun _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨V,h,g⟩ e
    exact ⟨V,h,fun Ω s p => (g Ω s p).mono fun _ => @e _⟩
  inter_sets := by
    rintro _ _ ⟨V,h,g⟩ ⟨U,k,w⟩
    exact ⟨_,inter_mem h k,fun Ω s p =>
      (g Ω (s.trans Set.inter_subset_left) p).and
        (w Ω (s.trans Set.inter_subset_right) p)⟩

lemma tends_headwind : Tendsto (fun τ => τ.a) (S.headwind q) (𝓝[>] 0) :=
  fun _ h => ⟨_,univ_mem,fun _ _ _ => h⟩

lemma headwind_label : ∀ᶠ τ in S.headwind q, τ.label = q :=
  ⟨_, univ_mem, fun _ _ _ => .of_forall fun _ => rfl⟩

lemma headwind_sold {V : Set (Offset S.n F)} (hv : V ∈ 𝓝 1) :
    ∀ᶠ τ in S.headwind q, τ.Sold S V :=
  ⟨V,hv,fun _ s p => mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun _ h => ⟨⟨h,p⟩,s⟩⟩

lemma headwind_priced : ∀ᶠ τ in S.headwind q, τ.Priced S :=
  (S.headwind_sold q univ_mem).mono fun _ h => h.1

instance : (S.headwind q).NeBot := by
  constructor
  intro e
  have bad : ∀ᶠ _ in S.headwind q, False := by rw [e]; exact eventually_bot
  obtain ⟨V,h,g⟩ := bad
  obtain ⟨Ω,o,m,s⟩ := Jordan.exists_open (Offset.Haar S.n F S.b) h
  have pos : 0 < Worth.mass Ω Ω := by
    rw [Worth.mass, inf_idem, Measure.real_def]
    exact ENNReal.toReal_pos (o.measure_pos _ ⟨_,m⟩).ne'
      (ne_of_lt (lt_of_le_of_lt (measure_mono subset_closure)
        Ω.isJordan.compact.measure_lt_top))
  obtain ⟨_,bad⟩ := (g Ω (subset_closure.trans s) pos).exists
  exact bad

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
