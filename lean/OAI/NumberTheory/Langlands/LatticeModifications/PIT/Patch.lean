module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Turf
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Stock
import OAI.NumberTheory.Langlands.UFrame.Saturation
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-! # Eligibility predicate and fresh trials -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Aglet Filter

variable {I : Type} {M : Machine I}

namespace Hedge
variable (H : Hedge M)

structure Red (x : Aglet I) (m : I → Marker) (A : I → Tokens) : Prop
    extends H.Ready x where
  after : ∀ᶠ i in H.st.U.f, (H.st.K i).Before (A i) (x.w i)
  mark : ∀ᶠ i in H.st.U.f, (m i).For H.st.F ∧ H.st.Gate (m i) ∧
    (H.st.K i).Marked (x.w i) (m i)

/-- Fresh supply within a patch of addresses. -/
structure Patch (P : Aglet I → Prop) where
  add {x y} : H.Ready x → H.Ready y → P x → P y → Free H.st.U x y → P (x+y)
  inflate : Inflating H.st.U H.st.K
  ad : I → Tokens → Prop
  fill {A} : H.Using A → ∀ w, H.st.F.supports w →
    ∃ x m, H.Red x m A ∧ x.width = w ∧
      (∀ᶠ i in H.st.U.f, ad i (x.w i) ∧ x.year i = w)
  const {x} : H.Ready x →
    (∀ᶠ i in H.st.U.f, ad i (x.w i) ∧ x.year i = x.width) → P x
  slack (w : ℕ → Qty) (N : I → ℕ) : Tendsto N H.st.U.f atTop →
    ∃ n : I → ℕ, Tendsto n H.st.U.f atTop ∧ (∀ᶠ i in H.st.U.f, n i ≤ N i) ∧
      ∀ x, H.Ready x → (∀ᶠ i in H.st.U.f, ad i (x.w i) ∧ x.year i = w (n i)) → P x


end Hedge

namespace Turnip.slow

variable {U : UFrame I} {P Q : (I → ℕ) → Prop}

theorem mono (h : slow U P) (f : ∀ n, P n → Q n) : slow U Q := by
  obtain ⟨N,t,k⟩ := h
  exact ⟨N,t,fun _ z l => f _ (k _ z l)⟩

theorem and (h : slow U P) (j : slow U Q) : slow U fun n => P n ∧ Q n := by
  obtain ⟨N,t,k⟩ := h
  obtain ⟨N',t',k'⟩ := j
  refine ⟨fun i => min (N i) (N' i), tendsto_atTop.mpr (fun b => ?_), fun n z l =>
    ⟨k _ z (l.mono fun _ w => le_trans w (min_le_left ..)),
     k' _ z (l.mono fun _ w => le_trans w (min_le_right ..))⟩⟩
  filter_upwards [tendsto_atTop.mp t b,tendsto_atTop.mp t' b] with i using le_min

theorem ci (h : slow U P) : U.CI := ⟨by obtain ⟨N,t,-⟩ := h; exact ⟨N,t⟩⟩

theorem often [U.CI] {R : ℕ → I → Prop} (h : ∀ n, ∀ᶠ i in U.f, R n i) :
    slow U fun n => ∀ᶠ i in U.f, R (n i) i := by
  obtain ⟨N,t,k⟩ := U.diagonal h
  exact ⟨N,t,fun _ _ z => (k.and z).mono fun _ w => w.1 _ w.2⟩

end Turnip.slow


namespace Hedge

open Turnip
open scoped Topology

variable {H : Hedge M} {P : Aglet I → Prop}

/-- Stock of trials; `diag` is a selectable address. -/
structure Trays (H : Hedge M) (P : Aglet I → Prop) (A : I → Tokens)
    (a : Qty) (X : ℕ → Aglet I) (m : ℕ → I → Marker) : Prop where
  red n : H.Red (X n) (m n) A
  white n : H.st.F.White (a+(X n).width)
  tendsto : Tendsto (fun n => (X n).width) atTop (𝓝 (-a))
  pick {q : (I → ℕ) → Prop} : slow H.st.U q →
    ∃ n, q n ∧
      let x := diag (-a) X n
      H.Ready x ∧ P x ∧ ∀ᶠ i in H.st.U.f, (H.st.K i).Before (A i) (x.w i)


theorem mist (F : Face) : ∃ x : ℕ → Qty, (∀ n, F.White (x n)) ∧ Tendsto x atTop (𝓝 0) := by
  obtain ⟨u,-,p,t⟩ := exists_seq_strictAnti_tendsto (0 : ℚ)
  refine ⟨fun n c => if c ∈ F then u n else 0, fun n => ⟨fun _ h => ite_eq_right h,?_,?_⟩,?_⟩
  · intro c
    exact ite_nonneg (p n).le le_rfl
  · intro r hr
    obtain ⟨⟨r,k⟩,w,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨k, by simpa only [ite_eq_left w] using p n⟩
  · apply tendsto_pi_nhds.mpr
    intro c
    by_cases h : c ∈ F
    · simp only [ite_eq_left h]
      exact t
    · simp only [ite_eq_right h]
      exact tendsto_const_nhds

theorem Patch.trays (p : H.Patch P) {A} (h : H.Using A) {a} (w : H.st.F.supports a) :
    ∃ X m, H.Trays P A a X m := by
  obtain ⟨z,wz,tz⟩ := mist H.st.F
  let b n := -a + z n
  have s n : H.st.F.supports (b n) := w.neg.add (wz n).supports
  have t : Tendsto b atTop (𝓝 (-a)) :=
    (add_zero (-a)) ▸ (tendsto_const_nhds (x := -a)).add tz
  choose X m red e ok using fun n => p.fill h _ (s n)
  refine ⟨X,m,red,fun n => ?_,?_,?_⟩
  · rw [e]
    simpa only [b, ← add_assoc, add_neg_cancel, zero_add] using (wz n)
  · simpa only [e] using t
  intro q r
  have := r.ci
  obtain ⟨C,u,l⟩ := p.inflate.usage_cover (fun n => (red n).usage)
  obtain ⟨N,tN,k⟩ := r.and ((slow.often ok).and
    ((slow.often l).and (slow.often fun n => (red n).after)))
  obtain ⟨n,tn,ln,okn⟩ := p.slack b N tN
  obtain ⟨qq,ev,sub,aft⟩ := k n tn ln
  let x := diag (-a) X n
  have hr : H.Ready x := by
    refine ⟨Usage.mono u sub, w.neg, ?_, ?_, ?_⟩
    · filter_upwards [ev] with i e
      change H.st.F.supports ((X (n i)).year i)
      exact e.2.symm ▸ s (n i)
    · filter_upwards [ev] with i e
      change -a ≤ (X (n i)).year i
      rw [e.2]
      exact le_add_of_nonneg_right (wz _).nonneg
    · exact (t.comp tn).congr' (ev.mono fun _ e => e.2.symm)
  exact ⟨n,qq,hr,okn x hr ev,aft⟩

theorem Patch.plant (p : H.Patch P) {A} (h : H.Using A) {a} (w : H.st.F.supports a) :
    ∃ y, H.Ready y ∧ y.width = a ∧ P y ∧
      (∀ᶠ i in H.st.U.f, (H.st.K i).Before (A i) (y.w i)) := by
  obtain ⟨y,_,r,rfl,t⟩ := p.fill h a w
  exact ⟨y,r.toReady,rfl,p.const r.toReady t,r.after⟩

end Hedge

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
