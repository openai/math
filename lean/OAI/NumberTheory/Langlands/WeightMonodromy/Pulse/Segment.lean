module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Burst
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Ball
public import OAI.NumberTheory.Langlands.WeightMonodromy.Meter

/-!
# Availability of a segment

A segment entails activation: meeting the deal's asks
in any lab guarantees output readings for a specified echo.

We require an available segment on any infinite allocation
to allow (independent) repetitions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open NumberField

abbrev Target (W : Web) (K : GField) := ∀ i, Echo (W.B i).geo (𝓞 K)

variable {W : Web} {K : GField}

def Burst.Hits (x : Burst W K) (g : Target W K) : Prop :=
  ∀ i m, x.deal.ask i m → m.Ear (g i) x.out

def Segment (g : Target W K) (H : ℝ) (a b : ℕ) (w cost : ℝ) : Prop :=
  ∀ s : Set ℕ, s.Infinite → ∃ x : Burst W K,
    x.Polar s H a b cost ∧ Fits x.out w ∧ x.Hits g

lemma Segment.weaken {g : Target W K} {H a b w w' c c'}
    (h : Segment g H a b w c) (hw : w ≤ w') (hc : c ≤ c') :
    Segment g H a b w' c' := by
  intro s hs
  obtain ⟨x,hx,w,hit⟩ := h s hs
  exact ⟨x,hx.weaken hc,w.mono hw,hit⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

/-!
# Quoted fee for a target marker

`Quote` offers a marker for any input of a prescribed log size,
at given purchase fee. Echo capacity in addition will appear
in the deal budget.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open MT NumberField

variable {K : GField} {W : Web}

def mark (g : Target W K) (x : Ω → 𝓞 K) (i) : Ctx (W.B i) :=
  fun m => m.Ear (g i) x

def CanBuy (W : Web) (C : ∀ i, Ctx (W.B i)) (t : ℝ) : Prop :=
  ∃ f ≤ t, W.buy C f

def Quote (g : Target W K) (w fee : ℝ) : Prop :=
  ∀ x : Ω → 𝓞 K, Uses Set.univ x → Fits x w →
    CanBuy W (mark g x) fee

namespace CanBuy

lemma weaken {C t u} (h : CanBuy W C t) (le : t ≤ u) : CanBuy W C u :=
  ⟨_,(Classical.choose_spec h).1.trans le,(Classical.choose_spec h).2⟩

lemma top [Market W] : CanBuy W ⊤ 0 := ⟨_,le_rfl,Market.top⟩

lemma add [Market W] {C D t u} (h : CanBuy W C t) (k : CanBuy W D u) :
    CanBuy W (C ⊓ D) (t+u) := by
  obtain ⟨_,h,h'⟩ := h
  obtain ⟨_,k,k'⟩ := k
  exact ⟨_,add_le_add h k,Market.add h' k'⟩

lemma sum [Market W] {ι : Type*} {I : Finset ι} {f : ι → ℝ}
    {C : ι → ∀ i, Ctx (W.B i)} (h : ∀ j ∈ I, CanBuy W (C j) (f j)) :
    CanBuy W (fun i m => ∀ j ∈ I, C j i m) (∑ j ∈ I, f j) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty,IsEmpty.forall_iff,implies_true,Finset.sum_empty]
    exact top
  | insert j I hj ih =>
    rw [Finset.sum_insert hj]
    simp only [Finset.forall_mem_insert] at h ⊢
    exact h.1.add (ih h.2)

end CanBuy

lemma Quote.weaken {g : Target W K} {w w' t t' : ℝ}
    (h : Quote g w t) (hw : w' ≤ w) (ht : t ≤ t') :
    Quote g w' t' :=
  fun x hx wx => (h x hx (wx.mono hw)).weaken ht

variable {n : ℕ}

/-- Small lifts of word residues. -/
def Reps (K : GField) (p : Nat.Primes) (n : ℕ) (v : ℝ) : Prop :=
  ∃ e, Function.RightInverse e (red K p n) ∧ Fits e v

lemma Reps.weaken {v w p} (h : Reps K p n v) (hle : v ≤ w) : Reps K p n w := by
  obtain ⟨e,he,f⟩ := h
  exact ⟨e,he,f.mono hle⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
