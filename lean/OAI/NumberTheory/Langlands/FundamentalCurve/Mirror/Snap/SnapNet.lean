module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Snap

/-! Saturating finite surface sweeps by horizontal and vertical forcing. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
namespace Snap

open Spindle
open scoped Ac

variable {C : Ac.{0}} [Abel C] {X : C} {σ α β I J : Type} {S : Snap σ X}

def Forces (S : Snap σ X) (b : I → σ) (s : σ) :=
  ∀ {K : Type} [Fintype K] {e : K → σ} {w}, S.vote e w →
    ∀ (r : I → K), (∀ i, e (r i) = b i) → (∀ i, w (r i) = 0) →
      ∀ k, e k = s → w k = 0

variable [Fintype I] [Fintype J]

lemma forces (h : S.Valid) {T : Snap α X} {b : I → α}
    (hr : ∀ {J : Type} [Fintype J] (e : J → α), T.Reads b e)
    {f : α → σ} (hf : ∀ {J : Type} [Fintype J] {e : J → α} {w},
      S.vote (f ∘ e) w → T.vote e w) (s : α) :
    S.Forces (fun i => f (b i)) (f s) := by
  intro K _ e w hw r he hz k hk
  let d := Sum.elim r (fun _ : Unit => k)
  let t := Sum.elim b (fun _ : Unit => s)
  have ht : e ∘ d = f ∘ t := funext (by rintro (i|_); exact he i; exact hk)
  exact congrFun (hr t Sum.inl rfl (w ∘ d) (hf (ht ▸ h hw d)) (funext hz)) (.inr ())


variable [Measured C]


variable {Λ : Type} [Fintype Λ] {Y : Λ → C}

lemma spend {f g : Λ → ℝ} (h : ∀ l, f l ≤ g l) (hs : ∑ l, g l ≤ ∑ l, f l) (l) :
    f l = g l :=
  (h l).antisymm (le_of_not_gt fun k => (Finset.sum_lt_sum (s:=Finset.univ) (fun i _ => h i)
    ⟨l,Finset.mem_univ _,k⟩).not_ge hs)

def Growing (U : ∀ l, Snap σ (Y l)) :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {e : I → σ} {f : J → σ},
    Set.range e ⊆ Set.range f →
    ∑ l, rk ((U l).cut e) ≤ ∑ l, rk ((U l).cut f)

variable {U : ∀ l, Snap σ (Y l)}

lemma Growing.tight (g : Growing U) (h : ∀ l, (U l).Valid) {e : I → σ} {f : J → σ}
    (he : Set.range e ⊆ Set.range f) (hr : ∀ l, (U l).Reads e f) (l) :
    rk ((U l).cut e) ≤ rk ((U l).cut f) :=
  (spend (fun l => (hr l).rk_le (h l) he) (g he) l).ge

lemma net (h : ∀ l, (U l).Valid) (g : Growing U)
    {m : α → β → σ} (onto : ∀ s, ∃ a b, s = m a b)
    {a : I → α} {b : J → β}
    (ha : ∀ l x y, (U l).Forces (fun i => m (a i) y) (m x y))
    (hb : ∀ l x y, (U l).Forces (fun j => m x (b j)) (m x y))
    (l) :
    (U l).Chart (fun ij : I × J => m (a ij.1) (b ij.2)) := by
  let c := fun ij : I × J => m (a ij.1) (b ij.2)
  have read {K : Type} [Fintype K] (e : K → σ) (l) : (U l).Reads c e := by
    intro r0 hr0
    choose x y he using fun k => onto (e k)
    let f : K × Option J → σ := fun z => m (x z.1) (z.2.elim (y z.1) b)
    have big l : (U l).Reads c f := by
      intro r hr w hw hz
      funext z
      refine hb l _ _ hw (fun j => (z.1,some j)) (fun _ => rfl) (fun j => ?_) z rfl
      exact ha l (x z.1) (b j) hw (fun i => r (i,j)) (fun i => (congrFun hr (i,j)).symm)
        (fun _ => congrFun hz _) _ rfl
    refine Reads.shrink (h l) (big l) (fun k => (k,none)) (funext he) (g.tight h ?_ ?_ l) r0 hr0
    · rintro _ ⟨k,rfl⟩; exact ⟨(k,none),(he k).symm⟩
    · exact fun l _ d _ hw hz => big l _ (hr0.trans (d ▸ Function.comp_assoc ..)) _ hw
        (funext (fun i => congrFun hz (r0 i)))
  exact ⟨fun e => read e l,fun e he => g.tight h he (read e) l⟩

end Snap

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
