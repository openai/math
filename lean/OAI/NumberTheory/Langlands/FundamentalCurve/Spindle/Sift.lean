module

public import OAI.NumberTheory.Langlands.SplitBasic
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.RankedDegree

/-!
# Sifting to stable cuts
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
namespace Sift

variable {C : Ac} [Abel C] {Y : C} {ι : Type*}
variable (g : Split Y ι)

def Probes (Q : Sb Y → Prop) : Prop :=
  (∀ s, Q (g.part s)) ∧
  ∀ {x y}, Q x → Q y → Q (x ⊓ y) ∧ Q (x ⊔ y)

def step (s : Set ι) (x : Sb Y) :=
  (x ⊓ g.part s) ⊔ ((x ⊔ g.part s) ⊓ g.part sᶜ)

lemma monotone (s) : Monotone (step g s) :=
  fun _ _ h => sup_le_sup (inf_le_inf_right _ h) (inf_le_inf_right _ (sup_le_sup h le_rfl))

lemma probes {Q} (h : Probes g Q) (s) {x} (hx : Q x) : Q (step g s x) :=
  (h.2 (h.2 hx (h.1 s)).1 (h.2 (h.2 hx (h.1 s)).2 (h.1 _)).1).2

lemma sends (t) : Probes g (fun x => (g.proj t).Sends x x) :=
  ⟨fun s => g.stable_part s t, fun {x y} hx hy =>
    ⟨fun _ e => ⟨hx e.1,hy e.2⟩,
     show x ⊔ y ≤ (g.proj t).pull (x ⊔ y) from
       sup_le ((show x ≤ (g.proj t).pull x from hx).trans ((g.proj t).pull_mono le_sup_left))
              ((show y ≤ (g.proj t).pull y from hy).trans ((g.proj t).pull_mono le_sup_right))⟩⟩

lemma now (s x) : (g.proj s).Sends (step g s x) (step g s x) := by
  unfold step
  refine ((sends g s).2 ?_ ?_).2
  · intro a ha; rw [g.proj_of_mem ha.2]; exact ha
  · intro a ha; rw [(g.proj_eq_zero).mpr ha.2]; simp

lemma fix {x} (hx : g.Stable x) (s) : step g s x = x := by
  rw [step,hx.part_sup (g.stable_part _), (g.compl_part s).inf_eq_bot,
    sup_bot_eq,hx.part_add_compl]

variable (s : Set ι) (x : Sb Y)

lemma sep : (x ⊓ g.part s) ⊓ ((x ⊔ g.part s) ⊓ g.part sᶜ) = ⊥ :=
  le_bot_iff.mp ((inf_le_inf inf_le_right inf_le_right).trans (g.compl_part s).inf_eq_bot.le)

lemma cover : (x ⊔ g.part s) ⊔ g.part sᶜ = ⊤ := by
  rw [sup_assoc,(g.compl_part s).sup_eq_top,sup_top_eq]

variable [Measured C]

lemma size : rk (step g s x) = rk x := by
  have a := rk_sup_add_rk_inf x (g.part s)
  have b := rk_sup_add_rk_inf (x ⊔ g.part s) (g.part sᶜ)
  have u := rk_sup_add_rk_inf (g.part s) (g.part sᶜ)
  have v := rk_sup_add_rk_inf (x ⊓ g.part s) ((x ⊔ g.part s) ⊓ g.part sᶜ)
  rw [cover] at b
  rw [(g.compl_part s).inf_eq_bot,(g.compl_part s).sup_eq_top] at u
  rw [sep] at v
  unfold step
  linarith

lemma increase (D : Degree (Sb Y)) (h : ∀ s, D (g.part s) = 0) : D x ≤ D (step g s x) := by
  have a := D.supermod x (g.part s)
  have b := D.supermod (x ⊔ g.part s) (g.part sᶜ)
  have v := D.supermod (x ⊓ g.part s) ((x ⊔ g.part s) ⊓ g.part sᶜ)
  have t : D ⊤ = 0 := by simpa using h Set.univ
  rw [cover,t,h,add_zero,zero_add] at b
  rw [sep,D.bot,add_zero] at v
  rw [h,add_zero,add_comm] at a
  exact a.trans ((add_le_add le_rfl b).trans v)

structure Rule (f : Sb Y → Sb Y) : Prop where
  mono : Monotone f
  fixed {x : Sb Y} : g.Stable x → f x = x
  probes {Q} : Probes g Q → ∀ {x}, Q x → Q (f x)
  size (x : Sb Y) : rk (f x) = rk x
  price (D : Degree (Sb Y)) : (∀ s, D (g.part s) = 0) → ∀ x, D x ≤ D (f x)

lemma sort [Finite ι] : ∃ f, Rule g f ∧ ∀ x, g.Stable (f x) := by
  classical
  have aux (A : Finset (Set ι)) : ∃ f, Rule g f ∧
      ∀ s ∈ A, ∀ x, (g.proj s).Sends (f x) (f x) := by
    induction A using Finset.induction_on with
    | empty =>
      exact ⟨id,⟨monotone_id,fun _ => rfl,fun {_} _ {_} h => h,
        fun _ => rfl,fun _ _ _ => le_rfl⟩,by simp⟩
    | insert s A _ ih =>
      obtain ⟨f,r,h⟩ := ih
      refine ⟨fun x => step g s (f x),⟨(monotone g s).comp r.mono,
        fun hx => by rw [r.fixed hx,fix g hx],
        fun {_} q {_} hx => probes g q s (r.probes q hx),
        fun x => by rw [size,r.size],
        fun D h x => (r.price D h x).trans (increase g s _ D h)⟩, ?_⟩
      intro t ht x
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact now ..
      · exact probes g (sends g t) _ (h _ ht x)
  let := Fintype.ofFinite (Set ι)
  obtain ⟨f,r,h⟩ := aux Finset.univ
  exact ⟨f,r,fun x s => h s (by simp) x⟩

end Sift

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
