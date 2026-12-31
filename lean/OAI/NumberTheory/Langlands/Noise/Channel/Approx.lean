module

public import OAI.NumberTheory.Langlands.Snap
public import OAI.NumberTheory.Langlands.Noise.Channel.Roll

/-!
# Simultaneous rational approximation of channels and couplings
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise.Channel

open FinLaw Filter Topology

variable {α β γ δ : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
  [Finite γ] [Nonempty γ] [Finite δ] [Nonempty δ]

lemma tendsto_iff {ι : Type*} {l : Filter ι} {f : ι → Channel α β} {C : Channel α β} :
    Tendsto f l (𝓝 C) ↔ ∀ x, Tendsto (fun i => f i x) l (𝓝 (C x)) := by
  have h : IsInducing (kernel (α := α) (β := β)) := ⟨rfl⟩
  exact h.tendsto_nhds_iff.trans tendsto_pi_nhds

lemma tendsto_relabel {ι : Type*} {l : Filter ι} {f : ι → Channel α β} {C : Channel α β}
    (hf : Tendsto f l (𝓝 C)) (e : α ≃ γ) (g : β ≃ δ) :
    Tendsto (fun i => (f i).relabel e g) l (𝓝 (C.relabel e g)) :=
  tendsto_iff.mpr fun x => FinLaw.tendsto_map (tendsto_iff.mp hf (e.symm x)) g

lemma tendsto_prod {ι : Type*} {l : Filter ι} {f : ι → Channel α β} {C : Channel α β}
    (hf : Tendsto f l (𝓝 C)) {g : ι → Channel γ δ} {D : Channel γ δ}
    (hg : Tendsto g l (𝓝 D)) :
    Tendsto (fun i => (f i).prod (g i)) l (𝓝 (C.prod D)) :=
  tendsto_iff.mpr fun x => FinLaw.tendsto_prod (tendsto_iff.mp hf x.1) (tendsto_iff.mp hg x.2)

lemma tendsto_tv {ι : Type*} {l : Filter ι} {f g : ι → Channel α β} {C D : Channel α β}
    (hf : Tendsto f l (𝓝 C)) (hg : Tendsto g l (𝓝 D)) :
    Tendsto (fun i => (f i).tv (g i)) l (𝓝 (C.tv D)) :=
  tendsto_expect tendsto_const_nhds
    (fun x => (tendsto_iff.mp hf x).dist (tendsto_iff.mp hg x))

open Snap

open scoped Classical in
/-- Rational approximation. -/
def snap (C : Channel α β) (n : ℕ) : Channel α β :=
  if h : (unif α).bind (fun x => law n (C x)) = unif β then ⟨_,h⟩ else blank

lemma snap_spec (C : Channel α β) :
    ∀ᶠ n in atTop, ∀ x, C.snap n x = law n (C x) := by
  filter_upwards [bind_law isRat_unif C] with n h
  rw [C.balance, law_fixed n isRat_unif] at h
  rw [snap, dite_eq_left h]
  exact fun _ => rfl

lemma snap_rat (C : Channel α β) (n) : (C.snap n).IsRat := by
  unfold snap
  split
  · exact fun _ => law_rat _ _
  · exact isRat_blank

lemma snap_fixed {C : Channel α β} (hc : C.IsRat) (n) : C.snap n = C := by
  have h := fun x => law_fixed n (hc x)
  have hm : (unif α).bind (fun x => law n (C x)) = unif β := by
    rw [funext h, C.balance]
  rw [snap, dite_eq_left hm]
  exact ext h

lemma snap_tendsto (C : Channel α β) : Tendsto C.snap atTop (𝓝 C) :=
  tendsto_iff.mpr fun x => (law_tendsto (C x)).congr' <| C.snap_spec.mono fun _ h => (h x).symm

lemma snap_coupling {C : Channel α β} {D : Channel α γ} (c : Coupling C D) :
    ∀ᶠ n in atTop, ∃ d : Coupling (C.snap n) (D.snap n),
      (∀ x, (d.kernel x).IsRat) ∧ d.out = law n c.out := by
  have h : ∀ᶠ n in atTop, ∀ x,
      (law n (c.kernel x)).map Prod.fst = C.snap n x ∧
      (law n (c.kernel x)).map Prod.snd = D.snap n x := by
    refine eventually_all.mpr fun x => ?_
    filter_upwards [C.snap_spec, D.snap_spec, law_map (c.kernel x) Prod.fst,
      law_map (c.kernel x) Prod.snd] with n hc hd hf hs
    rw [hf, hs, hc, hd, c.fst, c.snd]
    exact ⟨rfl,rfl⟩
  filter_upwards [h, bind_law isRat_unif c.kernel] with n hn hb
  exact ⟨⟨_, fun x => (hn x).1, fun x => (hn x).2⟩, fun _ => law_rat _ _, hb⟩

end OAI.NumberTheory.Langlands.Noise.Channel
