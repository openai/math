module

public import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Nest
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.FareChit
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Race

/-!
# Nesting of the microscopic zooms disclosed at ordinary testing epochs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Calla

open Supply Filter

variable {I : Type} {U : UFrame I}

lemma Compare.symm {s t : I → ℕ} (h : Compare U s t) : Compare U t s :=
  h.elim (fun e => Or.inl e.symm) (fun g => Or.inr (or_comm.mp g))

variable {d : Deck U} {a b : Card U} (v : d.Valid)
include v

private lemma early (ha : a ∈ d) (hb : b ∈ d) (le : a ≤ b) :
    ∀ᶠ i in U.f, Compare (d.epoch.inn i) a.tempo.regime.seq b.tempo.regime.seq := by
  rcases le.1.2 with e | h
  · rw [e]; exact .of_forall fun _ => Or.inl rfl
  have fr := (v.tempo _ ha).regime.frozen.mono h.1
  have big := (v.tempo _ hb).regime.fresh
  filter_upwards [UFrame.Epoch.refine (v.epoch_le hb),
      d.epoch.eventually_iff.mp fr,d.epoch.eventually_iff.mp big] with i r g k
  refine Or.inr (Or.inl fun f => (r _).mpr ?_)
  filter_upwards [g,k] with j eq fresh
  filter_upwards [eq, fresh.eventually (eventually_gt_atTop (f (a.tempo.regime.seq j)))] with j' e gt
  rw [e]; exact gt

private lemma nested (ha : a ∈ d) (hb : b ∈ d) :
    ∀ᶠ i in U.f, Compare (d.epoch.inn i) a.tempo.regime.seq b.tempo.regime.seq :=
  (v.chain _ ha _ hb).elim (early v ha hb)
    (fun le => (early v hb ha le).mono fun _ => Compare.symm)

lemma disclosed :
    ∀ᶠ i in U.f, ∀ w : Badges, w ⊆ (d.tray i).badges →
      Nest (d.epoch.inn i) w (fun j b => (d.tray j).zoom b.lane) := by
  filter_upwards [(eventually_all_finset d).mpr (fun _ => v.zoom_fresh),
      (eventually_all_finset d).mpr (fun _ ha => (eventually_all_finset d).mpr fun _ =>
        nested v ha)] with i big cmp
  intro w hw
  have lane (b) (hb : b ∈ w) :
      ∃ a ∈ d, (fun j => (d.tray j).zoom b.lane) = a.tempo.regime.seq := by
    obtain ⟨a,h,e⟩ := Deck.tray_lane.mp (Tray.of_badge (hw hb)).1
    exact ⟨a,h,funext fun j => by rw [← e,v.zoom j h]⟩
  refine ⟨fun b hb => (Tray.of_badge (hw hb)).2,?_,?_,?_⟩
  · intro a b e i; rw [e]
  · intro b hb
    obtain ⟨a,h,e⟩ := lane b hb
    exact e.symm ▸ big a h
  · intro c hc g hg
    obtain ⟨a,ha,e⟩ := lane c hc
    obtain ⟨b,hb,e'⟩ := lane g hg
    rw [e,e']
    exact cmp a ha b hb

omit v in
lemma core_pay (A : Tokens) : Core A.pay := by
  intro b hb
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hb
  exact ⟨_,_,_,_,_,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Calla
