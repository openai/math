module

public import OAI.NumberTheory.RankCircuits.Aero.Laurent

/-! # Spools: assets on Laurent signals -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

namespace Spool
open Chip

variable {S R L α β : Type} [Field L] {P : Market S L}

abbrev Rack (P : Market S L) (R α : Type) := Asset P (Wires R L α)

def plant : Ledger P α →+o Rack P R α := issue feed

@[gcongr] lemma plant_le_plant {x z : Ledger P α} (h : x ≤ z) :
    plant (R:=R) x ≤ plant z := plant.monotone' h

@[simp] lemma plant_coin (c : ℝ) : plant (P:=P) (R:=R) (α:=α) (coin c) = coin c := issue_coin ..

lemma plant_pre (f : β → α) (x : Ledger P α) :
    plant (R:=R) (pre f x) = issue (link f) (plant x) := by
  rw [plant,pre,issue_issue,plant,issue_issue]
  rfl

/-- Wound on a particular set of rows. -/
def Wound (s : Set R) (x : Rack P R α) :=
  ∃ D, x = mint P D ∧ ∀ u, Uses s (D.val u)

variable {s t : Set R} {x z : Rack P R α}

lemma Wound.add (h : Wound s x) (g : Wound s z) : Wound s (x+z) := by
  obtain ⟨D,rfl,h⟩ := h
  obtain ⟨E,rfl,g⟩ := g
  exact ⟨_,(mint_prod P D E).symm, fun u => (h u.1).mul (g u.2)⟩

lemma wound_plant (s : Set R) (x : Ledger P α) : Wound s (plant x) := by
  obtain ⟨D,rfl⟩ := mint_surj P x
  exact ⟨_,issue_mint ..,fun _ => uses_feed s _⟩

lemma wound_zero (s : Set R) : Wound s (0 : Rack P R α) := by simpa using wound_plant s (0 : Ledger P α)
lemma wound_coin (s : Set R) (c) : Wound s (coin c : Rack P R α) := by
  simpa using wound_plant s (coin c : Ledger P α)

section
variable [Finite α] [Finite β]

/-- Charge (constant-coefficient sum reader). -/
def play : Rack P R α →o EReal := charge echo

lemma play_mint (D : Device S (Wires R L α)) :
    play (mint P D) = P.worth (D.map echo) := charge_mint ..

@[gcongr] lemma play_mono (h : x ≤ z) : play x ≤ play z := play.monotone h

@[simp] lemma play_coin (x : Rack P R α) (c) : play (x + coin c) = play x + c := charge_coin ..

lemma play_pay {c : ℝ} (h : x ≤ z + coin c) : play x ≤ play z + c := by rw [← play_coin]; exact play_mono h

lemma play_plant (x : Ledger P α) : play (plant (R:=R) x) = cost x := by
  rw [plant,play,charge_issue,cost]
  congr 2
  exact LinearMap.ext echo_feed

lemma play_link (f : β ≃ α) (x : Rack P R α) : play (issue (link f) x) = play x := by
  rw [play,charge_issue,play]
  congr 2
  exact LinearMap.ext (echo_link f)

lemma play_prod {w : Rack P R β} (h : Wound s x) (g : Wound t w) (d : Disjoint s t) :
    play (issue (link Prod.fst) x + issue (link Prod.snd) w) = play x + play w := by
  obtain ⟨D,rfl,h⟩ := h
  obtain ⟨E,rfl,g⟩ := g
  rw [issue_mint,issue_mint,← mint_prod,play_mint,play_mint,play_mint,← P.prod]
  exact P.iso (.refl _) (fun _ _ _ h => h)
    (fun u => echo_prod (h u.1) (g u.2) d) (fun _ => rfl)

end

variable {W : Finset S → ℝ} {v : AbsoluteValue L ℝ} {p : Price W v}
  {a : Wires R L α}

lemma wound_port {u : Pair S} (h : Uses s a) : Wound s (port p u a) :=
  ⟨_,rfl,h.pow⟩

lemma wound_bank {F : Finset (Pair S)} (h : Uses s a) : Wound s (bank p F a) :=
  ⟨_,rfl,fun u => by rw [bundle_val_pow]; exact h.pow _⟩

variable (p) (u : Pair S) (F G : Finset (Pair S))

/-- Row split, not yet dummy-adjusted. -/
def packet (r : R) (a : Wires R L α) : Rack (sectorMarket p) R α :=
  bank p F (y r) + bank p G (a+y r) + port p ⟨u.site,-u.score⟩ (inv r)

lemma link_packet (f : β → α) (r : R) (a : Wires R L α) :
    issue (link f) (packet p u F G r a) = packet p u F G r (link f a) := by
  simp [packet,bank_sum,issue_port]

lemma wound_packet {r : R} (h : Uses s a) (g : r ∈ s) : Wound s (packet p u F G r a) :=
  ((wound_bank (uses_y g)).add (wound_bank (h.add (uses_y g)))).add (wound_port (uses_inv g))

/-- Opening a fresh packet amounts to consuming the row and reading the mask. -/
lemma play_packet [Finite α] {x : Rack (sectorMarket p) R α} (hx : Wound s x)
    (h : Uses s a) {r : R} (hr : r ∉ s) :
    play (x + packet p u F G r a) =
      play (x + mint (sectorMarket p) (mask u F G a)) := by
  obtain ⟨D,rfl,hx⟩ := hx
  unfold packet bank port
  rw [← mint_prod, ← mint_prod, ← mint_prod, ← mint_prod, play_mint, play_mint]
  refine (sectorMarket p).iso (.refl _) (fun _ _ _ h => h) ?_ ?_
  · rintro ⟨d,⟨f,g⟩,e⟩
    change echo (D.val d *
        ((bundle F (y r)).val f * (bundle G (a+y r)).val g * inv r ^ e)) =
      echo (D.val d * (mask u F G a).val ((f,g),e))
    rw [bundle_val_pow,bundle_val_pow,mask_val]
    exact echo_fresh (hx d) h hr ..
  · simp
