module

public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Contest
public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Oven
public import OAI.NumberTheory.Langlands.SemiRotor
import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Star
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Pegged

/-!
# Heating the false emits

Steam provides bounds for singular legacy tests. By dominance,
they apply to the base arrow even with packed rows.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Strings

open Mirror Dust Palet Supply Vacuum Kiln Filter
open scoped Ac

section

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable {G : Palet N C} {X Y Z : N} {x y : Spigot Y}

lemma plug_loss_le (h : G.Beats x y) (f : Mor (X ⊗ₒ Y) Z) :
    G.counter.loss (plug x.val f) ≤ G.counter.loss (plug y.val f) := by
  have l := h.le ⊤ f ⊥
  rw [fee, fee, G.wr_top, G.wr_top, G.wr_bot, G.wr_bot] at l
  simp only [Cost.loss, G.isRank.tensor, h.rank, h.rank']
  exact sub_le_sub le_rfl (div_le_div_of_nonneg_right l G.pos.le)

variable {α : Type} [DecidableEq α] {r : ℕ+} {m : Mill N α}
variable {j F : Finset α} {H : Finset (Finset α)}

lemma Ready.more {ρ : N → ℝ} (h : Ready r ρ (m.duo {j} j)) (v : m.Valid F)
    (s : H ⊆ F.powerset) (t : j ∈ H) : Ready r ρ (m.duo H j) := by
  have c : CatWords {j} (H.erase j) H :=
    ⟨by simp, by rw [Finset.singleton_union, Finset.insert_erase t]⟩
  exact h.reach (v.rotor.strong.mul_iso c s).iso (v.rotor.carries c s (by simp))

variable [BoardKit]

lemma Ready.solo_beats (h : Ready r G.rank (m.duo {j} j)) (wins : RotorWins G)
    (v : m.Valid F) (l : m.Light G.rank F) (s : H ⊆ F.powerset) (t : j ∈ H)
    {w : Spigot (m.b.v j)} (hw : G.rank w.carrier = 1) :
    G.Beats (m.solo H j false) w :=
  (h.more v s t).false_beats wins (l _ s) hw

lemma Ready.emit_le (h : Ready r G.rank (m.duo {j} j)) (wins : RotorWins G)
    (v : m.Valid F) (l : m.Light G.rank F) (s : H ⊆ F.powerset) (t : j ∈ H)
    {m' : Mill N α} {H'} (e : m.b = m'.b) (h' : G.rank (m'.car H') = 1)
    (A B : Finset α) (k : Bool) :
    G.counter.loss (m.emit A B H j false) ≤ G.counter.loss (m'.emit A B H' j k) := by
  obtain ⟨_,p⟩ := m'
  cases e
  exact plug_loss_le (h.solo_beats wins v l s t (w := (Mill.mk m.b p).solo H' j k) h')
    (m.b.mul A j B)

end

variable [SemiRotorKit.{0,0}]

lemma wins {A : Gear} (b : A.On) : RotorWins A.c := by
  intro Y v w h d
  exact (Gadget.rotor_star b.toReady h).beats w
    ⟨d, w.carrier, d, (tLUnit _).symm, by rw [A.c.wr_top]; exact le_top⟩

variable [BoardKit] {I : Type} {U : UFrame I} {S : Shelf} {D : Dial} {r : I → RateCard}
variable {A : I → Gear} {μ : ∀ i, Mill (A i).N Badge} {v : Volume}

lemma prelude_emit (steam : Steam U S D r A μ v)
    (light : ∀ᶠ i in U.f, (μ i).Light (A i).c.rank S.inventory)
    {s X j} (x : S.Unary s X) (y : S.Unary s j)
    (lag : S.Lags j X) (d : Disjoint X j) (δ) (d₀ : 0 < δ) :
    ∀ᶠ i in U.f, ∀ m, Solid (A i) (μ i).b S m →
      ∀ k, Ready k (A i).c.rank (m.duo {j} j) →
        ∀ H, H ⊆ S.inventory.powerset → j ∈ H →
          (A i).c.counter.loss (m.emit X (X ∪ j) H j false) ≤ (r i).unit X * δ := by
  filter_upwards [steam.emit x y lag d δ d₀, light] with i e l m b k h H t tj
  have sub : ({j} : Finset Badges) ⊆ S.inventory.powerset :=
    Finset.singleton_subset_iff.mpr (t tj)
  rw [zero_add, div_le_iff₀' ((r i).unit_pos X)] at e
  exact (h.emit_le (wins b.onGear) b.valid b.light t tj b.book (l _ sub) _ _ false).trans e

end OAI.NumberTheory.Langlands.LatticeModifications.Strings
