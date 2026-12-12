module

public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Cost
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Small

/-!
# Prescribed layout controls

Layout families for pairing. `BoundedLayout` asks for small cloud radius (according
to calibration budget), boundedly many occupied sites. It doesn't include any
realization in the cloud cell.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing

open Filter Presentation Calibration Tensor

abbrev LayoutFamily (X : Rack) := ∀ n b, Layout ℝ (X n b)

structure BoundedLayout (p : Plan) (X : Rack) (ℓ : LayoutFamily X) : Prop where
  rad : p.Budget (fun n b => (Gen.pulse (ℓ n b)).portLayout.rad)
  count : p.Bounded (fun n b => (Gen.pulse (ℓ n b)).portLayout.sites.card)

variable {p : Plan} {X Y : Rack}

private lemma sites_atom (y : ℝ) (A : Type) [Fintype A] [Nonempty A] :
    (PortLayout.atom y A).sites.card ≤ 2 := by
  calc
    _ ≤ ({0, y} : Finset ℝ).card := Finset.card_le_card (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ((PortLayout.mem_sites ..).mp hz).imp_right (fun h => Layout.supp_atom y A h))
    _ ≤ 2 := Finset.card_le_two

lemma BoundedLayout.atom (a : ℕ → ℕ → ℝ) (ha : p.Budget (fun n b => |a n b|)) :
    BoundedLayout p X (fun n b => .atom (a n b) _) where
  rad := ha.mono (.of_forall fun _ => .of_forall fun _ => PortLayout.rad_atom_le ..)
  count := ⟨2, .of_forall fun n => .of_forall fun b => by
    dsimp only
    exact_mod_cast sites_atom (a n b) (X n b)⟩

private lemma sites_prod (m n : PortLayout) :
    (m.prod n).sites.card ≤ m.sites.card + n.sites.card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le m.sites n.sites)
  intro z hz
  rcases (PortLayout.mem_sites ..).mp hz with rfl | hz
  · simp
  rw [Finset.mem_union, PortLayout.mem_sites, PortLayout.mem_sites]
  exact (Layout.supp_prod _ _ hz).imp Or.inr Or.inr

lemma BoundedLayout.prod {ℓ : LayoutFamily X} {t : LayoutFamily Y} (h : BoundedLayout p X ℓ) (k : BoundedLayout p Y t) :
    BoundedLayout p (X.prod Y) (fun n b => (ℓ n b).prod (t n b)) where
  rad := (h.rad.add k.rad).mono (.of_forall fun n => .of_forall fun b =>
    (PortLayout.rad_prod_le (Gen.pulse (ℓ n b)).portLayout (Gen.pulse (t n b)).portLayout).trans
      (max_le (le_add_of_nonneg_right (PortLayout.rad_nonneg _)) (le_add_of_nonneg_left (PortLayout.rad_nonneg _))))
  count := (h.count.add k.count).mono (.of_forall fun n => .of_forall fun b => by
    exact_mod_cast sites_prod (Gen.pulse (ℓ n b)).portLayout (Gen.pulse (t n b)).portLayout)

lemma BoundedLayout.comap {ℓ : LayoutFamily X} (h : BoundedLayout p X ℓ) (e : ∀ n b, Y n b ≃ X n b) :
    BoundedLayout p Y (fun n b => (ℓ n b).comap (e n b)) := by
  have eq (n b : ℕ) : (Gen.pulse ((ℓ n b).comap (e n b))).portLayout.sites =
      (Gen.pulse (ℓ n b)).portLayout.sites := by
    ext z
    simp only [PortLayout.mem_sites, Gen.pulse, Layout.supp_comap]
  constructor
  · exact h.rad.mono (.of_forall fun n => .of_forall fun b => by
      rw [PortLayout.rad_le_iff, eq, ← PortLayout.rad_le_iff])
  · exact h.count.mono (.of_forall fun n => .of_forall fun b => by rw [eq])
