module

public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Records.Rate
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Geo
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Augment

import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.BridgeCases
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Place
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Wired

/-!
# Exchange rates in a ready era

On these appointments the volume rate across an expansion or shift
is determined by the same record currencies as used for tray
transitions. In particular, for shifts we can compute the rate
even if we only have the record ratio hypothesis at the *canonical*
marker. To do so, place a test there through the old years, and
follow with controlled wire counts. This is useful when issuing
a tuned claim by loan and tracking what it costs.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open Supply PIT Emission Filter
open scoped Ac Topology

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J} {m : S.Records} {F G : Face} {r : ℝ}

variable {K : Ac.{0}} [Tensor K] {x : Years K S}

lemma buoy_mass {t : Buoy I K} (h : Afloat (x.harbor U F m) t r) :
    Tendsto (fun i => (x i).rank (t.aux i) * (m.scale i).unit (t.mark i)) U.f (𝓝 r) := by
  refine h.mass.congr' (Eventually.of_forall fun i => ?_)
  change (∑ _ : Unit, (x i).rank (t.aux i)) * (m.scale i).unit (t.mark i) = _
  rw [Fintype.sum_unique]

variable {p : x.Buttons} {s : ℕ → ℕ} {q : PIT.Qty}

variable [Serre.Available.{0}]

section
variable {n : S.Records}

omit [Serre.Available] in
lemma augments_rise (h : Theme.Records.Augment U F m G n r) : Rise U F m G n :=
  ⟨h.face, h.slots, h.enlarges⟩

lemma Geo.rate_augment (X : Geo (x.harbor U F m)) (Y : Geo (x.harbor U G n))
    (hx : Primed U p s F m) (hy : Primed U p s G n)
    (h : Theme.Records.Augment U F m G n r) (w : F.White q) :
    X.rate Y q = 1 / r := by
  obtain ⟨b⟩ := bridge_rise hx hy (augments_rise h)
  obtain ⟨_, u⟩ := X.stores
  obtain ⟨t, rfl, _, v, atx⟩ := u q w 1 one_pos
  have aty : Afloat (x.harbor U G n) t (X.rate Y t.fare) := by
    simpa only [one_mul] using! b.float X Y atx
  have lt : t.toSticker.Focal (m.station U F) := v.focal
  have ok : ∀ᶠ i in U.f, (t.mark i).For F ∧ (t.mark i).word ⊆ (m.kit i).tokens := by
    filter_upwards [lt.forMark, lt.allowed.valid, lt.marked] with i f g u
    exact ⟨f, u.1.subset.trans g⟩
  rw [eq_div_iff h.pos.ne']
  refine tendsto_nhds_unique ((buoy_mass aty).mul (h.rate t.mark ok)) ?_
  refine (buoy_mass atx).congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [mul_assoc, mul_div_cancel₀ _ ((n.scale i).unit_pos (t.mark i)).ne']

end

variable {y : Years K T} {b : U.Branch V} {c : Calendar x b y}
  {n : T.Records} {p' : y.Buttons}

lemma Geo.rate_match (X : Geo (x.harbor U F m)) (Y : Geo (y.harbor V F n))
    (a : (m.station U F).Adjusted)
    (hx : Primed U p s F m) (hy : Primed V p' s F n)
    (st : c.Stable) (e : c.Match m n) (h : m.Rate b.reindex n F r)
    (w : F.White q) :
    X.rate Y q = 1 / r := by
  obtain ⟨_, h₁⟩ := hx.age
  obtain ⟨_, h₂⟩ := hy.age
  obtain ⟨bw, left, right⟩ :=
    e.wired st h h₁.scenery h₁.decks h₂.scenery h₂.decks
  have place : Placeable (m.station U F) (m.mark F) :=
    .of_final h₁.decks.finalMarker (h₁.decks.growing.eventually (eventually_ge_atTop 5) |>.mono fun _ hi _ => hi)
  obtain ⟨bag, li, _⟩ := place.place a w Buffered.empty (Eventually.of_forall fun _ => Kit.empty_before _ _)
  let t : Buoy I K := ⟨⟨bag, m.mark F, q⟩, bw⟩
  have mass : Afloat (x.harbor U F m) t 1 := by
    let z : ∀ i, (x.machine m).N i := fun i => (x i).wires (bw i)
    exact stickSwell z X.cal.pad li
      (left.tends.congr' (Eventually.of_forall fun _ => mul_comm ..))
  obtain ⟨bridge⟩ := bridge_lens hx hy e (plugged hx hy e)
  have mass' : Afloat (y.harbor V F n) (t.reindex b.base) (X.rate Y q) := by
    simpa only [one_mul] using! bridge.float X Y mass
  refine tendsto_nhds_unique (buoy_mass mass') ?_
  refine right.tends.congr' ?_
  filter_upwards [e.mark F] with j mark
  change (n.scale j).unit (n.mark F j) * (y j).rank (bw (b.base j)) =
    (y j).rank (bw (b.base j)) * (n.scale j).unit (m.mark F (b.base j))
  rw [mark, mul_comm]

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
