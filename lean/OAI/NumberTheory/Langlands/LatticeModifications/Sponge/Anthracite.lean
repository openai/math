module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Kiln
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Sample
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Strand
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.OverSample

/-! Building exemplars with coal on shadow rows. Use singleton batches
and exact widths. Choose batteries with exact size every year, so even
row masses stay fixed. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply Cuisine Tide Emission Filter
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {I : Type} {L : Theme I} {e : Years K L}
variable {U : UFrame I} {m : L.Records}
variable {J : Type} {W : UFrame J} {N : J → Type} {V : ∀ j, UFrame (N j)}
variable (π : (W.bind V).Reindex U)

open Spin Iris Stamen
variable {F : Face} {S : Finset ℕ} {x : Qty}
variable {m₀ : I → Marker} {A : I → Tokens}

private lemma row_strand (h : Strand ((m.station U F).onSlots S) x A m₀) :
    ∀ᶠ j in W.f, Strand ((rowStation π F m j).onSlots S) x
      (fun k => A (slice π j k)) (fun k => m₀ (slice π j k)) := by
  obtain ⟨f,hf,b⟩ := h.spare
  filter_upwards [approaches_rows π h.white h.width,
    slice_eventually π h.allowed.valid, slice_eventually π h.allowed.fits,
    slice_eventually π h.marked, slice_eventually π h.gate, slice_eventually π b,
    slice_eventually π h.plain, slice_eventually π h.regular, slice_eventually π h.width]
    with j ap v fits marked gate buff plain reg width
  exact ⟨⟨⟨h.white, ap, ⟨v,fits⟩, marked, gate, f,hf,buff⟩, plain⟩, reg,width⟩

variable (e) in
lemma row_coal {a : ℝ}
    (stock : WellStocked U m.kit (F.onSlots S)) (hx : (F.onSlots S).White x)
    (fin : Final ((m.station U F).onSlots S) m₀) (ha : 0 ≤ a) :
    ∃ Z, Swell (e.machine m) ((m.station U F).onSlots S) x Z (fun _ => x) m₀ a ∧
      ∀ᶠ j in W.f, Coal (rowMachine π e m j) ((rowStation π F m j).onSlots S)
        (fun k => m₀ (slice π j k)) x a (rowBatch π e m Z j) := by
  obtain ⟨A,h⟩ := strand stock hx fin
  let s := (m.station U F).onSlots S
  have r i : ∃ E, s.unit m₀ i * ((e.machine m).bench i).rank E = a := by
    have p : 0 < s.unit m₀ i := (s.s i).unit_pos _
    obtain ⟨E,r⟩ := ((e.machine m).bench i).has_rank (a / s.unit m₀ i) (div_nonneg ha p.le)
    exact ⟨E, by rw [r, mul_div_cancel₀ _ p.ne']⟩
  choose E r using r
  refine ⟨post A E, h.swell _ (tendsto_const_nhds.congr (fun i => (r i).symm)), ?_⟩
  filter_upwards [row_strand π h] with j k
  have u := k.swell (M := rowMachine π e m j) (a := a) (fun l => E (slice π j l))
    (tendsto_const_nhds.congr (fun l => (r (slice π j l)).symm))
  refine ⟨⟨_, k.toAmber, ⟨fun l => ⟨(), ?_, rfl⟩⟩⟩, _, u⟩
  intro
  exact (Subsingleton.elim (α := Unit) _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
