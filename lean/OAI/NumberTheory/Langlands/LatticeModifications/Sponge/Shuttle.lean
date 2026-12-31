module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Jacquard
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Weave
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Place
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Pair production by placing both halves of a final marker
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply Cuisine Tide Emission Stereo Filter
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {I : Type} {L : Theme I} {e : Years K L}
variable {U : UFrame I} {p : e.Buttons} {d : ℕ → ℕ} {t : Twin} {m : L.Records}

variable {F : Face} {S T : Finset ℕ} {x y : Qty}

lemma slot_marker_for {n : Marker} (h : n.For F) (S) :
    (n.onSlots S).For (F.onSlots S) := by
  refine ⟨?_, h.2.1, ?_⟩
  · rw [Face.slots_onSlots, ← h.1]
    rfl
  rw [Marker.word_onSlots]
  constructor
  · intro a ha
    obtain ⟨ha,s⟩ := Tokens.mem_onSlots.mp ha
    rw [Face.slots_onSlots]
    exact Finset.mem_inter.mpr ⟨h.2.2.1 a ha, s⟩
  · intro a ha k l t
    obtain ⟨ha,s⟩ := Tokens.mem_onSlots.mp ha
    exact Face.mem_onSlots.mpr ⟨h.2.2.2 a ha k l t, s⟩

lemma slot_placeable {n} (h : Placeable (m.station U F) n) (S) :
    Placeable (m.station U (F.onSlots S)) (Slots.markers n S) := by
  have sub (i) : (Slots.markers n S i).word ⊆ (n i).word := by
    rw [Slots.markers, Marker.word_onSlots]
    exact fun _ ha => (Tokens.mem_onSlots.mp ha).1
  constructor
  · exact h.valid.mono fun i e => ⟨slot_marker_for e.1 S, (sub i).trans e.2⟩
  · exact h.spare.mono (.of_forall sub)
  · exact h.gate.mono fun _ e ne =>
      e (ne.mono (Face.onSlots_subset F S))

lemma buoy_sharp {n} (h : Primed U p d F m) (g : Placeable (m.station U F) n)
    (k : (m.station U F).Adjusted) (hx : F.White x) {a : ℝ} (ha : 0 < a) :
    ∃ (X : Buoy I K) (u : I → Qty), (∀ᶠ i in U.f, u i = x) ∧
      Swell (e.machine m) (m.station U F) x (X.batch (e.harbor U F m)) u n a := by
  obtain ⟨B,lit,width,-⟩ := g.place k hx Buffered.empty (.of_forall fun i token h => by simp at h)
  let c := (m.station U F).unit n
  have : ∀ᶠ i in U.f, ∃ w, (e i).rank w * c i = a := by
    filter_upwards [h.wide] with i gen
    have hc : 0 < c i := Scale.unit_pos _ _
    obtain ⟨X,hX⟩ := (e i).bench.has_rank _ (div_nonneg ha.le hc.le)
    obtain ⟨w,eq⟩ := gen X
    refine ⟨w, ?_⟩
    rw [eq, hX, div_mul_cancel₀ _ hc.ne']
  obtain ⟨w,eq⟩ := U.eventually_exists.mp this
  refine ⟨⟨⟨B,n,x⟩, w⟩, _, width, ?_⟩
  let v : ∀ i, (e.machine m).N i := fun i => (e i).wires (w i)
  exact stickSwell v rfl lit
    (tendsto_const_nhds.congr' (eq.mono fun _ h => h.symm))

theorem shuttle (h : Tide.Ready U p d t m) (o : Orientation t S T)
    (k : (m.station U t.face).Adjusted)
    (l : (m.station U (t.face.onSlots S)).Adjusted)
    (r : (m.station U (t.face.onSlots T)).Adjusted)
    (hx : (t.face.onSlots S).White x) (hy : (t.face.onSlots T).White y) :
    Duets (e.harbor U t.face m) S T x y := by
  intro a b ha hb
  obtain ⟨n,-,g⟩ := Placeable.exists_final k.stock
  obtain ⟨X,u,eu,sx⟩ := buoy_sharp (o.primed h) (slot_placeable g S) l hx ha
  obtain ⟨Y,v,ev,sy⟩ := buoy_sharp (o.flip.primed h) (slot_placeable g T) r hy hb
  refine ⟨X, Y, ⟨_, _, eu, (onSlots_restart U m rfl).symm.swell sx⟩,
    ⟨_, _, ev, (onSlots_restart U m rfl).symm.swell sy⟩, ?_⟩
  have both := (weave h o rfl rfl (g.valid.mono fun i e => e.1.1) sx sy).2
  refine ⟨u+v, n, ?_, both⟩
  exact (eu.and ev).mono fun _ e => congrArg₂ (· + ·) e.1 e.2

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
