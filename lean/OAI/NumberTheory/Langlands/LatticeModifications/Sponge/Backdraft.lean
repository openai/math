module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Awash
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Kiln
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Sample
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Burn
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.BankSample
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Anthracite
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Joined

/-! A stationary PG estimate from coalfires on sampling rows. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply Cuisine Tide Emission Stereo Filter Iris Stamen

variable {K : Ac.{0}} [Tensor K] {I : Type} {L : Theme I} {e : Years K L}
variable {U : UFrame I} {m : L.Records} {p : e.Buttons} {d : ℕ → ℕ}
variable {J : Type} {W : UFrame J} {N : J → Type} {V : ∀ j, UFrame (N j)}
variable {π : (W.bind V).Reindex U}
variable [Serre.Available.{0}] [Loom] {Z : Type}

theorem pg_coalfire
    {t : Twin} {x y : Qty}
    {r : Recipe U (e.lamp m) Z}
    {rs : ∀ j, Recipe (V j) (rowLamp π e m j) Z} {z : Z}
    {w : Qty → (J → Qty) → Prop} {q δ : ℝ}
    (h : Awash U p d t m r {t.x} {t.y} x y)
    (hq : 0 < q)
    (o : SampleCross π e t.face m w r rs) (wide : w (x+y) (fun _ => x+y))
    (g : ∀ᶠ j in W.f, Coalfire (rowStation π t.face m j) (rs j) z {t.x} {t.y} x y q δ) :
    PG (m.station U t.face) r z {t.x} {t.y} x y q δ := by
  have f : Fabric (m.station U t.face) (e.lamp m) {t.x} {t.y} := h.jac.fabric
  apply PG.via f h.drift
  intro a b ha hb
  have tgood := h.ready.good
  obtain ⟨_,l,r',age⟩ := h.ready.age
  rw [← tgood.fx] at l
  rw [← tgood.fy] at r'
  let s := m.station U t.face
  let mark := m.mark t.face
  have fin : Final s mark :=
    ⟨age.decks.finalMarker,
     (age.decks.growing.eventually (eventually_ge_atTop 5)).mono fun _ e _ => e⟩
  have gate : ∀ᶠ i in U.f, (mark i).For t.face ∧ s.Gate (mark i) :=
    (fin.valid.mono fun _ e => e.1).and fin.gate
  obtain ⟨X,vx,cx⟩ := row_coal e π l.decks.wellStocked h.wx (fin.onSlots _) ha.le
  obtain ⟨Y,vy,cy⟩ := row_coal e π r'.decks.wellStocked h.wy (fin.onSlots _) hb.le
  have vz := join_swell (s := s) (tgood.bisects rfl) rfl l.nonempty r'.nonempty
    (gate.mono fun _ e => e.1.1) vx vy
  have beat : Beat (e.machine m) s {t.x} {t.y} x y a b X Y :=
    ⟨⟨_,_,vx⟩, ⟨_,_,vy⟩, _,_,_,vz⟩
  refine ⟨_,_,beat,sample_fire π f.bright (beat.lined f)
    (mul_pos hq ((beat.lenY f).2 hb))
    (o wide vz (approaches_rows π vz.white (Eventually.of_forall fun _ => rfl)) z)
    ?_⟩
  filter_upwards [g,slice_eventually π gate,cx,cy] with j burn ok x y
  exact burn _ hb ok x y

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
