module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Settles
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Jacquard
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Sample
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Burn
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Weave
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.SampleBase
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Transport through sampling

Sharp widths ensure the target widths downstairs are exact.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge

/-!
## Rank and gap for Settles
-/

section
open Stereo Cuisine.Tide Filter
open scoped Ac Topology

variable [Serre.Available.{0}]
variable {I J : Type} {U : UFrame I} {W : UFrame J} {N : J → Type} {V : ∀ j, UFrame (N j)}
variable {H : I → Heart} {π : (W.bind V).Reindex U}
variable {X : ∀ i, (H i).C}

variable {a c : (mesa U H X).Result} {b d : ∀ j, (island H π X j).Result}

local notation "P" => mesa U H X
local notation "R" => island H π X

lemma settle_vote (π : (W.bind V).Reindex U) (p : (P).Domain) :
    Settles H π X ((P).vote p)
      (fun j => (island H π X j).vote (fun k => p (slice π j k))) := by
  refine ⟨p, rfl, ?_⟩
  simp only [dist_self]
  exact tendsto_const_nhds

theorem settle_rk (h : Settles H π X a b) (ok : (P).Ok) :
    Tendsto (fun j => rk (b j)) W.f (𝓝 (rk a)) := by
  obtain ⟨p, rfl, near⟩ := h
  let g j := (R j).vote (fun k => p (slice π j k))
  have t : Tendsto (fun j => rk (g j)) W.f (𝓝 (rk ((P).vote p))) := by
    refine (rows_tendsto_iff (V := V) (Y := fun z => rk (p (π z))) _ ?_).mp ?_
    · exact (island_ok π ok).mono fun j k => (R j).mint k _
    · exact ((P).mint ok p).comp π.tendsto
  apply t.congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) near
  rw [Real.dist_eq]
  exact abs_rk_sub_le_rdist (g j) (b j)

theorem settle_gap (h : Settles H π X a b) (k : Settles H π X c d) (ok : (P).Ok) :
    Tendsto (fun j => gap (b j) (d j)) W.f (𝓝 (gap a c)) :=
  (settle_rk h ok).sub (settle_rk (h.inf k ok) ok)

end

/-!
## PG through sampling

Place a Duet of exact widths at the sampling node; then even if
the reindexing is non-injective, obtain row Beats of the very same
widths.
-/

section
open PIT Supply Cuisine Tide Emission Filter
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {I : Type} {L : Theme I} {e : Years K L}
variable {U : UFrame I} {m n : L.Records} {X Y : Batch (e.machine m).N}

variable {J : Type} {W : UFrame J} {N : J → Type} {V : ∀ j, UFrame (N j)}
variable {S T : Finset ℕ} {F : Face} {x y : Qty} {a b : ℝ}
variable (π : (W.bind V).Reindex U)

local notation "row" => rowBatch π e m
local notation "M" => e.machine m

lemma approaches_rows {u : I → Qty} (hx : F.White x) (g : ∀ᶠ i in U.f, u i = x) :
    ∀ᶠ j in W.f, Approaches (V j) F (fun k => u (slice π j k)) x :=
  (slice_eventually π g).mono fun _ t =>
    (Approaches.const hx.supports).congr (t.mono fun _ h => h.symm)

lemma sharp_rows (ha : 0 < a)
    (h : Sharp M (m.station U F) x X a) :
    ∀ᶠ j in W.f, ∃ c, 0 < c ∧ ∃ u d, Swell (rowMachine π e m j)
      (rowStation π F m j) x (row X j) u d c := by
  obtain ⟨u,d,g,l⟩ := h
  obtain ⟨f,t,q⟩ := sampleSwell π l
  filter_upwards [approaches_rows π l.white g, t.eventually (lt_mem_nhds ha), q]
    with j app pos give
  exact ⟨_, pos, _, _, give l.white app⟩

lemma sharp_slot (h : Sharp M ((m.station U F).onSlots S) x X a) :
    Sharp M (m.station U (F.onSlots S)) x X a := by
  obtain ⟨u,d,g,l⟩ := h
  exact ⟨_, _, g, (onSlots_restart U m rfl).swell l⟩

lemma Duet.rows (ha : 0 < a) (hb : 0 < b)
    (h : Duet M (m.station U F) S T x y a b X Y) :
    ∀ᶠ j in W.f, ∃ c d, 0 < c ∧ 0 < d ∧ Beat (rowMachine π e m j)
      (rowStation π F m j) S T x y c d (row X j) (row Y j) := by
  filter_upwards [sharp_rows π ha (sharp_slot h.left),
    sharp_rows π hb (sharp_slot h.right), sharp_rows π (mul_pos ha hb) h.both] with j l r p
  obtain ⟨_,hl,_,_,l⟩ := l
  obtain ⟨_,hr,_,_,r⟩ := r
  obtain ⟨_,_,_,_,p⟩ := p
  refine ⟨_, _, hl, hr, ?_, ?_, _, _, _, p⟩
  · exact ⟨_, _, (onSlots_restart _ (rowRecords π m j) rfl).symm.swell l⟩
  · exact ⟨_, _, (onSlots_restart _ (rowRecords π m j) rfl).symm.swell r⟩

variable [Serre.Available.{0}]
variable {t δ : ℝ} {tf df : J → ℝ}

local notation "Lx" => e.lamp m

lemma sample_len (k : (plank U Lx).ok (glow Lx X)) :
    Tendsto (fun j => len _ (meal (V j) (rowLamp π e m j) (row X j)))
      W.f (𝓝 (len _ (meal U Lx X))) :=
  island_len (π := π) (H := (fun i => (e i).lamp.H)) (X := glow Lx X) k

theorem sample_phys
    (ht : Tendsto tf W.f (𝓝 t)) (hd : Tendsto df W.f (𝓝 δ))
    (l : Lined U Lx (fusion M X Y))
    {D : Sb (meal U Lx (X.mul Y))}
    {D' : ∀ j, Sb (meal (V j) (rowLamp π e m j) ((row X j).mul (row Y j)))}
    (c : Settles (fun i => (e i).lamp.H) π (glow Lx (X.mul Y)) D D')
    (g : ∀ᶠ j in W.f, Physical (row X j) (row Y j) (D' j) (tf j) (df j)) :
    Physical X Y D t δ := by
  intro A
  have u := settle_vote (H := (fun i => (e i).lamp.H)) (X := glow Lx X) π A
  have v := settle_vote (H := (fun i => (e i).lamp.H)) (X := glow Lx (X.mul Y)) π ((fusion M X Y).fringe A)
  have y := ht.mul (sample_len π l.fitY)
  refine le_of_tendsto_of_tendsto (y.mul (settle_rk u l.fit))
    ((settle_gap v c l.fitZ).add ((hd.mul (sample_len π l.fit)).mul y)) ?_
  exact g.mono fun j p => p (fun k => A (slice π j k))

theorem pg_sample
    {Z : Type} {r : Recipe U Lx Z}
    {rs : ∀ j, Recipe (V j) (rowLamp π e m j) Z} {z : Z}
    {w : Qty → (J → Qty) → Prop}
    (j : Jacquard (e.harbor U F m) S T x y)
    (d : Drifts (m.station U F) r S T x y)
    (ht : Tendsto tf W.f (𝓝 t)) (hd : Tendsto df W.f (𝓝 δ))
    (o : SampleCross π e F m w r rs) (wide : w (x+y) (fun _ => x+y))
    (g : ∀ᶠ k in W.f, PG (rowStation π F m k) (rs k) z S T x y (tf k) (df k)) :
    PG (m.station U F) r z S T x y t δ := by
  refine PG.via j.fabric d ?_
  intro a b ha hb
  obtain ⟨A,B,h⟩ := j.duets a b ha hb
  obtain ⟨_,_,eq,both⟩ := h.both
  refine ⟨_, _, h.beat, sample_phys π ht hd (h.beat.lined j.fabric)
    (o wide both (approaches_rows π both.white eq) z) ?_⟩
  filter_upwards [g, h.rows π ha hb] with k pg rows
  obtain ⟨_,_,hc,hd,l⟩ := rows
  exact pg hc hd l

end

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
