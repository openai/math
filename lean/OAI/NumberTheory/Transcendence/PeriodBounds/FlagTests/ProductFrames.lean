module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.BalancedProducts
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.NormalizedGenerators
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ProductTracks
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdWireLaw
import OAI.NumberTheory.Transcendence.Schanuel.GHZ.EndpointTests
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.GeneratorLimits

/-!
# Framing balanced products

Allow even the total number of wires to vary, under the standing
bound on sites. Peel off one site (as in TensorArrays.Round for the finite
volume); induct on site count.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Presentation ThermalPrice Circuit Tensor Filter
open GHZ (Tile)
open scoped Classical

namespace Labelled

variable {X Y : Type} {p : Tile X} {q : Tile Y}

lemma prod (h : Labelled p) (k : Labelled q) : Labelled (p.prod q) :=
  ⟨GHZ.Repeat.Labelled.prod h.label k.label, by simp [Tile.prod,h.pay,k.pay]⟩

lemma rows (h : Labelled p) (e : Y ≃ X) : Labelled (p.rows e) :=
  ⟨GHZ.Repeat.Labelled.rows h.label e,h.pay⟩

lemma rat (h : Labelled p) : InMat ⊥ p.gen.mat := by
  obtain ⟨e,H⟩ := h.label
  intro x y
  rw [H, probe_apply]; split <;> simp

variable [Fintype X] [Nonempty X]

lemma wire (a : ℝ) : Labelled (Tile.wire X a) :=
  ⟨GHZ.Repeat.Labelled.wire a,rfl⟩

omit [Nonempty X] in
lemma gleam (h : Labelled p) (f : ValuationType) : Gleam f p where
  rat := h.rat
  integral g _ _ x y := by
    obtain ⟨e,H⟩ := h.label
    rw [H, probe_apply]; split <;> simp
  eu := by
    obtain ⟨e,H⟩ := h.label
    rw [eu_sq,H,Fintype.sum_prod_type]
    simp [vec,probe_apply,apply_ite (‖·‖),ite_pow]
  vol o _ := by
    obtain ⟨e,H⟩ := h.label
    have l : p.gen = (Gen.pulse p.gen.portLayout.net).rows e e.injective := by
      refine GHZ.gen_ext rfl (heq_of_eq (Matrix.ext fun i j => ?_))
      rw [H,probe_apply]
      exact (Matrix.one_apply).symm
    rw [h.pay,l,o.vol_reindex,o.vol_pulse,add_zero]

end Labelled

private lemma at_zero {X : Type} [Fintype X] [Nonempty X] {p : Tile X} (h : Labelled p)
    (hp : p.gen.portLayout.sites.card ≤ 1) (f t) :
    TileEquivalent f t (Tile.wire X 0) p := by
  obtain ⟨e,H⟩ := h.label
  apply TileEquivalent.iso e _ h.pay.symm
  · intro x j
    change _ = (Gen.wire 0 X).mat x j
    rw [H, probe_apply, Gen.wire_mat, Matrix.one_apply]
    simp
  · intro y i j r
    by_cases hy : y ∈ p.gen.portLayout.net.supp
    · have l := (p.gen.portLayout.mem_sites y).mpr (.inr hy)
      have k : i = j := r (Finset.card_le_one.mp hp _ l _ p.gen.portLayout.zero_mem_sites)
      rw [k]
    · exact p.gen.portLayout.net.rel_of_notMem hy _ _

private abbrev pulse (m : PortLayout) : Tile m.port := ⟨Gen.pulse m.net,0⟩

private lemma labelled_pulse (m) : Labelled (pulse m) :=
  ⟨⟨.refl _, Matrix.ext fun i j => by rw [probe_apply]; exact Matrix.one_apply ..⟩,rfl⟩

private lemma reper {X Y : Type} {p : Tile X} {q : Tile Y}
    (h : Labelled p) (k : Labelled q)
    {r : p.gen.portLayout.port ≃ q.gen.portLayout.port}
    (hr : p.gen.portLayout.net.Local q.gen.portLayout.net r) :
    ∃ e : X ≃ Y, ∀ f t, TileEquivalent f t p (q.rows e) := by
  obtain ⟨l,L⟩ := h.label
  obtain ⟨b,B⟩ := k.label
  refine ⟨l.trans (r.trans b.symm), fun _ _ => TileEquivalent.iso r hr (h.pay.trans k.pay.symm) ?_⟩
  intro x z
  change q.gen.mat (b.symm (r (l x))) (r z) = _
  simp [B,L,probe_apply]

private lemma peel {X : Type} {p : Tile X} (h : Labelled p) :
    ∃ (a : ℝ) (w z : PortLayout) (e : X ≃ w.port × z.port),
      |a| ≤ p.rad ∧ z.rad ≤ p.rad ∧ z.sites.card ≤ max 1 (p.gen.portLayout.sites.card - 1) ∧
      ∀ f t, TileEquivalent f t p (((Tile.wire w.port a).prod (pulse z)).rows e) := by
  let m := p.gen.portLayout
  obtain ⟨i,hi⟩ : ∃ i : m.sites, (i : ℝ) ≠ 0 ∨ m.sites.card ≤ 1 := by
    by_cases k : m.sites.card ≤ 1
    · exact ⟨⟨0,m.zero_mem_sites⟩, .inr k⟩
    · obtain ⟨y,hy,ne⟩ := Finset.exists_mem_ne (not_le.mp k) 0
      exact ⟨⟨y,hy⟩, .inl ne⟩
  let V (y : m.sites) := m.net.Leg y
  let ft (y) := Fintype.ofFinite (V y)
  let J := {j // j ≠ i}
  let z : PortLayout := {
    port := ∀ j : J, V j.val
    net := Layout.pi fun j => Layout.atom j.val.val (V j.val) }
  let w := PortLayout.atom i (V i)
  have s : m.net.supp ⊆ m.sites := fun y hy => (m.mem_sites y).mpr (.inr hy)
  let r := (m.net.legEquivOn m.sites s).trans (Equiv.piSplitAt i V)
  have hr : m.net.Local ((PortLayout.atom i w.port).net.prod z.net) r := by
    intro y x x' b
    have k := m.net.local_legEquivOn _ s y b
    exact ⟨k i,fun _ => k _⟩
  obtain ⟨e,He⟩ := reper h ((Labelled.wire (X := w.port) i).prod (labelled_pulse z)) hr
  refine ⟨i,w,z,e,m.le_rad i.property,?_⟩
  have sub (y) (hy : y ∈ z.sites) : y ∈ m.sites ∧ (y = 0 ∨ y ≠ i.val) := by
    rcases (z.mem_sites y).mp hy with rfl|hy
    · exact ⟨m.zero_mem_sites,.inl rfl⟩
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (Layout.supp_pi _ hy)
      rw [show y = j.val.val from Layout.supp_atom _ _ hj]
      exact ⟨j.val.property,.inr (fun he => j.property (Subtype.ext he))⟩
  refine ⟨(z.rad_le_iff _).mpr (fun y hy => m.le_rad (sub y hy).1),?_,?_⟩
  · have incl : z.sites ⊆ m.sites := fun _ hy => (sub _ hy).1
    rcases hi with hi|hi
    · apply le_max_of_le_right
      refine Nat.le_sub_one_of_lt (Finset.card_lt_card ⟨incl,fun k => ?_⟩)
      exact ((sub _ (k i.property)).2.resolve_left hi) rfl
    · exact le_max_of_le_left ((Finset.card_le_card incl).trans hi)
  exact He

variable {ι : Type} {m : ValuedScale ι} {X Y : Safe m} {x : Track X}

lemma Track.Colored.normalizedTrack (h : x.Colored) : x.NormalizedTrack := fun i => (h i).gleam _

namespace Screen
variable [OperatorBounds] {s : Screen m}

abbrev rename (s : Screen m) (e : ∀ i, X i ≃ Y i) : s.row X ⇝ s.row Y :=
  AdmissibleGate.perm fun _ => e _

lemma display_relabel (s : Screen m) (x : Track X) (e : ∀ i, X i ≃ Y i) :
    s.display (x.relabel e) = (s.rename e).twist.move s.C (s.display x) :=
  Track.lat_relabel _ (s.play x) _

lemma Sharp.relabel (h : s.Sharp x) (e : ∀ i, X i ≃ Y i) :
    s.Sharp (x.relabel e) :=
  sharp_of_cell (run (s.rename e) (s.cell x)) (by rw [Hall.val_run, h.val, display_relabel])

lemma Sharp.run_rename (h : s.Sharp x) (e : ∀ i, X i ≃ Y i) :
    run (s.rename e) (s.cell x) = s.cell (x.relabel e) :=
  Zone.ext (by rw [Hall.val_run,h.val,(h.relabel e).val,display_relabel])

lemma sharp_colors
    (wire : ∀ {X : Safe m} {c}, X.HasRate c → ∀ a : Drop m, s.Sharp (a.wire X))
    {c} (hx : X.HasRate c) (h : x.Colored) :
    s.Sharp x := by
  obtain ⟨n,hn⟩ := x.sites
  have hh := hn.mono (fun _ hi => le_trans hi (Nat.le_succ n))
  clear hn
  induction n generalizing X c with
  | zero =>
    have l : s.display (Track.wireAt X 0) = s.display x := by
      apply Track.lat_dub
      filter_upwards [s.follows.eventually hh] with j hj
      change TileEquivalent _ _ (Tile.wire _ (0 * _)) _
      rw [zero_mul]
      exact at_zero (h _) hj ..
    rw [Sharp, ← l]
    exact s.sharp_zero
  | succ n ih =>
    choose a b z e hb hz hn' g using fun i => peel (h i)
    let B : Safe m := Safe.mkOf m fun i => (b i).port
    let Z : Safe m := Safe.mkOf m fun i => (z i).port
    have q (i) : X.dim i = B.dim i * Z.dim i := by
      rw [Frame.dim,Fintype.card_congr (e i),Fintype.card_prod,Nat.cast_mul]
      rfl
    have hB : B.HasRate B.rate :=
      hx.of_le (.of_forall fun i => (le_mul_of_one_le_right (B.dim_pos i).le
        (Z.one_le_dim' i)).trans (q i).ge)
    have hZ : Z.HasRate Z.rate :=
      hx.of_le (.of_forall fun i => (le_mul_of_one_le_left (Z.dim_pos i).le
        (B.one_le_dim' i)).trans (q i).ge)
    let A : Drop m := Drop.ofCap (fun i => a i / m.step i) (x.rad.of_le fun i => by
      rw [abs_div,abs_of_pos (m.step_pos i)]
      exact div_le_div_of_nonneg_right (hb i) (m.step_pos i).le)
    have k := hh.mono fun i hi => (hn' i).trans (show _ ≤ n.succ from max_le
      (Nat.zero_lt_succ _) (Nat.sub_le_iff_le_add.mpr hi))
    let r : Track Z := {
      tile i := pulse (z i)
      rad := x.rad.of_le fun i => div_le_div_of_nonneg_right (hz i) (m.step_pos i).le
      sites := ⟨_,k⟩
      field _ := InMat.one }
    have hr : s.Sharp r := ih hZ (fun i => labelled_pulse _) k
    let e' : ∀ i, (B ◇ Z) i ≃ X i := fun i => (e i).symm
    have l : s.display x = s.display (((A.wire B).prod r).relabel e') := by
      apply Track.lat_dub
      refine .of_forall fun j => ?_
      let i := s.atIndex j
      change TileEquivalent _ _ _ (((Tile.wire _ (a i / m.step i * m.step i)).prod _).rows _)
      rw [div_mul_cancel₀ _ (m.step_pos i).ne']
      exact g i _ _
    rw [Sharp, l]
    exact ((wire hB A).prod hr).relabel e'

end Screen
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
