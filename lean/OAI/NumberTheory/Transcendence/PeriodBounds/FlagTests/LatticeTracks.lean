module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TileEquivalence
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Series

/-!
# Running tracks in lattices

Basic arithmetic including paying in any denominations, and
label product, relabel, Fourier. Adapts Conjecture.Template.Close.Stereo, Radio.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit
open Matrix Filter Topology
open GHZ (Tile)

variable {ι : Type}

namespace Track

variable [Hot] (C : PriceSystem ι) {X Y : Safe C.mood}

lemma le_sends {x y : Track X}
    (h : ∀ᶠ i in C.U, (x.tile i).pay = (y.tile i).pay ∧
      SendsLow C.fire (C.t i) (x.tile i) (y.tile i)) :
    x.lat C ≤ y.lat C := by
  apply Scroll.Lit.le
  apply Scroll.lit_zero_budget
  filter_upwards [h] with i hi
  obtain ⟨e,E,hE,v⟩ := hi
  refine ⟨E,hE,?_⟩
  change (x.briq.gen i).pp.Action (y.briq.gen i).pp 1 E
  intro _ _ hv
  rw [PP.sol_pp] at hv ⊢
  rw [one_mulVec,mulVec_mulVec,← hv]
  simp only [briq,load,smul_mul,e,v]

lemma lat_dub {x y : Track X}
    (h : ∀ᶠ i in C.U, TileEquivalent C.fire (C.t i) (x.tile i) (y.tile i)) :
    x.lat C = y.lat C :=
  le_antisymm
    (le_sends C (h.mono fun _ hi => ⟨hi.1,hi.2.1⟩))
    (le_sends C (h.mono fun _ hi => ⟨hi.1.symm,hi.2.2⟩))

@[implicit_reducible]
def drive {m : ValuedScale ι} {X Y : Safe m} (x : Track X) (g : Twist X Y) : Track Y where
  tile i := (x.tile i).push (g.mat i) (g.surj i)
  rad := x.rad
  sites := x.sites
  field i := (g.field i).mul (x.field i)

lemma lat_drive (x : Track X) (g : Twist X Y) :
    (x.drive g).lat C = g.move C (x.lat C) := by
  erw [Twist.move, lat, lat, ← Scroll.lat_rescale, ← Scroll.lat_push (k := g.field)]
  congr 1
  refine Scroll.ext (fun i => ?_)
  change ((x.drive g).briq.gen i).pp = (x.briq.gen i).pp.push _ (g.surj i)
  rw [← GHZ.pp_push]
  exact congrArg Gen.pp (GHZ.gen_ext rfl (heq_of_eq (Matrix.mul_smul ..).symm))

lemma lat_relabel (x : Track X) (e : ∀ i, X i ≃ Y i) :
    (x.relabel e).lat C = (Twist.perm e).move C (x.lat C) := by
  rw [← lat_drive]
  exact congrArg _ (ext fun i => Tile.rows_eq_push ..)

def loadAt {X : Type} (p : Tile X) (d : ℂ) (h : d ≠ 0) : Gen X where
  portLayout := p.gen.portLayout
  mat := d • p.gen.mat
  surj v := by
    obtain ⟨u,hu⟩ := p.gen.surj (d⁻¹ • v)
    exact ⟨u, by rw [smul_mulVec,hu,smul_inv_smul₀ h]⟩

abbrev mark {m : ValuedScale ι} {X : Safe m} (x : Track X) (i : ι) :=
  m.fire.blot ((x.tile i).pay / m.t i)

/-- Pay in any denominations up to asymptotic value. -/
lemma lat_loadAt (x : Track X) (q : Scroll C.mood X.bulk X) (d : ι → ℂ)
    (hd : ∀ i, d i ≠ 0) (kf : ∀ i, d i ∈ C.K)
    {s : ℝ} (hs : Tendsto (fun i => C.t i * Real.log (C.v (d i)) - (x.tile i).pay)
      C.U (𝓝 s))
    (eqn : ∀ᶠ i in C.U, q.pp i = (loadAt (x.tile i) (d i) (hd i)).pp) :
    q.lat C = ShiftedLattice.shift (x.lat C) s := by
  let b i := d i / x.mark i
  have hb (i) : b i ≠ 0 := div_ne_zero (hd i) (C.fire.blot_ne _)
  have kb (i) : b i ∈ C.K := C.K.div_mem (kf i) (C.fire.blot_mem _)
  have t : Tendsto (fun i => C.t i * Real.log (C.v (b i))) C.U (𝓝 s) := by
    have l := hs.sub (C.mood.blot_tendsto (fun i => (x.tile i).pay))
    rw [sub_zero] at l
    refine l.congr (fun i => ?_)
    dsimp only [b]
    rw [map_div₀, Real.log_div (by simpa using hd i) (C.fire.v_blot_pos _).ne']
    ring!
  rw [lat, ← Scroll.lat_stoke _ _ b hb kb t]
  apply Scroll.lat_congr
  filter_upwards [eqn] with i hi
  rw [hi]
  change _ = (x.briq.gen i).pp.push _ (.csmul_one (hb i))
  rw [← GHZ.pp_push]
  refine congrArg Gen.pp (GHZ.gen_ext rfl (heq_of_eq ?_))
  change d i • (x.tile i).gen.mat = (b i • 1) * (x.mark i • _)
  unfold b
  rw [smul_mul, Matrix.one_mul, smul_smul, div_mul_cancel₀ _ (C.fire.blot_ne _)]

lemma lat_shift (x : Track X) {s : ι → ℝ} {r : ℝ} (hs : Tendsto s C.U (𝓝 r)) :
    (x.shift s).lat C = ShiftedLattice.shift (x.lat C) r := by
  apply lat_loadAt C x _ (x.shift s).mark (fun _ => C.fire.blot_ne _) (fun _ => C.fire.blot_mem _)
  · have h := (C.mood.blot_tendsto (fun i => ((x.shift s).tile i).pay)).add hs
    rw [zero_add] at h
    apply h.congr
    intro i
    simp only [mark, shift, Tile.shift]
    ring!
  · exact .of_forall fun _ => rfl

lemma lat_prod (x : Track X) (y : Track Y) :
    (x.prod y).lat C = (x.briq.pack y.briq).scroll.lat C := by
  rw [← ShiftedLattice.shift_zero ((x.prod y).lat C)]
  symm
  refine lat_loadAt C (x.prod y) _ (fun i => x.mark i * y.mark i)
    (fun _ => mul_ne_zero (C.fire.blot_ne _) (C.fire.blot_ne _))
    (fun _ => C.K.mul_mem (C.fire.blot_mem _) (C.fire.blot_mem _)) ?_ ?_
  · have h := (C.mood.blot_tendsto (fun i => (x.tile i).pay)).add
      (C.mood.blot_tendsto (fun i => (y.tile i).pay))
    rw [add_zero] at h
    apply h.congr
    intro i
    simp only [prod, mark, Tile.prod]
    rw [map_mul, Real.log_mul (C.fire.v_blot_pos _).ne' (C.fire.v_blot_pos _).ne']
    ring!
  · refine .of_forall fun i => ?_
    change ((x.briq.gen i).prod (y.briq.gen i)).pp = _
    refine congrArg Gen.pp (GHZ.gen_ext rfl (heq_of_eq ?_))
    ext
    exact mul_mul_mul_comm _ _ _ _

lemma lat_diag (b : ι → ℝ) (hb) :
    (curtain X b b hb hb).lat C = (wire X b hb).lat C :=
  lat_dub C (.of_forall fun _ => TileEquivalent.diag _)

lemma lat_curtain_relabel (e : ∀ i, X i ≃ Y i) (b t : ι → ℝ) (hb ht) :
    ((curtain X b t hb ht).relabel e).lat C = (curtain Y b t hb ht).lat C :=
  lat_dub C (.of_forall fun _ => TileEquivalent.curtain_rows ..)

lemma lat_signed_prod (g : ∀ i, AddCommGroup (X i)) (k : ∀ i, AddCommGroup (Y i))
    (b t : ι → ℝ) (hb ht) :
    ((signed X g b t hb ht).prod (signed Y k b t hb ht)).lat C =
      (signed (X ◇ Y) (fun i => prodAdd (g i) (k i)) b t hb ht).lat C :=
  lat_dub C (.of_forall fun _ => TileEquivalent.prod_pane ..)

lemma lat_turn (h : C.fire.Armed) (hX : X.Warm) {g : ∀ i, AddCommGroup (X i)}
    (F : ∀ i, Table (g i)) (b t : ι → ℝ) (hb ht) :
    (wing X h hX F).twist.move C ((signed X (fun i => (F i).freq) b t hb ht).lat C) =
      (signed X g t b ht hb).lat C := by
  rw [← lat_drive]
  apply lat_dub
  refine .of_forall fun i => ?_
  exact TileEquivalent.turn (F i) (hX.allows i) _ _ _

end Track

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
