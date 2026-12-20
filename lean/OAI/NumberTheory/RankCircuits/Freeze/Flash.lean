module

public import OAI.NumberTheory.RankCircuits.Freeze.Retreat
public import OAI.NumberTheory.RankCircuits.Freeze.Harbor

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Matrix SPD MatTrop


@[internal] def pad (x : Marker ⟶ᵢ ℝˢ) : Glow :=
  ★(Sum.elim x 0)

@[simp] theorem pad_norm (x : Marker ⟶ᵢ ℝˢ) : hvnorm (pad x) = hvnorm x := by
  standardize; simp [OAI.NumberTheory.RankCircuits.Grid.vnorm,dotProduct]

theorem pad_add (x y : Marker ⟶ᵢ ℝˢ) : pad (x+y) = pad x + pad y := by
  standardize; ext (i|i) <;> simp
theorem pad_smul (s : ℝˢ) (x : Marker ⟶ᵢ ℝˢ) : pad (s • x) = s • pad x := by
  standardize; ext (i|i) <;> simp
theorem pad_single (i : Marker) (s : ℝˢ) :
    pad (hsingle i s) = hsingle (markCol i) s := by
  standardize; ext (j|j) <;> simp [Pi.single_apply]

theorem swing_wide (a : HGL Marker ℝ) (x : Marker ⟶ᵢ ℝˢ) :
    swing (wide a) (pad x) = pad (hmvec (htrans (hm a)) x) := by
  standardize
  rw [panels_val,fromBlocks_transpose,fromBlocks_mulVec]
  simp [Function.comp_def]
  rfl

variable (E : Env) (k : ℕˢ)

/-- Installed direction. -/
@[internal] def flash (x : Lights E) : Glow := pad (install E k x)

@[simp] theorem flash_norm (x : Lights E) : hvnorm (flash E k x) = hvnorm x := by
  rw [flash,pad_norm,install_norm]

@[simp] theorem flash_zero : flash E k 0 = 0 := by
  rw [flash,install_zero]; standardize; ext (i|i) <;> rfl

theorem flash_single (i : PortI E) (s : ℝˢ) :
    flash E k (hsingle i s) = hsingle (markCol (slot E k i)) s := by
  rw [flash,install_single,pad_single]

@[internal] def lit (i : Pixel E) : Lights E :=
  ★(Pi.single (.inl i) 1)

theorem flash_lit (i : Pixel E) : flash E k (lit E i) = beacon E i := by
  have : lit E i = hsingle (★(.inl i) : PortI E) 1 := by standardize; rfl
  rw [this,flash_single,slot_active]; rfl

theorem flash_add (x y : Lights E) : flash E k (x+y) = flash E k x + flash E k y := by
  unfold flash; rw [← pad_add]
  congr 1; standardize; rw [← Berth.fill_add,add_zero]

theorem flash_smul (s : ℝˢ) (x : Lights E) : flash E k (s • x) = s • flash E k x := by
  unfold flash; rw [← pad_smul]
  congr 1; standardize; rw [← Berth.fill_smul,mul_zero]

@[internal] def view (g : Pilot E) (x : Lights E) : Lights E :=
  hmvec (htrans (hm g)) x

theorem swing_flash (g : Pilot E) (x : Lights E) :
    swing (wide (hoist E k g)) (flash E k x) = flash E k (view E g x) := by
  rw [flash,swing_wide,hoist_trans_install]; rfl

@[internal] def sight (p : Harbor E) (x : Lights E) : ℝˢ := ★(p.eval x)

theorem view_sq (g : Pilot E) (x : Lights E) :
    hvnorm (view E g x) ^ 2 = sight E (arrive E g) x := by
  rw [hvnorm_sq]
  standardize; rw [eval_pull,val_star,eval_one]

theorem Tracks.sail {t : ℝˢ} {z : Pole} {x : Lights E} {g : Pilot E}
    (h : Tracks t z (flash E k x)) (f : Fair E g) :
    Tracks t (pullPole (sail E k g) z) (flash E k (view E g x)) := by
  simpa only [swing_flash] using h.pull (realizes_sail E k f)

@[internal] def tracePole (Γ : Gamma E) (x : Pixel E ⟶ᵢ ℤˢ) : Pole :=
  ★(∑ i, x i • Γ i)

theorem tracePole_single (Γ : Gamma E) (i : Pixel E) :
    tracePole E Γ (hsingle i 1) = Γ i := by
  standardize
  simp [Pi.single_apply,ite_smul]

@[internal] def starPixel (x : Dot E → ℤ) : Pixel E ⟶ᵢ ℤˢ := ★(x)

def pixelVector (x : Dot E → ℤ) : Port E → ℝ :=
  Sum.elim (fun i => x i) 0

@[internal] def stdLight (x : Port E → ℝ) : Lights E := ★(x)

theorem stdLight_bound (x : Port E → ℝ) : hvnorm (stdLight E x) ≼ 1 := by
  rw [show hvnorm (stdLight E x) = std (OAI.NumberTheory.RankCircuits.Grid.vnorm x) by standardize; rfl]
  trop

theorem Ready.trace_tracks {t : ℝˢ} {Γ : Gamma E} (h : Ready E t Γ)
    (ht : |t| ≤ clockCap) (x : Dot E → ℤ) :
    Tracks t (tracePole E Γ (starPixel E x)) (flash E k (stdLight E (pixelVector E x))) := by
  let v : Dot E → Port E → ℝ := fun i => Pi.single (.inl i : Port E) (1 : ℝ)
  let u (s : Finset (Dot E)) : Pole := ★(∑ i ∈ s, x i • Γ i)
  let w (s : Finset (Dot E)) := stdLight E (∑ i ∈ s, (x i:ℝ) • v i)
  have all (s : Finset (Dot E)) : Tracks t (u s) (flash E k (w s)) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show u ∅ = 0 by unfold u; standardize; simp,
        show w ∅ = 0 by unfold w; standardize; simp,flash_zero]
      exact Tracks.zero
    | @insert i s hi ih =>
      rw [show u (insert i s) = std (x i) • Γ (std i) + u s by
            unfold u; standardize; rw [Finset.sum_insert hi],
          show w (insert i s) = ((std (x i) : ℤˢ) : ℝˢ) • lit E (std i) + w s by
            unfold w; standardize; rw [Finset.sum_insert hi],
          flash_add,flash_smul,flash_lit]
      exact ((h.tracks ht _).smul (std (x i)) (by
        rw [show ((std (x i) : ℤˢ) : ℝˢ) = std (x i : ℝ) by standardize; rfl]
        trop)).add ih
  have d : pixelVector E x = ∑ i, (x i:ℝ) • v i := by
    ext (i|i) <;> simp [pixelVector,v,Finset.sum_apply,Pi.single_apply]
  rw [d,show tracePole E Γ (starPixel E x) = u Finset.univ by unfold u; standardize; rfl]
  exact all Finset.univ

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
