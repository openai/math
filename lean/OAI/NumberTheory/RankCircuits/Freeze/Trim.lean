module

public import OAI.NumberTheory.RankCircuits.Freeze.Retreat
public import OAI.NumberTheory.RankCircuits.Harp.Register
public import OAI.NumberTheory.RankCircuits.Harp.Flaw

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open MatTrop EC Harp


@[internal, trop_unfold] def plate (E : Env) (r : Row) (a : ℝˢ) :=
  baseDensity E (rowLevel r) (rowBit r) * hexp a

variable (E : Env) (r : Row)

theorem plate_pos (a : ℝˢ) : 0 < plate E r a := by trop [(colK_spec a).2.1]

variable (t : ℝˢ) (v : Pole)

/-- Pole entries as reweighted physical profile. -/
theorem paneling (b : Tile) (i : Col) :
    (v b i : ℝˢ) = colScale i * colK t * swing (brace b) (beam t v b) i := by
  have p := raw_shine v b
  rw [shine_eq t] at p
  have h : ∀ j, hm (plumb b) j i = colScale i * hm (brace b) j i := fun j => plumb_entry b j i
  standardize with p h
  rw [show (v b i : ℝ) = _ from congrFun p.symm i]
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Pi.smul_apply,smul_eq_mul,h]
  rw [Finset.mul_sum]
  congr 1
  funext
  ring

theorem profiled (a q : ℝˢ) (b : Tile) :
    profile E r (t+a) v q b =
      (hsqrt (plate E r a) / hsqrt q) • swing (brace b) (beam t v b) := by
  have h : hsqrt (plate E r a) = hsqrt (rowPrice E r (t+a)) * colK t := by
    rw [plate,← rowPrice_centered _ _ t]
    have p := rowPrice_pos E r (t+a)
    have k := (colK_spec t).1
    standardize with p k; rw [Real.sqrt_mul p.le,Real.sqrt_sq k.le]
  rw [h]
  refine arr_ext fun i => ?_
  rw [profile_entry,register_factor,paneling t]
  rw [show ∀ (x : ℝˢ) (y : Glow), (x • y) i = x * y i from fun x y => by standardize; rfl]
  have p : 0 < colScale i := by trop
  field_simp

variable {t v} {g : Scale} {w : Pole}

def Trim (g : Scale) (t : ℝˢ) (v : Pole) :=
  ∀ b, g.Mod (hvnorm (beam t v b))

theorem Trim.bass (h : Trim g t v) (ht : |t| ≤ clockCap) (le : g ≤ gS) :
    BassMod v := by
  intro b i; rw [paneling t]
  have p := entry_le_hvnorm (swing (brace b) (beam t v b)) i
  unfold swing at *
  trop [h b, clock_bound ht,brace_size b]

theorem Trim.profile (h : Trim g t v) (ge : QS 700 ≤ g)
    {a q} (m : g.Mod (hsqrt (plate E r a) / hsqrt q)) (b) :
    g.Mod (hvnorm (profile E r (t+a) v q b)) := by
  rw [profiled]; unfold swing
  trop [h b,brace_size b]

theorem Tracks.trim {d} (h : Tracks t v d) : Trim gS t v := h.beamMod

theorem Trim.add (h : Trim g t v) (k : Trim g t w) : Trim g t (v+w) :=
  fun b => by rw [beam_add]; trop [h b,k b]

theorem Trim.zero : Trim g t 0 :=
  fun b => by rw [beam_zero]; trop

theorem Trim.smul (h : Trim g t v) (k : ℤˢ) (m : g.Mod (k:ℝˢ)) :
    Trim g t (k • v) :=
  fun b => by rw [beam_smul]; trop [h b]

theorem Trim.follow (h : Trim g t v)
    {a} (det : |hdet (hm a)| = 1) (m : Mild g a) (ge : QS 700 ≤ g) :
    Trim g t (pullPole (follow a) v) := by
  intro b
  have p : g.Mod (hfrob (hm (physical (Igneous.follow a) b))) := by
    rw [physical_follow]
    refine blockGL_mod (by trop) ?_ (by trop) (by trop)
    rw [hm_mul,hm_mul]
    trop [frame_bounds b,frame_bounds (framePerm a b),frameU_bounds det b]
  rw [beam_pull]
  trop [h (moveTile (Igneous.follow a) b)]

theorem Aimed.trim {d} (h : Aimed t v d) (ht : |t| ≤ clockCap)
    (m : g.Mod (hvnorm d)) : Trim g t v := by
  intro b
  rw [← sub_add_cancel (beam t v b) d]
  trop [h b,slack_range ht]

variable {E}

theorem Ready.trim {Γ} (h : Ready E t Γ) (ht : |t| ≤ clockCap) (k) :
    Trim g t (Γ k) :=
  (h k).trim ht (by rw [beacon_norm]; trop)

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
