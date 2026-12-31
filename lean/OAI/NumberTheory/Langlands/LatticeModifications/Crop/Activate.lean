module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Dye
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Column
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ReadAPI
import OAI.Analysis.Langlands.Growth.Tactic
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Trials

/-!
# A dyebath from one uniform trial

Approximation and fee estimates give tiny errors including in a
wind Busemann coordinate. Its speed can be enormous; on tiny moves
the needed continuity therefore takes more than a metric bound.
For that we also use the reduced coordinate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open EN Lab Real
open Compression hiding wind

variable {H : Geo finiteKit} {A N M : Lab finiteKit} {c : ℝ}

lemma promote_buse (A N : Lab finiteKit) (y : State H M) {h} (hh : 0 ≤ h) :
    (wind H A N M c).dir.busemann 0 (promote A N (c*h) y) = -h * (c^2 * rate H A) := by
  have hz : (0 : RayBeam (State H M)).dir = 0 :=
    Tits.unique 0 fun s hs => by rw [RayBeam.dir_ray _ hs]; rfl
  rw [promote, wind, ← zero_tens_zero, RayBeam.dir_busemann_tens, hz,
    Tits.zero_busemann, add_zero, ← zero_tens_zero, RayBeam.dir_busemann_tens,
    Tits.busemann_self, add_zero]
  have ep : anchor H A (c*h) = (stripe H A c).dir.ray 0 h :=
    ((stripe H A c).dir_ray hh).symm
  rw [ep,Tits.busemann_ray _ _ hh,RayBeam.speed]; rfl

variable [ActAPI]

lemma joint_eq (H : Geo finiteKit) (A N M : Lab finiteKit) :
    joint H A N M = (wind H A N M 1).dir :=
  Tits.unique 0 fun t ht => by rw [ActAPI.joint_spec _ _ _ _ ht,
    RayBeam.dir_ray _ ht,wind_point, neg_mul,one_mul]

omit [ActAPI] in
lemma wind_scaled (hc : 0 ≤ c) :
    (wind H A N M c).dir = ((wind H A N M 1).scale c).dir :=
  Tits.unique 0 fun t ht => by
    rw [RayBeam.dir_ray _ ht, RayBeam.dir_ray _ ht, wind_point]
    simp [RayBeam.scale, wind_point, abs_of_nonneg hc]

variable (z : State H ((A.prod N).prod M))

lemma wind_buse (T : ℝ) (hc : 0 ≤ c) :
    (wind H A N M c).dir.busemann 0 z =
      c * (T * rate H N - deficit T z) := by
  rw [wind_scaled hc,RayBeam.dir_busemann_scale,abs_of_nonneg hc,deficit,
    joint_eq, sub_sub_cancel]

lemma heat_buse (hc : 0 ≤ c) (y : State H M) {h} (hh : 0 ≤ h) :
    let v := (wind H A N M c).dir
    v.busemann (v.ray z h) (promote A N (c*h) y) = c * deficit (c*h) z := by
  dsimp only
  rw [← Tits.busemann_sub _ 0, promote_buse _ _ _ hh, Tits.busemann_ray' _ _ _ hh,
    wind_buse z (c*h) hc, RayBeam.speed]
  change _ - (_ - h * ((c^2 * rate H A + (-c)^2 * rate H N) + 0)) = _
  ring

lemma heat_dist (hc : 0 ≤ c) (y : State H M) {h} (hh : 0 ≤ h)
    (a : Activation (c*h) z) :
    dist ((wind H A N M c).dir.ray z h) (promote A N (c*h) y) ≤
      10 * √((c*h) * deficit (c*h) z) + dist (extract (c*h) z) y := by
  rw [wind_scaled hc, RayBeam.dir_ray_scale _ _ _ hh,abs_of_nonneg hc,← joint_eq]
  refine (dist_triangle _ (result (c*h) z (c*h)) _).trans (add_le_add (a.split le_rfl) ?_)
  rw [result,promote,sub_self,anchor_zero,dist_tens_tens_left]

abbrev dyeGoal (μ : ℝ) := (μ^350)⁻¹
abbrev trialGoal (μ : ℝ) := (μ^900)⁻¹
abbrev tinyGoal (μ : ℝ) := (μ^500)⁻¹

variable {μ w h t : ℝ}

lemma heat_est (hc : 0 ≤ c) (hh : 0 < h) (y : State H M) (a : Activation (c*h) z)
    (hw : 0 < w) (hm : 100 ≤ μ) (hc' : c ≤ μ^51)
    (hd : deficit (c*h) z ≤ 2 * trialGoal μ * (c*h) * w)
    (he : dist (extract (c*h) z) y ≤ trialGoal μ * (c*h) * √w) :
    Matched (wind H A N M c) w (dyeGoal μ * h)
      ((wind H A N M c).dir.ray z h) (promote A N (c*h) y) where
  sq := by
    refine (pow_le_pow_left₀ dist_nonneg
      ((heat_dist z hc y hh.le a).trans (add_le_add le_rfl he)) 2).trans ?_
    growth [hc, hh, hw, hm, hc', hd, a.nonneg]
  buse := by
    rw [heat_buse _ hc _ hh.le, abs_of_nonneg (mul_nonneg hc a.nonneg)]
    growth [hc, hh, hw, hm, hc', hd, a.nonneg]

structure Pinch (μ w h t : ℝ) (x y : State H M) : Prop where
  gap : dist x y ≤ tinyGoal μ * h * t * √w
  height : |lon x - lon y| ≤ tinyGoal μ * h * t * w
  depth : |dist x 0^2 - dist y 0^2| ≤ tinyGoal μ * h^2 * t * w

omit [ActAPI] in
lemma Pinch.extend {x y : State H M} (p : Pinch μ w h t x y)
    {x' y' : State H A} (e : Gate A (M.prod N)) (s : State H N)
    (hx : push e x' = x ⊗ₑ s) (hy : push e y' = y ⊗ₑ s) :
    Pinch μ w h t x' y' where
  gap := by rw [← dist_push e,hx,hy,dist_tens_tens_right]; exact p.gap
  height := by
    rw [← lon_push e x', ← lon_push e y',hx,hy,lon_tens,lon_tens,add_sub_add_right_eq_sub]
    exact p.height
  depth := by
    rw [← dist_push_zero e x', ← dist_push_zero e y',hx,hy,
      dist_tens_zero_sq,dist_tens_zero_sq,add_sub_add_right_eq_sub]
    exact p.depth

omit [ActAPI] in
lemma reduced_lip [ReadAPI] (g : Good H w) {T} (ht : 0 ≤ T)
    (y : State H ((A.prod N).prod M)) :
    |reduced T z - reduced T y| ≤ dist z y := by
  obtain ⟨p, hp⟩ := ReadAPI.reduced_ok g ht M
  have := p.lip z y
  rwa [hp,Real.dist_eq] at this

lemma pinch_match [ReadAPI] (g : Good H w)
    (hc : 0 ≤ c) (hh : 0 < h) (hm : 100 ≤ μ) (hc' : c ≤ μ^51) (ht : 0 ≤ t)
    (y : State H ((A.prod N).prod M))
    (rz : reduced (c*h) z ≤ 2 * μ * (c*h) * √w)
    (ry : reduced (c*h) y ≤ 2 * μ * (c*h) * √w)
    (p : Pinch μ w h t z y) :
    Matched (wind H A N M c) w (dyeGoal μ * h * t) z y where
  sq := by
    refine (pow_le_pow_left₀ dist_nonneg p.gap 2).trans ?_
    growth [g.pos,hh,hm,ht]
  buse := by
    have hT := mul_nonneg hc hh.le
    have eq :
        h * (wind H A N M c).dir.busemann z y =
          (reduced (c*h) z - reduced (c*h) y) * (reduced (c*h) z + reduced (c*h) y)
          - (dist z 0^2 - dist y 0^2) + (c*h) * (lon z - lon y) := by
      rw [← Tits.busemann_sub _ 0,wind_buse y (c*h) hc,wind_buse z (c*h) hc]
      linear_combination ActAPI.reduced_sq hT y - ActAPI.reduced_sq hT z
    apply le_of_mul_le_mul_left _ hh
    rw [show ∀ r, h*|r| = |h*r| from fun _ => by rw [abs_mul, abs_of_pos hh],eq]
    have rs : 0 ≤ reduced (c*h) z + reduced (c*h) y :=
      add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
    refine (abs_add_le ..).trans ?_
    refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
    rw [abs_mul, abs_mul (c*h), abs_of_nonneg rs, abs_of_nonneg hT]
    have d := (reduced_lip z g hT y).trans p.gap
    refine (add_le_add
      (add_le_add (mul_le_mul d (add_le_add rz ry) rs ((abs_nonneg _).trans d)) p.depth)
      (mul_le_mul_of_nonneg_left p.height hT)).trans ?_
    growth [g.pos,hc,hh,hm,hc',ht]

variable {P : Pool} {i : Ink P H} {ι B : Type} [Fintype ι] [AddCommGroup B] [Finite B]
    {D : ALab finiteKit} {m : Msg ι B M} {J : Mark ι B D}

/-- Tiny deficit and reasonable reduced coordinate. -/
structure Dose (μ w : ℝ) (m : Msg ι B M) (J : Mark ι B D) (T : ℝ)
    (x : State H D.lab) : Prop extends OK w m J T x where
  fee : cost m J T x ≤ trialGoal μ * T * w
  red : red m J T x ≤ μ * T * √w

/-- One trial and its fixed hardware work across all positions. -/
lemma dye_compress [FiniteAPI] [ReadAPI]
    (hm : 100 ≤ μ) (hc : 0 ≤ c) (hc' : c ≤ μ^51)
    {v : P.X → State H D.lab} (hv : i.bright v)
    (dose : ∀ x, P.active x → Dose μ w m J (c * P.H x) (v x))
    (pinch : ∀ t x y, P.tiny t x y → Pinch μ w (P.H x) t (v x) (v y)) :
    Dye i c w (dyeGoal μ) (fun x => compress m J (c * P.H x) (v x)) := by
  have hμ : 0 < μ := by linarith
  obtain ⟨x₀,h₀⟩ := P.exists_pair
  have d := dose x₀ h₀
  have := d.good.split
  have laws := FiniteAPI.trials d.msg d.mark
  obtain ⟨δ,hδ,unif⟩ := laws.uniform (ε := trialGoal μ) (by unfold trialGoal; positivity)
  obtain ⟨r,hr,hfull⟩ := laws.full hδ
  obtain ⟨L,b,e,column⟩ := hr.column d.good d.mark
  let u x := r.input m J (c * P.H x) (v x)
  have col x (hx : P.active x) : push e (u x) = v x ⊗ₑ b.point (c * P.H x) :=
    column _ _ (dose x hx).caps
  have hw := d.good.pos
  have red' x (hx : P.active x) :
      reduced (c * P.H x) (u x) ≤ 2 * μ * (c * P.H x) * √w := by
    have err := (unif r hr d.good (dose x hx).caps).2.1
    refine le_trans (sub_le_iff_le_add.mp ((le_abs_self _).trans err)) ?_
    have hd := (dose x hx).red
    have : trialGoal μ * (c * P.H x) * √w ≤ μ * (c * P.H x) * √w := by
      growth [hm,hc,P.pos hx,hw]
    linear_combination this + hd
  refine ⟨_,_,u, ?_, ?_, ?_⟩
  · refine i.congr ?_ (i.gate e.symm (i.pair hv (i.beam (b.scale c))))
    intro x hx
    simp only [RayBeam.scale,abs_of_nonneg hc, ← col x hx,push_symm_push]
  · intro x hx
    obtain ⟨he, -, hd⟩ := unif r hr d.good (dose x hx).caps
    refine heat_est _ hc (P.pos hx) _ (ActAPI.activation _ _ ?_) hw hm hc' ?_ he
    · exact (FiniteAPI.stages
        ⟨d.good,r.msg_valid d.msg,r.mark_valid d.mark,(dose x hx).caps⟩ hr.valid).ready hfull
    · linear_combination (le_abs_self _).trans hd + (dose x hx).fee
  · intro t x y ht
    obtain ⟨hx,hy,hxy⟩ := P.tiny_level ht
    apply pinch_match _ d.good hc (P.pos hx) hm hc' (P.tiny_range ht).1 _ (red' x hx)
    · rw [← hxy]; exact red' y hy
    · exact (pinch _ _ _ ht).extend _ _ (col x hx) (by rw [← hxy]; exact col y hy)

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
