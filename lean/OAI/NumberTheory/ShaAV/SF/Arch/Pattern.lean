module

public import OAI.NumberTheory.ShaAV.SF.Arch.Test
public import OAI.NumberTheory.ShaAV.SF.Arch.Snap

/- Modified from ShaFiniteness.Arch.Pattern; see also credits in ShaFiniteness. -/

/-!
# Binning patterns

This describes the comparison readings geometrically. During a torsion
test, the position changes from `x` to `x + b • t` for a small integer
multiplicity `b`. After applying the recoding gate controlled by the grid
index, these positions are both given by `x + b • z` for the relevant
physical sampling point `z`. Thus measurements in a localization block
can all be compared to the same bin pattern.

An orbit property expresses uniformity at a specified grid level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Photon

open OAI.NumberTheory.RankCircuits

variable {dim d m D : ℕ}

/-- All translations of a position by a subgroup are achieved by gates. -/
structure OrbitV (h : m ∣ D) (x : TapeBits → GridV dim D) : Prop where
  loc : Local x
  move (q : GridV dim m) : ∃ g : Gate, ∀ w, x (g w) = x w + GridV.inc h q

lemma OrbitV.mono {h : d ∣ D} {x : TapeBits → GridV dim D} (hx : OrbitV h x) (g : m ∣ d) :
    OrbitV (g.trans h) x :=
  ⟨hx.loc, fun q => hx.move (GridV.inc g q)⟩

lemma autoGridV (e : Xtor dim ≃+ Xtor dim) (x : GridV dim D) : e x ∈ gridV dim D := by
  rw [mem_gridV, ← map_nsmul, GridV.val_killed, map_zero]

def projectV (e : Xtor dim ≃+ Xtor dim) : GridV dim D ≃+ GridV dim D where
  toFun x := ⟨e x, autoGridV e x⟩
  invFun x := ⟨e.symm x, autoGridV e.symm x⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv x := Subtype.ext (e.apply_symm_apply x)
  map_add' x y := Subtype.ext (e.map_add x y)

lemma project_valV (e : Xtor dim ≃+ Xtor dim) (x : GridV dim D) :
    (projectV e x : Xtor dim) = e x := rfl

lemma project_incV (e : Xtor dim ≃+ Xtor dim) (h : m ∣ D) (x : GridV dim m) :
    projectV e (GridV.inc h x) = GridV.inc h (projectV e x) := rfl

lemma OrbitV.projected {h : m ∣ D} {x : TapeBits → GridV dim D} (hx : OrbitV h x) (e : Xtor dim ≃+ Xtor dim) :
    OrbitV h (fun w => projectV e (x w)) where
  loc := by
    obtain ⟨I,hI⟩ := hx.loc
    exact ⟨I, fun _ _ hxy => congrArg (projectV e) (hI hxy)⟩
  move q := by
    obtain ⟨q,rfl⟩ := (projectV e).surjective q
    obtain ⟨g,hg⟩ := hx.move q
    exact ⟨g, fun w => by rw [hg, map_add, project_incV]⟩

/-- `d`: grid of the test; `m`: orbit grid used to control boundary
probabilities, can often take it to be the full grid `D`. -/
structure PatternV (dim : ℕ) (hd : d ∣ D) (hm : m ∣ D) where
  start : TapeBits → GridV dim D
  b : TapeBits → ℤ
  gate : GridV dim d → Gate
  orbit (z : GridV dim D) : OrbitV hm (fun w => start w + b w • z)
  action (q : GridV dim d) (w : TapeBits) :
    start ((gate q)⁻¹ w) = start w + b w • GridV.inc hd q
  keep (q : GridV dim d) (w : TapeBits) :
    b ((gate q)⁻¹ w) = b w

namespace PatternV

variable {hd : d ∣ D} {hm : m ∣ D} (p : PatternV dim hd hm)

def pos (z : GridV dim D) (w : TapeBits) : GridV dim D :=
  p.start w + p.b w • z

lemma pos_zero : p.pos 0 = p.start := by funext; simp [pos]

lemma gate_pos (z : GridV dim D) (q : GridV dim d) (w : TapeBits) :
    p.pos z ((p.gate q)⁻¹ w) = p.pos (GridV.inc hd q + z) w := by
  rw [pos, pos, p.action, p.keep, smul_add, add_assoc]

lemma start_orbit : OrbitV hm p.start := by
  rw [← pos_zero]
  exact p.orbit 0

lemma pos_dist (e : Xtor dim ≃+ Xtor dim) (z z' : GridV dim D) (w : TapeBits) :
    dist (projectV e (p.pos z w) : Xtor dim) (projectV e (p.pos z' w) : Xtor dim) ≤
      |(p.b w : ℝ)| * dist (e z) (e z') := by
  simp only [pos, project_valV, AddSubgroup.coe_add, AddSubgroup.coe_zsmul, map_add, map_zsmul,
    dist_add_left]
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub]
  exact norm_zsmul_le ..

end PatternV

variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]
variable (B : ArenaV u K) {M : Type} (l : LayoutV u M)

def centerV (w : TapeBits) : u.Grid u.D := B.iso (l.y w)

def offsetPosV (z : M → u.Grid u.D) (w : TapeBits) : u.Grid u.D :=
  centerV B l w + z (l.mark w)

lemma offset_orbitV (z : M → u.Grid u.D) :
    OrbitV (dvd_refl u.D) (offsetPosV B l z) where
  loc := by
    refine ⟨l.bits, fun x y h => ?_⟩
    have hy : l.y x = l.y y := l.y.dep (fun i hi => h i (Finset.mem_union_left _ hi))
    have hm : l.mark x = l.mark y := l.mark.dep (fun i hi => h i (Finset.mem_union_right _ hi))
    simp [offsetPosV, centerV, hy, hm]
  move q := by
    refine ⟨(l.shift (fun _ => B.iso.symm q))⁻¹, fun w => ?_⟩
    change _ = offsetPosV B l z w + q
    simp [offsetPosV, centerV, add_right_comm]

lemma center_orbitV : OrbitV (dvd_refl u.D) (centerV B l) := by
  have e : offsetPosV B l 0 = centerV B l := by funext; simp [offsetPosV]
  rw [← e]
  exact offset_orbitV ..

lemma center_shiftV (f : M → u.Γ) (w : TapeBits) :
    centerV B l ((l.shift f)⁻¹ w) = offsetPosV B l (fun m => B.iso (f m)) w := by
  rw [centerV, offsetPosV, centerV, l.y_inv_shift, map_add]

/-- Pattern for final tests on a marker-controlled shift. -/
def layoutPatternV (hd : d ∣ u.D) (β : M → ℤ) :
    PatternV u.dim hd (dvd_refl u.D) where
  start := centerV B l
  b w := β (l.mark w)
  gate := Jets.gatesV B l hd β
  orbit z := offset_orbitV B l (fun m => β m • z)
  action q w := by
    simp [Jets.gatesV, center_shiftV, offsetPosV, -zsmul_eq_mul]
  keep q w := by simp [Jets.gatesV]

lemma layout_posV (hd : d ∣ u.D) (β : M → ℤ) (t : u.Γ) (w : TapeBits) :
    (layoutPatternV B l hd β).pos (B.iso t) w =
      centerV B l ((l.shift (fun m => β m • t))⁻¹ w) := by
  simp [PatternV.pos, layoutPatternV, center_shiftV, offsetPosV, -zsmul_eq_mul]

end OAI.NumberTheory.ShaFiniteness.Photon
