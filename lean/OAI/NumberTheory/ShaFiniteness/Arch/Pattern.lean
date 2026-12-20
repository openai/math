module

public import OAI.NumberTheory.ShaFiniteness.Arch.Test
public import OAI.NumberTheory.ShaFiniteness.Arch.Snap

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

open OAI.NumberTheory.RankCircuits EC

variable {d m D : ℕ}

/-- All translations of a position by a subgroup are achieved by gates. -/
structure Orbit (h : m ∣ D) (x : TapeBits → Grid D) : Prop where
  loc : Local x
  move (q : Grid m) : ∃ g : Gate, ∀ w, x (g w) = x w + Grid.inc h q

lemma Orbit.mono {h : d ∣ D} {x : TapeBits → Grid D} (hx : Orbit h x) (g : m ∣ d) :
    Orbit (g.trans h) x :=
  ⟨hx.loc, fun q => hx.move (Grid.inc g q)⟩

lemma autoGrid (e : Pt ≃+ Pt) (x : Grid D) : e x ∈ grid D := by
  rw [mem_grid, ← map_nsmul, Grid.val_killed, map_zero]

def project (e : Pt ≃+ Pt) : Grid D ≃+ Grid D where
  toFun x := ⟨e x, autoGrid e x⟩
  invFun x := ⟨e.symm x, autoGrid e.symm x⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv x := Subtype.ext (e.apply_symm_apply x)
  map_add' x y := Subtype.ext (e.map_add x y)

lemma project_val (e : Pt ≃+ Pt) (x : Grid D) :
    (project e x : Pt) = e x := rfl

lemma project_inc (e : Pt ≃+ Pt) (h : m ∣ D) (x : Grid m) :
    project e (Grid.inc h x) = Grid.inc h (project e x) := rfl

lemma Orbit.projected {h : m ∣ D} {x : TapeBits → Grid D} (hx : Orbit h x) (e : Pt ≃+ Pt) :
    Orbit h (fun w => project e (x w)) where
  loc := by
    obtain ⟨I,hI⟩ := hx.loc
    exact ⟨I, fun _ _ hxy => congrArg (project e) (hI hxy)⟩
  move q := by
    obtain ⟨q,rfl⟩ := (project e).surjective q
    obtain ⟨g,hg⟩ := hx.move q
    exact ⟨g, fun w => by rw [hg, map_add, project_inc]⟩

/-- `d`: grid of the test; `m`: orbit grid used to control boundary
probabilities, can often take it to be the full grid `D`. -/
structure Pattern (hd : d ∣ D) (hm : m ∣ D) where
  start : TapeBits → Grid D
  b : TapeBits → ℤ
  gate : Grid d → Gate
  orbit (z : Grid D) : Orbit hm (fun w => start w + b w • z)
  action (q : Grid d) (w : TapeBits) :
    start ((gate q)⁻¹ w) = start w + b w • Grid.inc hd q
  keep (q : Grid d) (w : TapeBits) :
    b ((gate q)⁻¹ w) = b w

namespace Pattern

variable {hd : d ∣ D} {hm : m ∣ D} (p : Pattern hd hm)

def pos (z : Grid D) (w : TapeBits) : Grid D :=
  p.start w + p.b w • z

lemma pos_zero : p.pos 0 = p.start := by funext; simp [pos]

lemma gate_pos (z : Grid D) (q : Grid d) (w : TapeBits) :
    p.pos z ((p.gate q)⁻¹ w) = p.pos (Grid.inc hd q + z) w := by
  rw [pos, pos, p.action, p.keep, smul_add, add_assoc]

lemma start_orbit : Orbit hm p.start := by
  rw [← pos_zero]
  exact p.orbit 0

lemma pos_dist (e : Pt ≃+ Pt) (z z' : Grid D) (w : TapeBits) :
    dist (project e (p.pos z w) : Pt) (project e (p.pos z' w) : Pt) ≤
      |(p.b w : ℝ)| * dist (e z) (e z') := by
  simp only [pos, project_val, AddSubgroup.coe_add, AddSubgroup.coe_zsmul, map_add, map_zsmul,
    dist_add_left]
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub]
  exact norm_zsmul_le ..

end Pattern

variable {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]
variable (B : Arena E u K) {M : Type} (l : Layout u M)

def center (w : TapeBits) : Grid u.D := B.iso (l.y w)

def offsetPos (z : M → Grid u.D) (w : TapeBits) : Grid u.D :=
  center B l w + z (l.mark w)

lemma offset_orbit (z : M → Grid u.D) :
    Orbit (dvd_refl u.D) (offsetPos B l z) where
  loc := by
    refine ⟨l.bits, fun x y h => ?_⟩
    have hy : l.y x = l.y y := l.y.dep (fun i hi => h i (Finset.mem_union_left _ hi))
    have hm : l.mark x = l.mark y := l.mark.dep (fun i hi => h i (Finset.mem_union_right _ hi))
    simp [offsetPos, center, hy, hm]
  move q := by
    refine ⟨(l.shift (fun _ => B.iso.symm q))⁻¹, fun w => ?_⟩
    change _ = offsetPos B l z w + q
    simp [offsetPos, center, add_right_comm]

lemma center_orbit : Orbit (dvd_refl u.D) (center B l) := by
  have e : offsetPos B l 0 = center B l := by funext; simp [offsetPos]
  rw [← e]
  exact offset_orbit ..

lemma center_shift (f : M → u.Γ) (w : TapeBits) :
    center B l ((l.shift f)⁻¹ w) = offsetPos B l (fun m => B.iso (f m)) w := by
  rw [center, offsetPos, center, l.y_inv_shift, map_add]

/-- Pattern for final tests on a marker-controlled shift. -/
def layoutPattern (hd : d ∣ u.D) (β : M → ℤ) :
    Pattern hd (dvd_refl u.D) where
  start := center B l
  b w := β (l.mark w)
  gate := Jets.gates B l hd β
  orbit z := offset_orbit B l (fun m => β m • z)
  action q w := by
    simp [Jets.gates, center_shift, offsetPos, -zsmul_eq_mul]
  keep q w := by simp [Jets.gates]

lemma layout_pos (hd : d ∣ u.D) (β : M → ℤ) (t : u.Γ) (w : TapeBits) :
    (layoutPattern B l hd β).pos (B.iso t) w =
      center B l ((l.shift (fun m => β m • t))⁻¹ w) := by
  simp [Pattern.pos, layoutPattern, center_shift, offsetPos, -zsmul_eq_mul]

end OAI.NumberTheory.ShaFiniteness.Photon
