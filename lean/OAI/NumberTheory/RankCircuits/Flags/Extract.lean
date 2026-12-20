/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.GridCompact
public import OAI.NumberTheory.RankCircuits.Flags.Leakage
public import OAI.NumberTheory.RankCircuits.Flags.Mesh

/-!
# Extracting cut bounds

Uniform cut spacing converts integral bounds to pointwise bounds.
Also with no spacing, a variant for leakage between cuts at
slightly offset thresholds.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G}

namespace NSA.Grain

def MassFloor (s : Grain G) (d : G.R) := ∀ i, d ≤ s.mass i

theorem HasMesh.massFloor {s : Grain G} {a b d e} (h : s.HasMesh a b d e)
    (m : G.Mod d := by score_mod) : s.MassFloor (G.res d) :=
  fun i => by rw [mass_eq]; rtrop [h.lower i]

end NSA.Grain

namespace HX.Obj.Flag

variable {C : HX G κ} {κ₁ : HX.Sig G} {D : HX G κ₁} {V : C.Obj} {W : D.Obj} {T : C.Obj}
variable {s : Grain G} {d : G.R} {X : V.Flag} {Y : W.Flag} {Z : T.Flag}

/-- Note neither sign nor positivity of d is required. -/
theorem On.mass_le_cross (hx : X.On s) (hy : Y.On s) (floor : s.MassFloor d)
    (h : V.Sub → W.Sub → G.R) (top : h ⊤ ⊤ = 0) (bot : h ⊥ ⊥ = 0)
    (p : ∀ t, 0 ≤ h (X.cut t) (Y.cut t))
    (t : ℝˢ) (l : Legal h := by legal) :
    d * h (X.cut t) (Y.cut t) ≤ X.cross Y h := by
  rw [hx.cross hy h l,top,bot,mul_zero,mul_zero,sub_zero,zero_add]
  have pos (i) := mul_nonneg (s.mass_nonneg i) (p (s.right i))
  rcases s.cases t with lo | hi | ⟨i,k⟩
  · rw [hx.low lo,hy.low lo,top,mul_zero]; focus_sum; exact pos
  · rw [hx.high hi,hy.high hi,bot,mul_zero]; focus_sum; exact pos
  · rw [hx.cell k,hy.cell k]
    exact (mul_le_mul_of_nonneg_right (floor i) (p _)).trans
      (Scale.single_le_sum (by legal) pos i)

theorem On.mass_le_over {Y : V.Flag} (hx : X.On s) (hy : Y.On s) (floor : s.MassFloor d)
    (t : ℝˢ) : d * (X.cut t).leak (Y.cut t) ≤ X.over Y :=
  hx.mass_le_cross hy floor Sub.leak (by simp) (by simp) (fun _ => Sub.leak_nonneg ..) _

theorem On.mass_le_leak (hx : X.On s) (hz : Z.On s) (floor : s.MassFloor d)
    (f : V ⟶ₕ T) (t : ℝˢ) :
    d * (f.image (X.cut t)).leak (Z.cut t) ≤ X.leak f Z :=
  hx.mass_le_cross hz floor (fun x z => (f.image x).leak z)
    (by simp) (by simp) (fun _ => Sub.leak_nonneg ..) _

/-- Extract a bound at a cut on a cell. The cost h may be bounded
below by a negative k; account separately for endpoint costs.
For t outside, use `On.low`, `On.high`. -/
theorem On.mass_le_lift (hx : X.On s) (floor : s.MassFloor d)
    (h : V.Sub → G.R) (k : G.R) (p : ∀ t, s.Inside t → k ≤ h (X.cut t))
    {t : ℝˢ} (ht : s.Inside t) (l : Legal h := by legal) :
    d * (h (X.cut t)-k) ≤
      X.lift h - (G.res s.lo * h ⊤ - G.res s.hi * h ⊥) -
      (G.res s.hi - G.res s.lo) * k := by
  obtain ⟨i,hi⟩ := ht.exists_has
  rw [hx.within.lift s.lo_le_hi h,add_sub_cancel_left]
  refine (mul_le_mul_of_nonneg_right (floor i) (sub_nonneg.mpr (p _ ht))).trans ?_
  rw [Grain.mass, ← lineInt_const (ma := s.left_mod i) (mb := s.right_mod i)
      (s.left_lt_right i).le,
      ← lineInt_const (ma := s.lo_mod) (mb := s.hi_mod) s.lo_le_hi]
  layer u
  split
  · next e =>
      have eu : s.Has i u := e
      rw [ite_eq_left (by exact eu.inside),ite_eq_left (by exact eu.inside),hx.cell hi,hx.cell eu]
  · split
    · exact sub_nonneg.mpr (p _ ‹_›)
    · simp

theorem cut_le_over (X Y : V.Flag) (a b)
    (ma : G.Mod a := by score_mod) (mb : G.Mod b := by score_mod) :
    max (G.res b-G.res a) 0 * (X.cut b).leak (Y.cut a) ≤ X.over Y := by
  rw [← Piece.integral_pulse _ _ ma mb]
  layer t
  split
  · next h =>
      exact (Sub.leak_mono_left (X.antitone h.2) _).trans
        (Sub.leak_anti_right _ (Y.antitone h.1.le))
  · exact Sub.leak_nonneg ..

theorem cut_le_leak (X : V.Flag) (f : V ⟶ₕ T) (Z : T.Flag) (a b)
    (ma : G.Mod a := by score_mod) (mb : G.Mod b := by score_mod) :
    max (G.res b-G.res a) 0 * (f.image (X.cut b)).leak (Z.cut a) ≤ X.leak f Z := by
  rw [← Piece.integral_pulse _ _ ma mb]
  layer t
  split
  · next h =>
      exact (Sub.leak_mono_left (f.image_mono (X.antitone h.2)) _).trans
        (Sub.leak_anti_right _ (Z.antitone h.1.le))
  · exact Sub.leak_nonneg ..

end HX.Obj.Flag
end OAI.NumberTheory.RankCircuits
