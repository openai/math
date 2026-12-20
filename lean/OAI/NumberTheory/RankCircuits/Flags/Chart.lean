/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Via

/-!
# Charts for flag geometry
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}

namespace Obj.Flag
variable {V : C.Obj} {X Y : V.Flag}

/-- Flag values moderate at g. -/
def Fits (X : V.Flag) (g : Scale) := ∃ b, g.Mod b ∧ X.box b

theorem box.fits {b} (hx : X.box b) (mb : g.Mod b) : X.Fits g := ⟨_,mb,hx⟩

theorem Within.fits {a b} (hx : X.Within a b) (ma : g.Mod a) (mb : g.Mod b) : X.Fits g :=
  ⟨_,ma.neg.max mb,hx.mono (by trop) (by trop)⟩

@[simp] theorem fits_same (X : V.Flag) : X.Fits G :=
  let ⟨_,m,_,h⟩ := X.exists_box; ⟨_,m,h⟩

theorem Fits.up {g' : Scale} (h : X.Fits g) (l : g ≤ g') : X.Fits g' :=
  let ⟨b,m,k⟩ := h; ⟨b,by trop,k⟩

theorem Fits.bound (h : X.Fits g) : ∃ b, 0 ≤ b ∧ g.Mod b ∧ X.box b :=
  let ⟨_,m,k⟩ := h; ⟨_,le_max_left ..,g.mod_zero.max m,k.mono (le_max_right ..)⟩

variable {κ₁ : HX.Sig G} {D : HX G κ₁} {W : D.Obj}

theorem Fits.both {Z : W.Flag} (h : X.Fits g) (k : Z.Fits g) :
    ∃ b, 0 ≤ b ∧ g.Mod b ∧ X.box b ∧ Z.box b :=
  let ⟨_,n,m,x⟩ := h.bound
  let ⟨_,r,z⟩ := k
  ⟨_,n.trans (le_max_left ..),m.max r,x.mono (le_max_left ..),z.mono (le_max_right ..)⟩

theorem Fits.map (f : CutMap V W) (h : X.Fits g) : (f.map X).Fits g :=
  let ⟨_,m,x⟩ := h; ⟨_,m,x.map f⟩

theorem Fits.inf (h : X.Fits g) (k : Y.Fits g) : (X ⊓ Y).Fits g :=
  let ⟨_,_,m,x,y⟩ := h.both k; ⟨_,m,x.inf y⟩

theorem Fits.sup (h : X.Fits g) (k : Y.Fits g) : (X ⊔ Y).Fits g :=
  let ⟨_,_,m,x,y⟩ := h.both k; ⟨_,m,x.sup y⟩

theorem Fits.add (h : X.Fits g) (k : Y.Fits g) : (X + Y).Fits g :=
  let ⟨_,m,x⟩ := h; let ⟨_,r,y⟩ := k; ⟨_,m.add r,x.add y⟩

theorem Fits.seg (h : X.Fits g) (k : Y.Fits g) (t) : (X.seg Y t).Fits g :=
  let ⟨_,_,m,x,y⟩ := h.both k; ⟨_,m,x.seg y t⟩

variable {a : ℝˢ} {ma : G.Mod a}

theorem fits_const (m : g.Mod a) : (V.const a ma).Fits g :=
  Within.fits ((within_iff _ _ _ ma ma).mpr ⟨le_rfl,le_rfl⟩) m m

@[simp] theorem fits_zero : (0 : V.Flag).Fits g := fits_const g.mod_zero

theorem Fits.shift (h : X.Fits g) (m : g.Mod a) : (X.shift a ma).Fits g :=
  plus_const X ▸ h.add (fits_const m)

theorem Fits.scale (h : X.Fits g) (m : g.Mod a) : (X.scale a ma).Fits g :=
  let ⟨_,r,x⟩ := h; ⟨_,(m.max g.mod_zero).mul r,x.scale a ma⟩

theorem fits_clip (m : g.Mod a) (p : 0 ≤ a) : (X.clip a ma).Fits g :=
  (clip_box p).fits m

theorem Fits.feed (h : X.Fits g) {W : C.Obj} {Z : W.Flag} (k : Z.Fits g) (f) :
    (X.feed f Z).Fits g :=
  let ⟨_,_,m,x,z⟩ := h.both k; ⟨_,m,x.zip z⟩

end Obj.Flag

/-- A carrier viewed at scale g, with a unit for lengths. -/
@[ext] structure Chart (C : HX G κ) (g : Scale) where
  carrier : C.Obj
  unit : G.R
  pos : 0 < unit
  bounded : g.Mod (carrier.dim / unit).val
  le : g ≤ G

namespace Chart
attribute [trop_trigger unit] pos

abbrev space (C : HX G κ) : Space.{2} :=
  ((internalSpace Dyn.{1}).prod (C.zoneSpace.prod C.zoneSpace)).prod
    (internalSpace Dyn.{0}).witness

instance : Law (C.Chart g) (space C) := Law.pull fun v => (v.carrier,v.unit)
instance : AllLegal (C.Chart g) := ⟨fun v => legal_all (v.carrier,v.unit)⟩

@[legal] theorem legal_carrier : Legal (@carrier G κ C g) := by
  legal_intro I v hv
  exact hv.1

@[legal] theorem legal_unit : Legal (@unit G κ C g) := by
  legal_intro I v hv
  exact hv.2

@[legal] theorem legal_mk : Legal (@Chart.mk G κ C g) := by
  legal_intro I X hx d hd p hp b hb e he
  exact ⟨hx,hd⟩

variable (V : C.Chart g)

def obs : Obs G := ⟨g,V.le,V.unit,V.pos⟩

@[simp] theorem obs_q : V.obs.q = g := rfl
@[simp] theorem obs_unit : V.obs.unit = V.unit := rfl

@[trop_unfold] def rel (x : G.R) := x / V.unit

@[legal] theorem legal_rel : Legal (@rel G g κ C) := by
  unfold rel; simp only [div_eq_mul_inv]
  change Legal (fun (v : C.Chart g) x => x * Scale.invNZ v.unit v.pos.ne')
  legal

@[trop_unfold] abbrev Small (x : G.R) := g.Mod (V.rel x).val
@[trop_unfold] abbrev Tiny (x : G.R) := g.Tiny (V.rel x).val

@[trop_unfold] def read (x : G.R) := g.res (V.rel x).val
@[trop_unfold] def read' (x) (_ : V.Small x) := V.read x

@[legal] theorem legal_read' : Legal (@read' G g κ C) := by
  legal_intro I v hv x hx m hm
  obtain ⟨f,e⟩ := (show Legal (fun i => (v i).rel (x i)) by legal).approxRes
  exact plot_iff_legal.mpr (legal_of_approx (fun i => f i) (by legal)
    (fun i => by rtrop only [(v i).le,m i,e i]))

theorem small_dim : V.Small V.carrier.dim := V.bounded

theorem read_add {x y} (m : V.Small x) (n : V.Small y) :
    V.read (x+y) = V.read x + V.read y := by
  unfold read rel; rw [add_div,Scale.R.val_add]; exact Scale.res_add m n

theorem read_sub {x y} (m : V.Small x) (n : V.Small y) :
    V.read (x-y) = V.read x - V.read y := by
  unfold read rel; rw [sub_div,Scale.R.val_sub]; exact Scale.res_sub m n

theorem read_mono {x y} (m : V.Small x) (n : V.Small y) (h : x ≤ y) :
    V.read x ≤ V.read y := by
  have : V.rel x ≤ V.rel y := div_le_div_of_nonneg_right h V.pos.le
  rtrop

@[simp] theorem read_zero : V.read 0 = 0 := by rtrop

theorem read_eq_zero {x} (m : V.Small x) : V.read x = 0 ↔ V.Tiny x := by rtrop

theorem read_eq {x y} (m : V.Small x) (n : V.Small y) :
    V.read x = V.read y ↔ V.Tiny (x-y) := by
  rw [← sub_eq_zero,← V.read_sub m n,V.read_eq_zero (by rtrop)]

include V in
theorem up {a : ℝˢ} (m : g.Mod a) : G.Mod a := by rtrop [V.le]

variable {X Y : V.carrier.Flag}

theorem small_pair (hx : X.Fits g) (hy : Y.Fits g) : V.Small (X.pair Y) := by
  obtain ⟨_,n,m,x,y⟩ := hx.both hy
  rtrop [x.pair_bound y n (V.up m),V.small_dim,V.le]

theorem small_d₁ (hx : X.Fits g) (hy : Y.Fits g) : V.Small (X.d₁ Y) := by
  obtain ⟨_,_,m,x,y⟩ := hx.both hy
  rtrop [x.d₁_zero (V.up m), y.d₁_zero (V.up m), Y.d₁_comm 0,
    X.d₁_triangle 0 Y, X.d₁_nonneg Y,V.small_dim,V.le]

theorem small_over (hx : X.Fits g) (hy : Y.Fits g) : V.Small (X.over Y) := by
  rtrop [V.small_d₁ hx hy,X.over_nonneg Y,X.over_le_d₁ Y]

theorem small_tr (hx : X.Fits g) : V.Small X.tr := by
  have k := V.small_pair hx (Obj.Flag.fits_const (ma := G.mod_one) g.mod_one)
  simpa using k

end Chart
end OAI.NumberTheory.RankCircuits.HX
