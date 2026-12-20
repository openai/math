/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Show

/-!
# Operations on points
-/

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Chart
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}

open Obj

variable (V : C.Chart g)
variable {X Y Z T : V.carrier.Flag} {hx : X.Fits g} {hy : Y.Fits g}
  {hz : Z.Fits g} {ht : T.Fits g}

def rep (p : V.Point) := (V.show_surj p).choose

theorem repFits (p) : (V.rep p).Fits g := (V.show_surj p).choose_spec.choose

theorem show_rep (p) : V.showFlag (V.rep p) (V.repFits p) = p :=
  (V.show_surj p).choose_spec.choose_spec

private theorem tiny_rep (X : V.carrier.Flag) (hx : X.Fits g) :
    V.Tiny (X.d₁ (V.rep (V.showFlag X hx))) :=
  V.show_eq.mp (V.show_rep _).symm

@[no_expose] instance : Min V.Point :=
  ⟨fun p q => V.showFlag _ ((V.repFits p).inf (V.repFits q))⟩

private theorem show_inf_mono
    (h : V.showFlag X hx ≤ V.showFlag Y hy)
    (k : V.showFlag Z hz ≤ V.showFlag T ht) :
    V.showFlag _ (hx.inf hz) ≤ V.showFlag _ (hy.inf ht) := by
  rw [V.show_le] at h k ⊢
  rtrop only [h,k,X.over_inf_inf Y Z T,(X ⊓ Z).over_nonneg (Y ⊓ T)]

theorem show_inf (hx : X.Fits g) (hy : Y.Fits g) :
    V.showFlag (X ⊓ Y) (hx.inf hy) = V.showFlag X hx ⊓ V.showFlag Y hy :=
  le_antisymm
    (V.show_inf_mono (V.show_rep _).ge (V.show_rep _).ge)
    (V.show_inf_mono (V.show_rep _).le (V.show_rep _).le)

theorem legalPoint_inf : Legal (fun (v : C.Chart g) (p q : v.Point) => p ⊓ q) := by
  legal_intro I v hv p hp q hq
  obtain ⟨x,l,m,rfl⟩ := exists_showFlag hp.asLegal
  obtain ⟨y,l',m',rfl⟩ := exists_showFlag hq.asLegal
  simp only [← show_inf]; legal

@[no_expose] instance : Max V.Point :=
  ⟨fun p q => V.showFlag _ ((V.repFits p).sup (V.repFits q))⟩

private theorem show_sup_mono
    (h : V.showFlag X hx ≤ V.showFlag Y hy)
    (k : V.showFlag Z hz ≤ V.showFlag T ht) :
    V.showFlag _ (hx.sup hz) ≤ V.showFlag _ (hy.sup ht) := by
  rw [V.show_le] at h k ⊢
  rtrop only [h,k,X.over_sup_sup Y Z T,(X ⊔ Z).over_nonneg (Y ⊔ T)]

theorem show_sup (hx : X.Fits g) (hy : Y.Fits g) :
    V.showFlag (X ⊔ Y) (hx.sup hy) = V.showFlag X hx ⊔ V.showFlag Y hy :=
  le_antisymm
    (V.show_sup_mono (V.show_rep _).ge (V.show_rep _).ge)
    (V.show_sup_mono (V.show_rep _).le (V.show_rep _).le)

theorem legalPoint_sup : Legal (fun (v : C.Chart g) (p q : v.Point) => p ⊔ q) := by
  legal_intro I v hv p hp q hq
  obtain ⟨x,l,m,rfl⟩ := exists_showFlag hp.asLegal
  obtain ⟨y,l',m',rfl⟩ := exists_showFlag hq.asLegal
  simp only [← show_sup]; legal

@[no_expose] instance : Add V.Point :=
  ⟨fun p q => V.showFlag _ ((V.repFits p).add (V.repFits q))⟩

private theorem show_add_mono
    (h : V.showFlag X hx ≤ V.showFlag Y hy)
    (k : V.showFlag Z hz ≤ V.showFlag T ht) :
    V.showFlag _ (hx.add hz) ≤ V.showFlag _ (hy.add ht) := by
  rw [V.show_le] at h k ⊢
  rtrop only [h,k,X.over_add_add Y Z T,(X + Z).over_nonneg (Y + T)]

theorem show_add (hx : X.Fits g) (hy : Y.Fits g) :
    V.showFlag (X + Y) (hx.add hy) = V.showFlag X hx + V.showFlag Y hy :=
  le_antisymm
    (V.show_add_mono (V.show_rep _).ge (V.show_rep _).ge)
    (V.show_add_mono (V.show_rep _).le (V.show_rep _).le)

theorem legalPoint_add : Legal (fun (v : C.Chart g) (p q : v.Point) => p + q) := by
  legal_intro I v hv p hp q hq
  obtain ⟨x,l,m,rfl⟩ := exists_showFlag hp.asLegal
  obtain ⟨y,l',m',rfl⟩ := exists_showFlag hq.asLegal
  simp only [← show_add]; legal

instance : Lattice V.Point where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  le_sup_left p q := by
    rw [← V.show_rep p,← V.show_rep q,← show_sup]
    exact V.show_mono le_sup_left
  le_sup_right p q := by
    rw [← V.show_rep p,← V.show_rep q,← show_sup]
    exact V.show_mono le_sup_right
  inf_le_left p q := by
    rw [← V.show_rep p,← V.show_rep q,← show_inf]
    exact V.show_mono inf_le_left
  inf_le_right p q := by
    rw [← V.show_rep p,← V.show_rep q,← show_inf]
    exact V.show_mono inf_le_right
  sup_le := by
    intro p q r
    rw [← V.show_rep p,← V.show_rep q,← V.show_rep r,← show_sup]
    exact fun h k => (V.show_sup_mono h k).trans (V.show_mono (le_of_eq (sup_idem _)))
  le_inf := by
    intro p q r
    rw [← V.show_rep p,← V.show_rep q,← V.show_rep r,← show_inf]
    exact fun h k => le_trans (V.show_mono (inf_idem _).ge) (V.show_inf_mono h k)

theorem addPoint_mono {p q z t : V.Point} : p ≤ q → z ≤ t → p + z ≤ q + t := by
  rw [← V.show_rep p,← V.show_rep q,← V.show_rep z,← V.show_rep t,
      ← show_add, ← show_add]
  exact V.show_add_mono

def constant (a : g.R) :=
  V.showFlag (V.carrier.const a.val (V.up a.mod)) (Flag.fits_const a.mod)

theorem show_const {a : ℝˢ} (m : g.Mod a) {ma : G.Mod a} :
    V.showFlag (V.carrier.const a ma) (Flag.fits_const m) = V.constant (g.res a) := by
  rw [constant,V.show_eq,Flag.d₁_const]
  rtrop [V.le,V.small_dim]

theorem legalPoint_const : Legal (@constant G g κ C) := by
  legal_intro I v hv a ha
  obtain ⟨x,m,rfl⟩ := ha.asLegal.liftRes
  rw [funext fun i => ((v i).show_const (m i) (ma := (v i).up (m i))).symm]
  legal

@[no_expose] instance : SMul g.R V.Point := ⟨fun a p =>
  V.showFlag ((V.rep p).scale a.val (V.up a.mod)) ((V.repFits p).scale a.mod)⟩

private theorem tiny_scale_scale {a : ℝˢ} (m : g.Mod a) {ma : G.Mod a}
    (hx : X.Fits g) (e : V.Tiny (X.d₁ Y)) :
    V.Tiny ((X.scale a ma).d₁ (Y.scale (g.res a).val (V.up (g.res a).mod))) := by
  let b := g.res a
  have mb := V.up b.mod
  obtain ⟨_,_,n,x⟩ := hx.bound
  have k := (X.scale a ma).d₁_triangle (X.scale b.val mb) (Y.scale b.val mb)
  rw [Flag.d₁_scale] at k
  have l := x.d₁_scale_le (ma := ma) (mb := mb) (V.up n)
  unfold b at k l
  rtrop [V.le,V.small_dim,(X.scale a ma).d₁_nonneg (Y.scale (g.res a).val mb)]

theorem show_scale (hx : X.Fits g) {a : ℝˢ} (m : g.Mod a) {ma : G.Mod a} :
    V.showFlag (X.scale a ma) (hx.scale m) = g.res a • V.showFlag X hx :=
  V.show_eq.mpr (V.tiny_scale_scale m hx (V.tiny_rep X hx))

theorem legalPoint_smul : Legal (fun (v : C.Chart g) (a : g.R) (p : v.Point) => a • p) := by
  legal_intro I v hv a ha p hp
  obtain ⟨f,m,rfl⟩ := ha.asLegal.liftRes
  obtain ⟨x,l,n,rfl⟩ := exists_showFlag hp.asLegal
  rw [funext fun i => ((v i).show_scale (n i) (m i) (ma := (v i).up (m i))).symm]
  legal

end OAI.NumberTheory.RankCircuits.HX.Chart
