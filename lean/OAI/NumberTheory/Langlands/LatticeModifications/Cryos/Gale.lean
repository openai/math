module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cryos.Chill
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Thrift

/-!
# Return of wage charges

Like Chill, but recording the second-speed comparison as well.
Charges χ at rank speed, h at faster speed. The camera, plate,
price... will be eligible also at faster speed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cryos

open Emission Supply PIT DG Lab Pair Illum

set_option autoImplicit false

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
  {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]

/-- Fuel precursor at a bare aperture.
The directions are over actor j; no HC is included here. -/
structure Bora (f : Starlight) (c : Seal.Mode) (A : f.S.Request)
    (F G : Face) (i : (f.S.theme I).Pad U) (j : TFun N f.H)
    (χ : (f.bare U F i.data c).C → ℂ) (h : I → (f.bare U F i.data c).C → ℂ) : Prop where
  bright : f.Bright
  lengths : AllLengths N
  greeting : Greeting j
  ring : ∃ p s, Loop.Ringing U f.y p s A F G
  fits : Loop.Fits A F G i
  beckons : Beckons (f.accel c A F G i) h χ
  admits (x : StarFinder f U F i.data c) {e : Spool f U} (k : Mount e x.focus)
    {z} (hz : z ∈ F.cone.tube) (a : I) :
    Calibration.Admits (k.invite j) ((f.bare U F i.data c).venue.P.price z) (h a)

/-- Bound on χ and all faster representatives. -/
structure Budgeted {C : TriCat.{0}} {ι : Type} {L : Lab ι}
    (P : L.Chart C) (χ : C → ℂ) (h : I → C → ℂ) (z : ι → ℂ) (r : ℝ) : Prop where
  cap (X) : ‖χ X‖ ≤ r * (P.price z).mass X
  hi (a X) : ‖h a X‖ ≤ r * (P.price z).mass X

def Gale (f : Starlight) (c : Seal.Mode) (A : f.S.Request)
    (F G : Face) (i : (f.S.theme I).Pad U) (j : TFun N f.H)
    (χ : (f.bare U F i.data c).C → ℂ) (n : ℕ) : Prop :=
  ∃ h, Bora f c A F G i j χ h ∧
    ∀ K, IsCompact K → K ⊆ F.cone.tube →
      ∃ r, 0 < r ∧ ∀ z ∈ K, ∀ t : ℝ, 1 ≤ t →
        Budgeted (f.bare U F i.data c).venue.P χ h (t • z) (r / t ^ n)

variable {f : Starlight} {c : Seal.Mode} {A : f.S.Request}
    {F G : Face} {i : (f.S.theme I).Pad U} {j : TFun N f.H}
    {χ : (f.bare U F i.data c).C → ℂ} {h : I → (f.bare U F i.data c).C → ℂ}
    {n : ℕ}

lemma Bora.frost [TensorMeasured N] [TimeLaw]
    (b : Bora f c A F G i j χ h) (hc : j.HC)
    (x : StarFinder f U F i.data c) {z} (hz : z ∈ F.cone.tube)
    {r} (hr : 0 < r) (cost : Budgeted (f.bare U F i.data c).venue.P χ h z r) :
    Frost x.focus χ z r where
  cap := cost.cap
  quotes := by
    intro _ k _ u l _ _ _ _ _ _ fits
    obtain ⟨_, _, ring⟩ := b.ring
    have := b.lengths
    exact (TimeLaw.accelerates b.bright ring b.fits x k u l hz fits).cquotes
      b.greeting hc hr (b.admits x k hz) cost.hi b.beckons

lemma Gale.chill [TensorMeasured N] [TimeLaw]
    (g : Gale f c A F G i j χ n) (hc : j.HC) (x : StarFinder f U F i.data c) :
    Chill x.focus χ n := by
  intro K hK k
  obtain ⟨_, b, costs⟩ := g
  obtain ⟨r, hr, m⟩ := costs K hK k
  refine ⟨_, hr, fun z hz t ht ↦ ?_⟩
  have tpos := one_pos.trans_le ht
  exact b.frost hc x (by
    rw [mem_tube, map_smul]
    exact (mem_tube.mp (k hz)).smul tpos) (by positivity) (m z hz t ht)

lemma Gale.thrift_re (g : Gale f c A F G i j χ n) :
    Thrift (f.bare U F i.data c).venue.P n (cr χ) := by
  intro K hc hk
  obtain ⟨_, _, costs⟩ := g
  obtain ⟨r, hr, s⟩ := costs K hc hk
  exact ⟨r, hr, fun z hz t ht X ↦
    (Complex.abs_re_le_norm _).trans ((s z hz t ht).cap X)⟩

lemma Gale.thrift_im (g : Gale f c A F G i j χ n) :
    Thrift (f.bare U F i.data c).venue.P n (ci χ) := by
  intro K hc hk
  obtain ⟨_, _, costs⟩ := g
  obtain ⟨r, hr, s⟩ := costs K hc hk
  exact ⟨r, hr, fun z hz t ht X ↦
    (Complex.abs_im_le_norm _).trans ((s z hz t ht).cap X)⟩

lemma Bora.smul (b : Bora f c A F G i j χ h) (r : ℝ) :
    Bora f c A F G i j (r • χ) (r • h) :=
  { b with
    beckons := fun Y X e ↦ (b.beckons Y X e).const_smul r
    admits := by
      intro x _ k z hz a
      obtain ⟨m, n⟩ := b.admits x k hz a
      constructor
      · simpa only [Pi.smul_apply, Complex.real_smul, Complex.re_ofReal_mul] using!
          (Calibration.dir _ _).smul_mem r m
      · simpa only [Pi.smul_apply, Complex.real_smul, Complex.im_ofReal_mul] using!
          (Calibration.dir _ _).smul_mem r n }

lemma Gale.smul (g : Gale f c A F G i j χ n) {r : ℝ} (hr : 0 < r) :
    Gale f c A F G i j (r • χ) n := by
  obtain ⟨h, b, costs⟩ := g
  refine ⟨_, b.smul r, fun K hc hk ↦ ?_⟩
  obtain ⟨L, hL, s⟩ := costs K hc hk
  refine ⟨_, mul_pos hr hL, fun z hz t ht ↦ ?_⟩
  specialize s z hz t ht
  constructor
  · intro X
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hr.le, mul_div_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (s.cap X) hr.le
  · intro a X
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hr.le, mul_div_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (s.hi a X) hr.le

/-- If χ returns with another invitation (as constant faster family),
we can use the costs from the original invitation. -/
lemma Gale.cloak (g : Gale f c A F G i j χ n)
    {N' : Ac.{0}} [Tensor N'] [Abel N'] [Measured N'] {j' : TFun N' f.H}
    (b : Bora f c A F G i j' χ (fun _ ↦ χ)) :
    Gale f c A F G i j' χ n := by
  obtain ⟨_, _, costs⟩ := g
  refine ⟨_, b, fun K hc hk ↦ ?_⟩
  obtain ⟨L, hL, s⟩ := costs K hc hk
  exact ⟨_, hL, fun z hz t ht ↦ ⟨(s z hz t ht).cap, fun _ ↦ (s z hz t ht).cap⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cryos
