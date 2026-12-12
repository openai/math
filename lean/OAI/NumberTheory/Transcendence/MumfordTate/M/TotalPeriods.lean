module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Describes
public import OAI.NumberTheory.Transcendence.MumfordTate.M.BundleBC
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Prepared
public import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodOps

/-!
# Periods in a global frame

We use a frame over the punctured line, giving comparison with
any fiber, and show compatibility with monodromy and with changes of
frame. If the frame comes from the affine chart we have `Describes`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Polynomial Module Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Setup

open Betti Curves

attribute [local irreducible] LogFam.DR Cell.coh

private theorem bc [Geo.Comparison] : Cell.Frames.PeriodBC :=
  ⟨fun X s i => X.isBC_period s i⟩

attribute [local instance] bc

variable (S : Setup)
variable {K : Type} [Field K] [Algebra ℚ K] {s : K →+* ℂ} {x : K} {z : S.base.plane}

abbrev TotalFrame := Basis S.indices S.R S.Total

variable [Geo.Comparison] [NcfFacts] [StiffGeometry]

def atFrame (e : S.TotalFrame) (hx : s x = (z : ℂ)) (γ : πpath S.base.anchor z) :
    S.Frames s x :=
  ⟨S.atBasis s x hx γ, (S.fiberD_isBC s x (S.on_point hx)).basis e⟩

variable (e : S.TotalFrame)

lemma atFrame_d (hx : s x = (z : ℂ)) (γ : πpath S.base.anchor z) (i) :
    (S.atFrame e hx γ).d i = S.fiberD x (S.on_point hx) (e i) :=
  (S.fiberD_isBC s x (S.on_point hx)).basis_apply ..

abbrev complexFrame (γ : πpath S.base.anchor z) : S.Frames (RingHom.id ℂ) (z : ℂ) :=
  S.atFrame e rfl γ

def periods : S.ComparisonData :=
  ⟨fun γ => (S.complexFrame e γ).period⟩

def both (z : S.base.plane) :
    S.Total →ₛₗ[S.ev (z : ℂ) (S.on_complex z)] S.B (.id _) (z : ℂ) ℂ :=
  ((S.atPt (z : ℂ)).period (.id _) S.r).comp (S.fiberD _ _)

lemma frame_dc (γ : πpath S.base.anchor z) (i) :
    (S.complexFrame e γ).dc i = S.both z (e i) := by
  rw [Cell.Frames.dc, complexFrame, atFrame_d]
  rfl

lemma atFrame_bc (hx : s x = (z : ℂ)) (γ : πpath S.base.anchor z) (i) :
    (S.atFrame e hx γ).bc i = S.walk ℂ s x hx γ (S.hereCoeff ℚ ℂ (S.b i)) := by
  change S.coeff s x ℚ ℂ (S.atBasis s x hx γ i) = _
  rw [atBasis_apply, Stage.coeff_walk]

theorem atFrame_period (hx : s x = (z : ℂ)) (γ : πpath S.base.anchor z) :
    (S.atFrame e hx γ).period = S.periods e γ := by
  have pt : (Sp.map s).pt (Sp.pt (.id _)) = Sp.pt s := by simp
  symm
  apply Units.ext
  refine (S.complexFrame e γ).expresses_period.unique
    (((S.atFrame e hx γ).expresses_period.map ((S.change s hx).pullB ℂ S.r pt)).congr
      (fun i => ?_) (fun i => ?_)) (S.complexFrame e γ).formsBasis_dc.linearIndependent
  · rw [atFrame_bc, S.change_walk ℂ hx (t := RingHom.id _) rfl s hx pt,
      complexFrame, atFrame_bc]
  · rw [complexFrame, Cell.Frames.dc, Cell.Frames.dc,
      ← Cell.Along.period_pullD _ (RingHom.id_comp s), atFrame_d, atFrame_d,
      S.change_fiberD s hx _ (S.on_complex z)]

/-- Change frame via an expression over the punctured line. -/
theorem periods_transform (e' : S.TotalFrame) {G : Matrix S.indices S.indices S.R}
    (h : Expresses G e e') (γ : πpath S.base.anchor z) :
    (S.periods e' γ).val = G.map (S.ev (z : ℂ) (S.on_complex z)) * (S.periods e γ).val :=
  (S.complexFrame e' γ).expresses_period.unique
    ((S.complexFrame e γ).expresses_period.trans
      ((h.mapₛₗ (S.both z)).congr
        (fun i => (S.frame_dc e γ i).symm) (fun i => (S.frame_dc e' γ i).symm)) |>.congr_left (fun i =>
        (S.atFrame_bc e _ γ i).trans (S.atFrame_bc e' _ γ i).symm))
    (S.complexFrame e' γ).formsBasis_dc.linearIndependent

theorem periods_mon (h : S.Prepared) (p : S.base.Loop) (γ : πpath S.base.anchor z) :
    S.periods e (p.trans γ) = S.periods e γ * S.P.monC p := by
  have hq : Expresses (S.P.monQ p).val (S.complexFrame e (p.trans γ)).b (S.complexFrame e γ).b := by
    apply (Expresses.basis_iff _).mpr
    exact (h.atBasis_toMatrix (s := RingHom.id ℂ) (x := z) rfl γ p).symm
  have hc : Expresses (S.P.monC p).val (S.complexFrame e (p.trans γ)).bc (S.complexFrame e γ).bc := by
    have me : (S.P.monC p).val = (S.P.monQ p).val.map (algebraMap ℚ ℂ) :=
      Matrix.ext fun i j => DFunLike.congr_fun (Subsingleton.elim (algebraMap ℤ ℂ)
        ((algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ))) ((S.P.mon p).val i j)
    rw [me]
    let f : S.B (.id _) (z : ℂ) ℚ →ₛₗ[algebraMap ℚ ℂ] S.B (.id _) (z : ℂ) ℂ :=
      { S.coeff (.id _) (z : ℂ) ℚ ℂ with
        map_smul' := fun a x =>
          ((S.coeff (.id _) (z : ℂ) ℚ ℂ).map_smul a x).trans (IsScalarTower.algebraMap_smul ℂ a _).symm }
    exact hq.mapₛₗ f
  refine Units.ext ((S.complexFrame e (p.trans γ)).expresses_period.unique
    ((hc.trans (S.complexFrame e γ).expresses_period).congr_right fun i => ?_)
    (S.complexFrame e (p.trans γ)).formsBasis_dc.linearIndependent)
  rw [frame_dc, frame_dc]

/-! ### Chart frames -/

variable {c : S.Chart}

/-- Restrict a chart frame to the ordinary locus. -/
def restrict (c' : S.Lift c) (b : S.Frame c S.indices) : S.TotalFrame :=
  (S.rat_isBC c' (S.freeBC _)).basis b

omit [Geo.Comparison] [StiffGeometry] in
lemma restrict_apply (c' : S.Lift c) (b : S.Frame c S.indices) (i) :
    S.restrict c' b i = S.rat c' (b i) :=
  (S.rat_isBC c' (S.freeBC _)).basis_apply ..

lemma restrict_d (c' : S.Lift c) (b : S.Frame c S.indices)
    (hx : s x = (z : ℂ)) {t : K} (ht : S.At c x t)
    (γ : πpath S.base.anchor z) (i) :
    (S.atFrame (S.restrict c' b) hx γ).d i =
      S.placeD (S.on_point hx) ht (b i) := by
  rw [atFrame_d, restrict_apply, S.fiberD_rat c' _ ht]

lemma describes (b : S.AffFrame) :
    S.Describes b (S.periods (S.restrict S.first b)) :=
  fun hx γ => ⟨S.atFrame _ hx γ, rfl, S.restrict_d S.first b hx (S.at_aff _) γ,
    S.atFrame_period ..⟩

omit [StiffGeometry] in
lemma exists_frame (c' : S.Lift c) : Nonempty (S.Frame c S.indices) := by
  obtain ⟨n, ⟨b⟩⟩ := NcfLine.UniformChart.exists_fin_basis (S.freeBC c) S.r
  let f := algebraMap ℚ ℂ
  let d := (S.placeD_isBC f S.here (c'.locate _ S.here)).basis b
  let hd := ((S.atPt S.a).isBC_period f S.r).basis d
  let hb := (S.atPt S.a).castBasis (Sp.pt f) S.r ℚ ℂ S.b
  exact ⟨b.reindex (hd.indexEquiv hb)⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M.Setup
