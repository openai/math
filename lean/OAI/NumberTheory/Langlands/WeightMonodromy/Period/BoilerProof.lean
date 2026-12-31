module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Boiler
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Volume.Boiler.BoilerFront
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Binder.BinderUnit
import OAI.NumberTheory.Langlands.EN.Socket.View

/-!
# Heat criterion on period readings
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Volume

open EN _root_.Filter PageMatrix Nozzle Loom

variable {r : Run} {b : Bay r} {u : ℕ → PosReal} {v : b.Volume u}

private abbrev spool (v : b.Volume u) (L θ) := blank r.C (v.book L θ)
private abbrev plainSpool (v : b.Volume u) (L θ) := blank r.C (v.subbook L θ)
private abbrev f (v : b.Volume u) := v.binder.ink.post.proj

section
variable (v) (L : PosReal) (θ : r.Ship)

private lemma striped {i j : Type} (x : Matrix i j r.Stripe) :
    Plain v.f (x.map v.binder.stripe) :=
  Plain.mk fun _ _ => v.binder.proj_stripe _

private lemma cpos {i : Type} [Fintype i] [DecidableEq i]
    {x : Matrix r.C.I i v.R} {w : Matrix i r.C.I v.R}
    (h : w * x = 1) (p : Plain v.f x) :
    (v.subbook L θ).cpos x = (v.book L θ).cpos x := by
  rw [(v.subbook L θ).cpos_split h]
  change (v.book L θ).pos ((x*w).map v.f) = _
  have k : w.map v.f * x = 1 := by
    calc
      _ = w.map v.f * x.map v.f := by rw [p]
      _ = _ := by rw [← Matrix.map_mul,h]; exact Plain.one
  rw [Matrix.map_mul,p,(v.book L θ).cpos_split k]

private lemma cpos_inc_mul {i : Type} [Fintype i] [DecidableEq i]
    (j : r.C.Tags ↪ r.C.I)
    {x : Matrix r.C.Tags i v.R} {w : Matrix i r.C.Tags v.R}
    (h : w * x = 1) (p : Plain v.f x) :
    (v.subbook L θ).cpos (inc j * x) = (v.book L θ).cpos (inc j * x) := by
  apply cpos (w := w * prj j) _ _ _ _ ((Plain.inc _).mul p)
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (prj _),prj_inc, Matrix.one_mul,h]

private lemma plus (j : r.C.Tags ↪ r.C.I) :
    (v.plainSpool L θ).plus j = (v.spool L θ).plus j :=
  cpos v L θ (prj_inc _) (.inc _)

private lemma stencil (P : Matrix r.C.Tags r.C.Tags r.Stripe) :
    (v.plainSpool L θ).stencil (P.map v.binder.stripe) =
      (v.spool L θ).stencil (P.map v.binder.stripe) :=
  cpos v L θ (stencil_split r.C _) (.add (.inc _) (.mul (.inc _) (v.striped _)))

private lemma ker (T : (Matrix r.C.Tags r.C.Tags v.R)ˣ)
    (h : Plain v.f (T : Matrix r.C.Tags r.C.Tags v.R)) :
    (v.plainSpool L θ).ker T = (v.spool L θ).ker T :=
  cpos_inc_mul v L θ _ (tail_split r.C T) (.mul h.unit_inv (.inc _))

private abbrev col (c) := (Run.Stripe.column r c).map v.binder.stripe

set_option backward.isDefEq.respectTransparency.types false in
private lemma proj_col (c) : prj (R := v.R) (cell (0:r.C.Tags)) * (v.col c) = 1 := by
  ext ⟨⟩ ⟨⟩
  simp [prj,cell,col,Run.Stripe.column,Matrix.mul_apply,Matrix.one_apply]

private lemma thread (c) : (v.plainSpool L θ).thread (v.col c) =
    (v.spool L θ).thread (v.col c) :=
  cpos_inc_mul v L θ _ (v.proj_col c) (v.striped _)
end

namespace Boiler

variable {K : LabelKit} {G : Geo K} [Env] [Control G] [Split G] {A : ALab K}
  {S : Socket G} {wire : S.plan.Wire A}
  (B : v.Boiler S wire)

include B

private lemma normalized (L θ) : (v.subbook L θ).Normalized := by
  intro i
  change (v.book L θ).rk (Matrix.map _ v.f) = 1
  simpa using B.norm L θ i

set_option backward.isDefEq.respectTransparency.types false in
private lemma left (L θ) {D : ℝ} (hD : 1 ≤ D)
    {P T : Matrix r.C.Tags r.C.Tags r.Stripe} {c}
    (he : Run.Stripe.Emission r (r.fuel b.W₁ u) P T c)
    (T' : (Matrix r.C.Tags r.C.Tags v.R)ˣ)
    (hT : T.map v.binder.stripe = (T' : Matrix r.C.Tags r.C.Tags v.R)) :
    (v.spool L θ).BoilsLeft D (dilate L (b.sky ⟨u,L⟩))
      (P.map v.binder.stripe) T' (v.col c) := by
  rw [BoilsLeft, ← plus, ← stencil, ← ker v L θ T' (hT ▸ v.striped _), ← thread]
  let π := prj (R := v.R) (PageMatrix.cell (0 : r.C.Tags))
  have hc : π * v.col c = 1 := v.proj_col c
  have fit : (B.front 1).Fits (P.map v.binder.stripe)
      (v.col c * π * (T' : Matrix r.C.Tags r.C.Tags v.R)) := by
    rw [← hT, Matrix.mul_assoc]
    refine B.fits le_rfl _ _ fun i j => ⟨_,he.nil i j,?_⟩
    simp [Matrix.mul_apply,col,π,prj,PageMatrix.cell,Matrix.one_apply]
  have idp : IsIdempotentElem (zone r.C.auxIn + box r.C.auxTag (v.col c * π)) := by
    exact ((apart _).orth.symm.of_sub (box_sub _ (idem_of_split hc))).symm.add
  apply Nozzle.left (v.plainSpool L θ) (B.stove L θ) (B.normalized L θ) (zero_le_one.trans hD)
    _ T' (v.col c) π hc
  · change B.pole _ _ ≤ B.pole _ _
    rw [B.via_patch _ le_rfl,B.via_patch _ le_rfl,S.view_le_view]
    intro x hx
    exact (B.mem_patch (stencil_idem ..) _ _).mpr ((B.front 1).low fit
      ((B.mem_patch (tail_sub ..).left _ _).mp hx))
  · change B.pole _ _ ≤ B.pole _ _
    rw [B.via_patch _ le_rfl,B.via_patch _ le_rfl,S.view_le_view]
    intro x hx
    exact (B.mem_patch idp _ _).mpr ((B.front 1).high fit
      ((B.mem_patch (stencil_idem ..) _ _).mp hx) hc)

private lemma right {D : ℝ} (hD : 1 ≤ D)
    {P : Matrix r.C.Tags r.C.Tags r.Stripe}
    (hf : Run.Stripe.Focus r (r.fuel b.W₁ u) P) :
    ∀ᶠ L in atTop, ∀ θ,
      (v.spool L θ).BoilsRight D (dilate L (b.sky ⟨u,L⟩)) (P.map v.binder.stripe) := by
  obtain ⟨z,T,hT,hz,hr⟩ := hf
  obtain ⟨U,eU⟩ := v.binder.matSoft hT
  let d := (count r.C)⁻¹
  have l : 1 ≤ count r.C := by simp [count]
  have k : 0 ≤ 1-d := sub_nonneg.mpr (inv_le_one_of_one_le₀ l)
  have k' : 1-d ≤ 1 := sub_le_self _ (inv_nonneg.mpr (zero_le_one.trans l))
  let P' := P.map v.binder.stripe
  let Z := Matrix.scalar r.C.Tags (v.binder.stripe z)
  have pitch : (B.front D).Pitch Z (1-d) :=
    B.pitch hD k k' (by simpa [d,count] using hz)
  have fit : (B.front D).Fits P' ((U : Matrix r.C.Tags r.C.Tags v.R) * Z) := by
    rw [eU]
    refine B.fits hD _ _ fun i j => ⟨_,hr i j,?_⟩
    rw [mul_comm z]
    simp [Z]
  filter_upwards [B.approx (stencilProj r.C P') (zone r.C.auxIn) D] with L h θ
  rw [BoilsRight, ← plus, ← plus, ← stencil]
  have g := stencil_idem r.C P'
  refine Nozzle.right (v.plainSpool L θ) (B.stove L θ) (B.normalized L θ)
    (zero_le_one.trans hD) P' ?_ ?_ h
  · change B.pole (stencilProj r.C P') 1 ⊓ B.pole (zone r.C.auxIn) D =
      B.pole (zone r.C.auxIn) (1-d)
    rw [B.via_patch _ hD,B.via_patch _ le_rfl,B.via_patch _ (k'.trans hD),← S.view_inf]
    congr 1
    apply Sb.ext
    intro x
    rw [Sb.mem_inf,B.mem_patch g,B.mem_patch (zone_idem _),B.mem_patch (zone_idem _)]
    exact (B.front D).meet fit pitch k' (k'.trans hD)
  · have d' : d ≤ D := (sub_nonneg.mp k).trans hD
    change B.pole _ _ ≤ B.pole _ _ ⊔ B.pole _ _
    erw [B.via_patch _ hD,B.via_patch _ hD,B.via_patch _ d',← S.view_sup,S.view_le_view]
    intro x hx
    obtain ⟨y,z,hy,hz',e⟩ := (B.front D).parts fit pitch ((B.mem_patch g _ x).mp hx)
    rw [sub_sub_cancel] at hz'
    exact Sb.mem_sup.mpr ⟨y,(B.mem_patch (zone_idem _) _ _).mpr hy,z,
      (B.mem_patch (zone_idem _) _ _).mpr hz',e⟩

theorem firing : v.Firing where
  left L θ _ hD _ _ _ he := B.left L θ hD he
  right _ hD _ hf := B.right hD hf

end Boiler
end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Volume

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

public theorem boilerAPI : BoilerAPI where
  firing B := B.firing

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
