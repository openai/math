module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Lines
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SheafifyModule
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family.GlobalDense

/-!
# Harmonic sheaf with coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open CategoryTheory Sites Forms Via

variable {k : Type} [Field k] [Points k]
variable {ι ν μ : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]

namespace LineForms
variable {D : Display k} (U : Deco.Family D) (B : FrameLaw D ι) {X Y Z : D.Test}

/-- Pullback along an arrow, with transport. -/
abbrev restrict (f : X ⟶ Y) :=
  warp (U.hom f) (dropGL (B.trans f))

/-- Untwist to the frame induced from upstairs. -/
abbrev untwist (f : X ⟶ Y) :=
  warp (U.dec X).hom_id (dropGL ((B.trans f)⁻¹))

theorem untwist_inj (f : X ⟶ Y) : Function.Injective (untwist U B f) :=
  Function.LeftInverse.injective
    (g := warp (U.dec X).hom_id (dropGL (B.trans f))) (fun x => by
      let h := (U.dec X).hom_id
      exact (warp.comp h h h (c := ContinuousMap.const _ 1) (by simp)
        (a := dropGL ((B.trans f)⁻¹)) (b := dropGL (B.trans f)) (fun p => by
          change (B.trans f p).val * (B.trans f (spaceMap _ p))⁻¹.val = 1
          simp) x).trans (warp.id _ (fun _ => rfl) rfl _))
theorem natural (f : X ⟶ Y) (g : Y ⟶ Z) x :
    cols (U.hom f).omap (untwist U B g x) = untwist U B (f ≫ g) (restrict U B f x) := by
  rw [← mix_one (cols (U.hom f).omap (untwist U B g x)),
    ← warp.const (U.hom f) (b := (1 : Matrix ι ι ℂ)) (a := ContinuousMap.const _ 1) (fun _ => rfl)]
  refine warp.sq _ _ _ _ (by simp) (fun p => ?_) _
  change 1 * (B.trans g (locMap f p))⁻¹.val =
    (B.trans (f ≫ g) p)⁻¹.val * (B.trans f (spaceMap _ p)).val
  simp [-Units.val_mul]

theorem untwist_restrict (f : X ⟶ Y) x :
    untwist U B f (restrict U B f x) = cols (U.hom f).omap x := by
  have : untwist U B (𝟙 Y) x = x :=
    warp.id _ (fun p => show (B.trans (𝟙 Y) p)⁻¹.val = 1 from by simp) rfl _
  simpa only [Category.comp_id, this] using (natural U B f (𝟙 _) x).symm
theorem isSheaf [IsSite D] (homega : Presheaf.IsSheaf D.J U.O) :
    Presheaf.IsSheaf D.J (LineForms U B) := by
  rw [isSheaf_module_iff,isSheaf_iff_basic] at homega ⊢
  intro X c x hx
  let y i := untwist U B (c.f i) (x i)
  have my (i j) (T : D.Test) (p : T ⟶ c.Y i) (q : T ⟶ c.Y j) (e : p ≫ c.f i = q ≫ c.f j) :
      cols (U.hom p).omap (y i) = cols (U.hom q).omap (y j) := by
    have h : restrict U B p (x i) = restrict U B q (x j) := hx i j _ p q e
    rw [natural,natural,e,h]
  choose z hz hu using fun r : ι => homega c (fun i => y i r)
    (fun i j T p q e => congrArg (·.ofLp r) (my i j T p q e))
  refine ⟨WithLp.toLp _ z, fun i => ?_, fun w hw => PiLp.ext fun r => hu r _ (fun i => ?_)⟩
  · refine untwist_inj U B (c.f i) ?_
    exact (untwist_restrict U B (c.f i) (WithLp.toLp 2 z)).trans (PiLp.ext fun r => hz r i)
  · have he : restrict U B (c.f i) w = x i := hw i
    have h := untwist_restrict U B (c.f i) w
    rw [he] at h
    exact congrArg (·.ofLp r) h.symm
/-- Line forms are a sheaf. -/
theorem isSheaf_of_exact [IsSite D] [HaveOmega k] (he : U.Exact) :
    Presheaf.IsSheaf D.J (LineForms U B) :=
  have := he.isSiteMap
  isSheaf U B Deco.Family.isSheaf_O

end LineForms
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
