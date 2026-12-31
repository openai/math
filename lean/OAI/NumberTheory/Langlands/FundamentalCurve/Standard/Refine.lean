module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Monitor.Sample
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Ladder
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.LineForms.SheafLines
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family.GlobalDense

/-!
# Observations invariant under dense equivariant refinement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open CategoryTheory Sites Forms Via Filter Topology Shape
variable {k : Type} [Field k] [Points k]
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
variable {D E : Display k}

omit [DecidableEq ι] [Fintype ν] [DecidableEq ν] in
theorem warp.reroute {R S : CommAlgCat.{0} k} {d : Deco R} {e : Deco S}
    {f g : R ⟶ S} {h : d.Hom e f} {a : LeafMat S ν ι}
    (eq : f = g) : warp h a = warp (show d.Hom e g by rwa [← eq]) a := by subst g; rfl


theorem LineForms.untwist_bijective (U : Deco.Family D) (B : FrameLaw D ι) {X Y : D.Test} (f : X ⟶ Y) :
    Function.Bijective (LineForms.untwist U B f) := by
  refine ⟨untwist_inj U B f, fun x => ⟨warp (U.dec X).hom_id (dropGL (B.trans f)) x, ?_⟩⟩
  rw [untwist, warp.comp _ _ (U.dec X).hom_id (c := .const _ 1) (by simp)]
  · exact warp.id _ (fun _ => rfl) rfl _
  · intro p
    change (B.trans f p)⁻¹.val * (B.trans f (spaceMap _ p)).val = 1
    simp

namespace Lines

variable (F : DisplayMap E D) (U : Deco.Family D) (B : FrameLaw D ι)

def slide : F.functor.op ⋙ LineForms U B ⟶ LineForms (U.restrict F) (B.pull F) where
  app X := 𝟙 _
  naturality X Y f := by
    ext x : 2
    exact LinearMap.congr_fun
      (warp.reroute (h := U.hom (F.map f.unop)) (a := dropGL (B.trans (F.map f.unop)))
       (congrArg Quiver.Hom.unop (F.base_map _))) x

abbrev shorten : Lines U B →ₗ[ℂ] Lines (U.restrict F) (B.pull F) :=
  (Γₘ.map (slide F U B)).comp (Γₘ.res F.functor)

theorem look_shorten (x X) :
    look X (shorten F U B x) = look (F.obj X) x := rfl
variable [IsSite D] [IsDense F] [HaveOmega k]

theorem shorter_bijective [IsSite E] (he : U.Exact) :
    Function.Bijective (shorten F U B) :=
  (Γₘ.map_bijective (slide F U B) fun _ => Function.bijective_id).comp
    (Γₘ.res_bijective F (LineForms.isSheaf_of_exact _ _ he))

theorem small_in_view {l : Type} [Field l] {e : Retag l k}
    {Q : Display l} (v : View e Q D) [IsDenseView v]
    (he : U.Exact) (x : ℕ → Lines U B)
    (h : ∀ Y j, (U.dec (v.obj Y)).Small (fun n => look (v.obj Y) (x n) j)) :
    Small x := by
  intro X i
  have := he.isSiteMap
  apply Deco.Family.small_locally
  refine (v.hit X).mono ?_
  rintro Y _ ⟨Z,g,f,rfl⟩
  have hy (j) : (U.dec Y).Small (fun n => look Y (x n) j) := by
    have hz := warp.small (U.hom g) (dropGL (B.trans g))
      (x := fun n => look (v.obj Z) (x n)) (h Z) j
    simpa only [warp_look] using hz
  let p := g ≫ f
  have e (n) : LineForms.untwist U B p (look Y (x n)) =
      cols (U.hom p).omap (look X (x n)) := by
    simpa only [LineForms.restrict,warp_look] using
      LineForms.untwist_restrict U B p (look X (x n))
  change (U.dec Y).Small (fun n => cols (U.hom p).omap (look X (x n)) i)
  simp_rw [← e]
  exact warp.small _ _ hy i

theorem shorter_small (he : U.Exact) (x) :
    Small (fun n => shorten F U B (x n)) ↔ Small x :=
  ⟨small_in_view U B F.view he x, fun h Y i => h (F.obj Y) i⟩

end Lines
namespace Monitor

omit [Points k] in
theorem law_ext {V W : FrameLaw D ι}
    (h : ∀ {X Y : D.Test} (f : X ⟶ Y), V.trans f = W.trans f) : V = W := by
  have e : @V.trans = @W.trans := by funext X Y f; exact h f
  cases V; cases W; cases e; rfl

variable {S : Deck D Time} {T : Deck E Time}
  (q : Deck.Ladder T S (.id _))
  {U : Deco.Family D} {W : FrameLaw S.quot ι}

/-- Invariance under equivariant dense maps. -/
theorem Sample.restrict [IsSite D] [IsSite E] [IsDense q.top] [HaveOmega k]
    (he : U.Exact) {c d} (h : Sample S U W c d) :
    Sample T (U.restrict q.top) (W.pull q.bottom) c d := by
  obtain ⟨B,r,hr,rfl,rfl⟩ := h
  refine transfer r (LinearEquiv.ofBijective _ (Lines.shorter_bijective q.top U B he))
    (Lines.shorter_small _ _ _ he) ?_ ?_
  · rw [← hr.forget]
    exact law_ext fun f => congrArg W.trans (q.incl f)
  intro t X Y f hf x
  obtain ⟨g,hg⟩ := hr.pull t (q.arr f) ((q.tag f).trans hf) x
  rw [warp.reroute (congrArg Quiver.Hom.unop (q.base f))] at hg
  exact ⟨_,hg⟩

end Monitor
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
