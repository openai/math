module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Warp
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Global
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Flat

/-!
# Harmonic sections with framed coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open CategoryTheory Sites Forms Via

variable {k : Type} [Field k] [Points k]
variable {ι ν μ : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]

variable {D E : Display k}

abbrev FrameLaw (D : Display k) (ι : Type) [Fintype ι] [DecidableEq ι] :=
  TransLaw D (FrameGL ι)

/-- Harmonic sections with coefficients in the given bundle (in frames). -/
abbrev LineForms (U : Deco.Family D) (B : FrameLaw D ι) :
    D.Testᵒᵖ ⥤ ModuleCat.{1} ℂ where
  obj X := .of ℂ (Col ι (U.dec X.unop).O)
  map f := ModuleCat.ofHom (warp (U.hom f.unop) (dropGL (B.trans f.unop)))
  map_id X := by
    ext x : 2
    exact warp.id (U.hom (𝟙 _)) (a := dropGL (B.trans (𝟙 _)))
      (fun p => congrArg Units.val (B.trans_id X.unop p)) (by simp) x
  map_comp f g := by
    ext x : 2
    symm
    refine warp.comp (U.hom f.unop) (U.hom g.unop) (U.hom (g.unop ≫ f.unop))
      (a := dropGL (B.trans f.unop)) (b := dropGL (B.trans g.unop))
      (c := dropGL (B.trans (g.unop ≫ f.unop))) (by simp) ?_ x
    exact fun p => (congrArg Units.val (B.trans_comp g.unop f.unop p)).symm

/-- On a finite cover: use simultaneous frames for the bundles and sheets,
i.e. take the direct sum over sheets. -/
abbrev SheetForms {S : Type} [Fintype S] [DecidableEq S] (U : Deco.Family D)
    {P : Sheet D S} (B : SheetBundle P ι) := LineForms U B.flat

abbrev Lines (U : Deco.Family D) (B : FrameLaw D ι) := Γₘ (LineForms U B)

variable {U : Deco.Family D} {B : FrameLaw D ι}
/-- Evaluation in a test. -/
abbrev look (X : D.Test) : Lines U B →ₗ[ℂ] Col ι (U.dec X).O := Γₘ.eval X

theorem lines_ext {x y : Lines U B} (h : ∀ X, look X x = look X y) : x = y := Γₘ.ext h

theorem warp_look {X Y : D.Test} (x : Lines U B) (f : X ⟶ Y) :
    warp (U.hom f) (dropGL (B.trans f)) (look Y x) = look X x :=
  x.natural f

namespace Lines

/-- Convergence to zero, by definition in any frames. -/
def Small (x : ℕ → Lines U B) : Prop :=
  ∀ X i, (U.dec X).Small (fun n => look X (x n) i)

def Converges (x : ℕ → Lines U B) (y : Lines U B) : Prop :=
  Small fun n => x n - y

theorem chart_small [HaveOmega k] {X} (hit : ∀ Y, Nonempty (Y ⟶ X)) (x : ℕ → Lines U B) :
    Small x ↔ ∀ i, (U.dec X).Small (fun n => look X (x n) i) := by
  refine ⟨fun h => h _, fun h Y i => ?_⟩
  obtain ⟨f⟩ := hit Y
  simpa only [warp_look] using warp.small (U.hom f) (dropGL (B.trans f)) h i
end Lines

variable {V : Deco.Family E} {F : DisplayMap E D} {B' : FrameLaw E ν}

/-- Change/pullback matrix from the pulled bundle, natural on all tests. -/
structure StringMap (F : DisplayMap E D) (B : FrameLaw D ι) (B' : FrameLaw E ν) where
  value (X : E.Test) : LeafMat X.base.unop ν ι
  natural {X Y : E.Test} (f : X ⟶ Y) (p) :
    value X p * (B.trans (F.map f) p).val =
      (B'.trans f p).val * value Y (locMap f p)

namespace StringMap

variable (a : StringMap F B B') (h : U.Mapping V F)

def lines : Lines U B →ₗ[ℂ] Lines V B' where
  toFun x := Γₘ.mk (fun X => warp (h X) (a.value X) (look (F.obj X) x)) (by
    intro X Y f
    change warp (V.hom f) (dropGL (B'.trans f)) _ = warp (h X) _ _
    rw [← warp_look x (F.map f)]
    refine (warp.sq _ _ _ _ ?_ (fun p => ?_) _).symm
    · simp
    · change a.value X p * (B.trans (F.map f) (spaceMap _ p)).val = _
      rw [op_id, spaceMap_id, ContinuousMap.id_apply]
      exact a.natural f p)
  map_add' x y := lines_ext fun _ =>
    (warp _ _).map_add (look _ x) (look _ y)
  map_smul' c x := lines_ext fun _ =>
    (warp _ _).map_smul c (look _ x)
theorem look_lines (x X) :
    look X (a.lines h x) = warp (h X) (a.value X) (look (F.obj X) x) := rfl

theorem small_lines [HaveOmega k] {x : ℕ → Lines U B} (hx : Lines.Small x) :
    Lines.Small (fun n => a.lines h (x n)) :=
  fun _ _ => warp.small _ _ (hx _) _

abbrev ofHom (f : (B.pull F).single.Hom B'.single) : StringMap F B B' where
  value X := ⟨_, (continuous_apply ()).comp (f.val X).continuous⟩
  natural u p := f.natural u p ()

end StringMap
variable {G : Type} [Group G] [TopologicalSpace G]

/-- Harmonic sections in associated frames. -/
abbrev Voices (U : Deco.Family D) (L : TransLaw D G) (ρ : FrameRep G ι) :=
  Lines U (L.push ρ)

variable {L : TransLaw D G} {ρ : FrameRep G ι} {σ : FrameRep G ν} {τ : FrameRep G μ}
  {m : Matrix ν ι ℂ} {n : Matrix μ ν ℂ}

def fixedStrings (hm : ρ.Intertwines σ m) :
    StringMap (.id D) (L.push ρ) (L.push σ) where
  value _ := .const _ m
  natural _ _ := hm _

def via (hm : ρ.Intertwines σ m) : Voices U L ρ →ₗ[ℂ] Voices U L σ :=
  (fixedStrings hm).lines (fun _ => Deco.hom_id _)

theorem look_via (hm : ρ.Intertwines σ m) (x : Voices U L ρ) (X) :
    look X (via hm x) = mix m (look X x) := by
  erw [via, StringMap.look_lines, warp.const _ (b := m) (fun _ => rfl)]
  congr 1
  exact PiLp.ext fun _ => Deco.omap_id _ _

theorem small_via [HaveOmega k] (hm : ρ.Intertwines σ m) {x : ℕ → Voices U L ρ}
    (hx : Lines.Small x) : Lines.Small (fun j => via hm (x j)) :=
  (fixedStrings hm).small_lines _ hx

theorem via_one (h : ρ.Intertwines ρ 1) (x : Voices U L ρ) : via h x = x :=
  lines_ext fun X => by rw [look_via,mix_one]
theorem via_comp (hm : ρ.Intertwines σ m) (hn : σ.Intertwines τ n) {p}
    (hp : ρ.Intertwines τ p) (e : n*m = p) (x : Voices U L ρ) :
    via hn (via hm x) = via hp x :=
  lines_ext fun _ => by rw [look_via,look_via,look_via,← mix_mul,e]

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
