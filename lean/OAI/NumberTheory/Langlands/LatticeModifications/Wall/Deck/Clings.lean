module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Selection

/-! # Uniform localization on the full fiber -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck

open Langlands
open Langlands.AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
variable (Y : Deck O σ)

def parameter {A} (y : Y.space A) := core.proj R.p _ (Y.t.app y)

lemma map_parameter {A B} (g : A ⟶ B) (y : Y.space A) :
    Y.parameter (Y.space.map g y) = g (Y.parameter y) := by
  rw [parameter,Y.t.naturality]
  exact ConcreteCategory.congr_hom (core.map_proj R.p g) _

lemma point_special {A} (y : Y.space A) (P : PrimeSpectrum A)
    (h : Y.parameter y ∈ P.asIdeal) : point y P ∈ Set.range (ptMap Y.spIncl) := by
  let K := AlgebraicClosure (residueAlg P)
  let B := CommAlgCat.of R.k K
  let e : residueAlg P ⟶ B := CommAlgCat.ofHom (IsScalarTower.toAlgHom ..)
  let g := toResidue P ≫ e
  have p : primeMap g ⊥ = P := by simp [g]
  have hy : Y.parameter (Y.space.map g y) = 0 := by
    rw [map_parameter]; exact (show Y.parameter y ∈ (primeMap g ⊥).asIdeal from p.symm ▸ h)
  let : CharP K R.p := charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective R.k K) _
  have : PerfectRing B R.p := IsAlgClosed.perfectRing K _
  have ht : Y.t.app (Y.space.map g y) = (0 : R.Coord B) := by
    apply ((forget _).mapIso (asIso (core.proj R.p B))).toEquiv.injective
    change Y.parameter _ = (core.proj R.p B).hom 0
    rw [hy,map_zero]
  obtain ⟨z,hz,-⟩ := Y.cart.exists_app (Y.space.map g y) ⟨_,ht⟩ rfl
  exact ⟨point z ⊥, by rw [ptMap_point,hz,point_map,p]⟩

private lemma root_bound (n : ℕ) {c : ℝ} (hc : c < 1) :
    ∃ d < (1 : ℝ), ∀ x : ℝ, x^n ≤ c → x ≤ d := by
  have : Continuous (fun x : ℝ => x^n) := continuous_id'.pow n
  open Filter Topology in
    obtain ⟨d,⟨hd,hd'⟩,hc'⟩ := (((this.continuousAt (x := 1)).eventually
      (lt_mem_nhds (by simpa using hc))).and
        (lt_mem_nhds zero_lt_one) |>.filter_mono nhdsWithin_le_nhds |>.and
          (eventually_mem_nhdsWithin (s := Set.Iio 1))).exists
  exact ⟨d,hc',fun x hx => not_lt.mp fun h => hd.not_ge ((pow_le_pow_left₀ hd'.le h.le _).trans hx)⟩

lemma clings_top {F : FieldOver R.toGround} {Z : Set (Y.space F.ring)} {c : ℝ}
    (hc : c < 1) (hZ : ∀ x ∈ Z, ‖(Y.parameter x : unitBall F.K)‖ ≤ c) :
    Y.Clings Z ⊤ := by
  intro A y f hf
  have : f ∈ (Ideal.span {Y.parameter y}).radical := by
    rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
    rintro P ⟨hle,hP⟩
    refine hf ⟨P,hP⟩ ?_
    rw [GD.Pixel.set_top,Set.image_univ]
    exact Y.point_special y _ ((Ideal.span_singleton_le_iff_mem ..).mp hle)
  obtain ⟨n,hn⟩ := this
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton'.mp hn
  obtain ⟨d,hd,h⟩ := root_bound n hc
  refine ⟨d,hd,fun g hg => h _ ?_⟩
  let k : A →+* F.K := (unitBall F.K).subtype.comp g.hom.toRingHom
  change ‖k f‖ ^ n ≤ _
  rw [← norm_pow,← map_pow,← hu,map_mul,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
  · exact (g u : unitBall F.K).property
  · have := hZ _ hg
    rw [map_parameter] at this
    exact this

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck
