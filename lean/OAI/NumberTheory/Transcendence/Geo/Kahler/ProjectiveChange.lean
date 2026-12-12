module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.PolarAPI
public import OAI.NumberTheory.Transcendence.Geo.Proj.RelGL
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Rdim
import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix

/-!
# Comparing projective polarizations

* Projective transformations act trivially on cohomology of projective
  space (via coordinate doubling).
* Projective polarizing classes match up to rational scale along
  homeomorphisms.
* Transported polarizations on subvarieties likewise match whenever
  cup product and projective classes match.
-/

public section

open AlgebraicGeometry CategoryTheory Matrix

namespace AlgebraicGeometry.PSpace

variable {R ι κ : Type} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma relEmb_relGL (e : ι ↪ κ) (g : GL ι R) (h : GL κ R)
    (he : h.val * embMat R e = embMat R e * g.val) :
    relEmb _ e ≫ relGL h = relGL g ≫ relEmb _ e := by
  apply SFT.Hom.ext_local_pt
  intro A _ _ s x
  obtain ⟨v,hv⟩ := exists_rep (relPt x)
  rw [SFT.pt_comp, SFT.pt_comp]
  apply relPt_injective
  refine ((hv.relEmb e).relGL h).unique ?_
  rw [mulVec_mulVec, ← map_embMat s.toRingHom, ← Matrix.map_mul, he, Matrix.map_mul,
    map_embMat, ← mulVec_mulVec]
  exact (hv.relGL g).relEmb e

end AlgebraicGeometry.PSpace

namespace OAI.NumberTheory.Transcendence.Betti

open PSpace

lemma ProjectiveData.pull_relGL {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    {s : (Sp R).pt ℂ} (h : ProjectiveData s)
    (g : GL ι R) (i : ℤ) (x : cohom ℚ ((rel ι _).pt s) i) :
    pullH ℚ ((relGL g).an s) i x = x := by
  let l : ι ↪ ι ⊕ ι := .inl
  let r : ι ↪ ι ⊕ ι := .inr
  let g' : GL (ι ⊕ ι) R := Groups.glSum (g,1)
  have gl := relEmb_relGL l g g' (by
    rw [mul_embMat, Groups.glSum_val]
    ext (a|a) b
    <;> simp [mul_apply, embMat_apply, l])
  have gr := relEmb_relGL r 1 g' (by
    rw [mul_embMat, Groups.glSum_val]
    ext (a|a) b
    <;> simp [embMat_apply, r, Matrix.one_apply])
  rw [relGL_one, Category.id_comp] at gr
  obtain ⟨x,rfl⟩ := h.surjective l i x
  rw [← pullH_comp_apply, ← SFT.comp_an, ← gl, SFT.comp_an, pullH_comp_apply,
    h.pull_eq l r, ← pullH_comp_apply, ← SFT.comp_an, gr]

variable {ι : Type} [Finite ι] {S : Scheme.{0}} {s : S.pt ℂ}
  {C : ∀ X : SFT S, ∀ i, cohom ℂ (X.pt s) i → cohom ℂ (X.pt s) i}

lemma ProjectivePolarizing.ne_zero (h : ProjectiveData s)
    {x : cohom ℚ ((rel ι _).pt s) 2}
    (hx : ProjectivePolarizing s C x) (hi : 2 ≤ Nat.card ι) :
    x ≠ 0 := by
  intro e
  have hh := hx (rel ι S) (𝟙 _) (Nat.card ι - 1) inferInstance rdim_rel
    (by rw [SFT.id_hom]; infer_instance)
  rw [e, map_zero] at hh
  let d := Nat.card ι - 2
  have hd : Nat.card ι - 1 = d+1 := by omega
  rw [hd] at hh
  have h0 : Nontrivial (cohom ℚ ((rel ι _).pt s) 0) := by
    have := hh.finite 0
    rw [← Module.finrank_pos_iff (R := ℚ), h.finrank, ite_eq_left]
    · decide
    · exact ⟨le_rfl, Even.zero, by omega⟩
  obtain ⟨z,hz⟩ := exists_ne (0 : cohom ℚ ((rel ι _).pt s) 0)
  apply hz
  refine (hh.hl.bijective (d+1) (j := 0) (k := d*2+2) (by omega) (by omega)).injective ?_
  · rw [map_zero, CupOp.powMul_succ _ _ _ _ (t := d*2) (by omega), map_zero]
    rfl

lemma ProjectivePolarizing.compare (h : ProjectiveRanks)
    {T : Scheme.{0}} {t : T.pt ℂ}
    {D : ∀ Y : SFT T, ∀ i, cohom ℂ (Y.pt t) i → cohom ℂ (Y.pt t) i}
    {x : cohom ℚ ((rel ι _).pt s) 2} {y : cohom ℚ ((rel ι _).pt t) 2}
    (hx : ProjectivePolarizing s C x) (hy : ProjectivePolarizing t D y)
    (f : ContinuousMap ((rel ι _).pt s) ((rel ι _).pt t))
    (hf : IsHomeomorph f) :
    ∃ a : ℚ, a ≠ 0 ∧ pullH ℚ f 2 y = a • x := by
  by_cases hi : 2 ≤ Nat.card ι
  swap
  · exact ⟨1,one_ne_zero,((h s).subsingleton (ι := ι) 2 (by omega)).elim ..⟩
  have rank : Module.finrank ℚ (cohom ℚ ((rel ι _).pt s) 2) = 1 := by
    rw [(h s).finrank, ite_eq_left ⟨by decide, even_two, by omega⟩]
  have he := (finrank_eq_one_iff_of_nonzero x (hx.ne_zero (h s) hi)).mp rank
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (he.ge (Submodule.mem_top (x := pullH ℚ f 2 y)))
  refine ⟨a, fun hza => ?_, ha.symm⟩
  apply hy.ne_zero (h t) hi
  apply (pullH_bijective ℚ f hf 2).injective
  rw [← ha, hza, zero_smul, map_zero]

end OAI.NumberTheory.Transcendence.Betti

namespace OAI.NumberTheory.Transcendence.Betti

/-! ## Transport of forms -/

@[expose] public section
noncomputable section

/-- Transport in cohomology preserving change of coefficients
(in particular integral structures) and the cup product. -/
structure CupIso (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] where
  map (R : Type) [CommRing R] (i : ℤ) : cohom R X i ≃ₗ[R] cohom R Y i
  extend {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {i} (x) :
    map S i (extendH R S X i x) = extendH R S Y i (map R i x)
  cup {R : Type} [CommRing R] {i j k} (h : i+j=k) (x y) :
    map R k (cupH h x y) = cupH h (map R i x) (map R j y)

namespace CupIso

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def trans (a : CupIso X Y) (b : CupIso Y Z) : CupIso X Z where
  map R _ i := (a.map R i).trans (b.map R i)
  extend x := by simp [extend]
  cup h x y := by simp [cup]

def symm (a : CupIso X Y) : CupIso Y X where
  map R _ i := (a.map R i).symm
  extend x := (a.map _ _).injective (by simp [extend])
  cup h x y := (a.map _ _).injective (by simp [cup])

def pull (f : C(Y,X))
    (hf : ∀ (R : Type) [CommRing R] i, Function.Bijective (pullH R f i)) :
    CupIso X Y where
  map R _ i := LinearEquiv.ofBijective _ (hf R i)
  extend x := (extendH_pullH _ f x).symm
  cup h x y := pullH_cupH f h x y

def pullHomeo (f : C(Y,X)) (hf : IsHomeomorph f) : CupIso X Y :=
  pull f fun R _ => pullH_bijective R f hf

lemma trans_apply (a : CupIso X Y) (b : CupIso Y Z)
    (R : Type) [CommRing R] (i : ℤ) (x) :
    (a.trans b).map R i x = b.map R i (a.map R i x) := rfl

lemma symm_map (a : CupIso X Y) (R : Type) [CommRing R] (i : ℤ) :
    a.symm.map R i = (a.map R i).symm := rfl

lemma similitude (e : CupIso X Y)
    {d : ℕ} {x : cohom ℚ X 2} {y : cohom ℚ Y 2} {c c'}
    (hx : Polarizing d x c) (hy : Polarizing d y c')
    {a : ℚ} (ha : a ≠ 0) (he : e.map ℚ 2 x = a • y)
    (i : ℤ) (v w : cohom ℚ X i) :
    hy.form i (e.map ℚ i v) (e.map ℚ i w) = a ^ i * hx.form i v w := by
  have := hx.finite 0
  exact CupOp.Maps.lefForm (f := fun j => (e.map ℚ j).toLinearMap.toAddMonoidHom)
    (fun _ _ _ h => e.cup h) ha he (.refl _) (fun j r z => (e.map ℚ j).map_smul r z)
    (e.map ℚ 0).bijective (cupOp_negative ℚ X) (hx.lefForm i) (hy.lefForm i) v w

end CupIso
end
end
end OAI.NumberTheory.Transcendence.Betti
