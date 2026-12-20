module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Duality

/-!
# Proper push in oriented theories

The purity bound leaves very few possibilities for a prime cycle's push.
To exploit this we first have to show the push has support in the image;
we do this by writing the identity on the target via Künneth and duality.
Finally the cut degree test fixes the normalization.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

universe u v w

open SFT

variable {k E : Type} [Field k] [Field E]
variable {X Y Z : SchFT k} {d : ℕ}
variable {H : Coh.{u} k E} {c : H.C1} {t : H.Trace}

namespace Oriented

variable [CycleIntersection] [ChernIdentities.{u}] (o : H.Oriented c)
include o

open Limits

private lemma support_graph (hx : SP X) (hy : SP Y)
    (f : X ⟶ Y) (x : X.X)
    (j : Z ⟶ Y) [IsOpenImmersion j.hom] (hj : f.hom x ∉ Set.range j.hom)
    (d : ℕ) :
    H.pullTotal (fst X Z) (H.prime c X x) *
      H.pullTotal (prodMap f j) (H.emb c (dbl Y) d) = 0 := by
  let p := pullback.fst f j
  let q := pullback.snd f j
  have sq : IsPullback p q f j := .of_hasPullback ..
  have sq' := dbl_prod _ _ _ _ sq
  have := MorphismProperty.of_isPullback sq'.flip (dbl_closed Y)
  have : IsOpenImmersion p.hom :=
    MorphismProperty.of_isPullback (isPullback_hom sq.flip) (by infer_instance)
  have hw := hx.sqp.of_open p
  have hz := hy.sqp.of_open j
  have hp := hx.sqp.prod hz
  have := dbl_closed Y
  have hdbl := hy.prod hy
  obtain ⟨D,a,hD,ha,ea⟩ := open_compl hdbl.sqp _ (dbl Y).hom.isClosedEmbedding.isClosed_range
  let b := pullback.fst (prodMap f j) a
  let c' := pullback.snd (prodMap f j) a
  have sqb : IsPullback b c' _ _ := .of_hasPullback ..
  have hb := MorphismProperty.of_isPullback (isPullback_hom sqb.flip) ha
  have hu := hp.of_open b
  have eb : Set.range b.hom = (Set.range (pair p q).hom)ᶜ := by
    have r := Scheme.image_preimage_eq_of_isPullback sq'.flip Set.univ
    have r' := Scheme.image_preimage_eq_of_isPullback (isPullback_hom sqb.flip) Set.univ
    simp only [Set.preimage_univ, Set.image_univ, ea, Set.preimage_compl] at r r'
    rw [r,r']
  refine o.ann hp hw (pair p q) b inferInstance hb eb _ _ ?_ ?_
  · rw [o.pullTotal_pull hw hp hx.sqp, pair_fst]
    refine o.splitting'.power.prime_zero le_rfl hw hx.sqp p ?_
    rintro ⟨w,rfl⟩
    exact hj ⟨q.hom w, by rw [← Scheme.Hom.comp_apply, ← (isPullback_hom sq).w,
      Scheme.Hom.comp_apply]⟩
  · rw [o.pullTotal_pull hu hp hdbl.sqp, sqb.w, ← o.pullTotal_pull hu hD hdbl.sqp,
      o.support_emb hdbl hD _ _ ea, map_zero]

variable [IsAlgClosed k] [Transverse]
variable (r : H.TraceDuality c t)
include r

lemma push_support (hx : SP X) (p : PC Y d)
    (f : X ⟶ Y) (x : X.X)
    (j : Z ⟶ Y) [IsOpenImmersion j.hom] (hj : f.hom x ∉ Set.range j.hom) :
    H.pullTotal j (H.push t f (H.prime c X x)) = 0 := by
  obtain ⟨e⟩ := r.expansion p
  have hz := p.sp.sqp.of_open j
  have hg := hx.sqp.prod hz
  have hh := (p.sp.prod p.sp).sqp
  have h := o.support_graph hx p.sp f x j hj d
  rw [← e.eqn, map_sum, Finset.mul_sum] at h
  have bij := o.kunneth hx hz _ _ (prod_pb X Z)
  replace h := congrArg (contract bij (t X)) h
  rw [map_sum, map_zero] at h
  rw [← r.coeval p (r.dimensionTrace p.sp p.dim) e (H.push t f _), map_sum]
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) h
  rw [map_smul, r.trace_push_mul p.sp, o.pullTotal_mul hg hh,
    o.pullTotal_pull hg hh p.sp.sqp, o.pullTotal_pull hg hh p.sp.sqp,
    prodMap_fst, prodMap_snd,
    ← o.pullTotal_pull hg hx.sqp p.sp.sqp, ← o.pullTotal_pull hg hz p.sp.sqp,
    ← mul_assoc, ← o.pullTotal_mul hg hx.sqp, contract_mul]

variable [Cutting] [CharZero E]

omit [Transverse] in
lemma purity_prime (hx : SP X) (x : X.X)
    (j : Z ⟶ X) [IsOpenImmersion j.hom] (hj : Set.range j.hom = (closure {x})ᶜ)
    (v : H.g X (2*cod X x)) (hv : H.pull j _ v = 0) :
    ∃ a : E, H.incl X _ v = a • H.prime c X x := by
  obtain ⟨z,hz⟩ := rank_le_one_iff.mp (o.purity hx x j inferInstance hj).2
  have e := o.splitting'.power.prime_zero le_rfl (hx.sqp.of_open j) hx.sqp j
    (y := x) (by rw [hj]; exact fun h => h (subset_closure rfl))
  obtain ⟨w,ew⟩ := deg_prime c x
  rw [← ew, pullTotal_incl] at e
  have e' : H.pull j _ w = 0 := H.incl_injective _ _ (e.trans (map_zero _).symm)
  obtain ⟨a,ea⟩ := hz ⟨w,e'⟩
  obtain ⟨b,eb⟩ := hz ⟨v,hv⟩
  have ev : v = b • z.val := congrArg Subtype.val eb.symm
  have ew' : w = a • z.val := congrArg Subtype.val ea.symm
  have ha : a ≠ 0 := by
    intro h; apply r.prime_ne_zero hx x
    rw [← ew, ew', h, zero_smul, map_zero]
  exact ⟨b/a, by rw [ev, ← ew, ew', map_smul, map_smul, ← mul_smul, div_mul_cancel₀ _ ha]⟩

lemma push_pc {e} (p : PC X d) (q : PC Y e) (f : X ⟶ Y) (x : X.X) :
    H.push t f (H.prime c X x) =
      f.hom.residueDegree x • H.prime c Y (f.hom x) := by
  let y := f.hom x
  obtain ⟨Z,j,-,hj,hr⟩ := open_compl q.sp.sqp (closure {y}) isClosed_closure
  have e0 := o.push_support r p.sp q f x j (by rw [hr]; exact fun h => h (subset_closure rfl))
  have dg (m : ℤ) (em : 2*(cod X x : ℤ) - 2*d + 2*e = m) :
      ∃ v, H.push t f (H.prime c X x) = H.incl Y m v ∧ H.pull j m v = 0 := by
    obtain ⟨w,ew⟩ := deg_prime c x
    obtain ⟨v,ev⟩ := r.push_incl p.sp p.dim q.sp q.dim f em w
    rw [ew] at ev
    rw [ev, pullTotal_incl] at e0
    exact ⟨v, ev, H.incl_injective _ _ (e0.trans (map_zero _).symm)⟩
  have dx := dimension_eq p.dim x
  have dy := dimension_eq q.dim y
  rcases (Y.π.height_apply_le f.hom x).lt_or_eq with h | h
  · obtain ⟨v,ev,hv⟩ := dg _ rfl
    rw [ev, f.hom.residueDegree_zero_of_height_lt Y.π h, zero_smul]
    rw [height_eq Y, height_eq X, Nat.cast_lt] at h
    change dimZ Y y < dimZ X x at h
    rw [(o.purity q.sp y j hj hr).1 _ (by omega) (hv.trans (map_zero _).symm), map_zero]
  · rw [height_eq Y, height_eq X, Nat.cast_inj] at h
    change dimZ Y y = dimZ X x at h
    obtain ⟨v,ev,hv⟩ := dg (2*cod Y y) (by omega)
    obtain ⟨a,ea⟩ := o.purity_prime r q.sp y j hr v hv
    obtain ⟨L,hL,-⟩ := r.ample q
    obtain ⟨n,hn,en⟩ := r.degree q.sp y hL
    have test := r.degree_proj p.sp q.sp f x h.symm hL
    dsimp only at test
    rw [← r.trace_push_mul q.sp, ev, ea, smul_mul_assoc, map_smul,
      smul_eq_mul, en] at test
    rw [ev,ea, mul_right_cancel₀ (by exact_mod_cast hn.ne') test, Nat.cast_smul_eq_nsmul]

end Oriented

namespace TraceDuality

variable {ι : Type} [Fintype ι] {U : ι → SchFT k}
variable (r : H.TraceDuality c t)
include r

lemma push_of_single (hx : SP X) (f : ∀ i, U i ⟶ X)
    (hf : Partition (fun i => (f i).hom)) {i} {x y} (s : Single f i x y) :
    H.push t (f i) y = x :=
  r.ext_left hx fun z => by
    rw [r.trace_push_mul hx, r.single_trace hx f hf (r.single_right hx f hf s z)]

lemma single_push (hx : SP X) (f : ∀ i, U i ⟶ X)
    (hf : Partition (fun i => (f i).hom)) (i) (y) :
    Single f i (H.push t (f i) y) y := by
  obtain ⟨x,s⟩ := r.single_exists hx f hf i y
  rwa [r.push_of_single hx f hf s]

lemma push_part [CycleIntersection] [ChernIdentities.{u}] (p : Parts X) (i) (y : (p.U i).X) :
    H.push t (p.f i) (H.prime c (p.U i) y) = H.prime c X ((p.f i).hom y) :=
  r.push_of_single p.sp p.f p.part (r.single_prime p.sp p.f p.part i y)

end TraceDuality

namespace Oriented

variable [IsAlgClosed k] [CharZero E] [ChernIdentities.{u}] [CycleIntersection] [Transverse] [Cutting]

lemma core_of (o : H.Oriented c) (r : H.TraceDuality c t) : H.Core c t where
  toTraceDuality := r
  push_prime hx hy f x := by
    let p := hx.parts
    let q := hy.parts
    obtain ⟨i,z,rfl⟩ := p.part.covers x
    obtain ⟨j,g,h⟩ := q.factor (p.pc i).conn (p.f i ≫ f)
    have k := congrArg (fun l => l.hom.residueDegree z) h
    simp only [comp_hom, Scheme.Hom.residueDegree_comp,
      (p.f i).hom.residueDegree_of_preimmersion, (q.f j).hom.residueDegree_of_preimmersion,
      one_mul, mul_one] at k
    rw [← r.push_part p, ← LinearMap.comp_apply,
      ← r.push_comp r.toLaw (p.good i) hx hy, ← h,
      r.push_comp r.toLaw (p.good i) (q.good j) hy, LinearMap.comp_apply,
      o.push_pc r (p.pc i) (q.pc j), map_nsmul, r.push_part q, k,
      ← Scheme.Hom.comp_apply, ← comp_hom, h, comp_hom, Scheme.Hom.comp_apply]

lemma core (o : H.Oriented c) : ∃ t, H.Core c t := by
  obtain ⟨t,r⟩ := o.weak.traceDuality
  exact ⟨t,o.core_of r⟩

end Oriented

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh
