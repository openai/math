module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Based
public import OAI.NumberTheory.Langlands.ED.Scalar.Ambient

/-!
# Height spaces under similarities

Cf. `fc:ht:scale` in paper 2.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED.Scalar

open ArithmeticIntersections

variable {R S : Arith}

/-- A tensor functor between bundle categories is a `Similarity` here
if exact, linear for the given scalars (both assumed valid), preserving rank
and multiplying degree by a fixed positive factor. -/
structure Similarity (s : Scalar R) (t : Scalar S) (F : TFun R.B S.B) (c : ℝ) : Prop where
  src : s.Valid
  tgt : t.Valid
  preserves : s.target.Preserves t.target F
  rank : ∀ X : R.B, brank (F X) = brank X
  degree : ∀ X : R.B, bdeg (F X) = c * bdeg X
  pos : 0 < c

end OAI.NumberTheory.Langlands.ED.Scalar

end

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace TFun

variable {C D E : Ac} [Tensor C] [Tensor D] [Tensor E]

private theorem seq_mapUnit_aux (F : TFun C D) (G : TFun D E) (a : Mor (tUnit C) (tUnit C)) :
    (F.seq G).mapUnit a = G.mapUnit (F.mapUnit a) := by
  simp [mapUnit, AF.iso]

theorem congr_mapUnit (F G : TFun C D) (i : AI F.toAF G.toAF) (a : Mor (tUnit C) (tUnit C)) :
    F.mapUnit a = G.mapUnit a := by
  have h := i.natural (tScalar a (tUnit C))
  rw [map_tScalar, map_tScalar, ← tScalar_nat,
    (i.app _).hom_isIso.cancel_right] at h
  rw [← tScalar_unit (F.mapUnit a), ← tScalar_unit (G.mapUnit a)]
  apply F.unit.hom_isIso.cancel_right.mp
  rw [tScalar_nat, tScalar_nat, h]

end TFun

open ED

namespace ArithmeticIntersections.Arith

variable {R S : Arith} {s : Scalar R} {t : Scalar S}

theorem TMap.target_preserves (m : TMap R S) (h : ∀ a, m.cT.mapUnit (s a) = t a) :
    s.target.Preserves t.target m.bundleAF where
  linear a X := by
    change m.cT.map (tScalar (s a) (R.obj X)) = tScalar _ _
    rw [m.cT.map_tScalar, h]
  exact := by
    intro X Y Z f g h
    exact @m.exactC _ _ _ (R.obj.map f) (R.obj.map g) h

theorem Map.heightSimilarity (m : Map R S) (hs : s.Valid) (ht : t.Valid)
    (h : ∀ a, m.cT.mapUnit (s a) = t a) :
    s.Similarity t m.bundleT 1 where
  src := hs
  tgt := ht
  preserves := m.target_preserves h
  rank X := m.rank_eq (R.gen X)
  degree X := by rw [one_mul]; exact m.deg_eq (R.obj X)
  pos := zero_lt_one

theorem BasedTMap.mapUnit_base {C : Ac} [Tensor C]
    {F : TFun C R.B} {G : TFun C S.B} (m : BasedTMap F G)
    (a : Mor (tUnit C) (tUnit C)) :
    m.cT.mapUnit (F.mapUnit a) = G.mapUnit a := by
  change m.bundleT.mapUnit (F.mapUnit a) = _
  rw [← TFun.seq_mapUnit_aux, TFun.congr_mapUnit _ G m.iso]

end ArithmeticIntersections.Arith
end OAI.NumberTheory.Langlands

end

public section

namespace OAI.NumberTheory.Langlands

open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem isometry_from_inner (r : E → F → Prop) (hd : Dense {v | ∃ w, r v w})
    (hi : ∀ ⦃v v' : E⦄ ⦃w w' : F⦄, r v w → r v' w' → ⟪w, w'⟫_ℂ = ⟪v, v'⟫_ℂ) :
    ∃ f : E →ₗᵢ[ℂ] F, ∀ ⦃v w⦄, r v w → f v = w := by
  have dst {v v' : E} {w w' : F} (h : r v w) (k : r v' w') : dist w w' = dist v v' := by
    simp only [dist_eq_norm, norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right,
      hi h h, hi h k, hi k h, hi k k]
  choose g hg using fun v : {v // ∃ w, r v w} => v.property
  have ig : Isometry g := isometry_iff_dist_eq.mpr fun v v' => dst (hg v) (hg v')
  let f := hd.extend g
  have cf : Continuous f := (hd.uniformContinuous_extend ig.uniformContinuous).continuous
  have eq {v w} (h : r v w) : f v = w := by
    refine (hd.extend_eq ig.continuous ⟨v, w, h⟩).trans ?_
    rw [← dist_eq_zero, dst (hg _) h]
    exact dist_self v
  have cl := isClosed_eq ((cf.comp continuous_fst).inner (𝕜 := ℂ) (cf.comp continuous_snd))
    (continuous_fst.inner continuous_snd)
  have inn (v v' : E) : ⟪f v, f v'⟫_ℂ = ⟪v, v'⟫_ℂ := by
    refine closure_minimal ?_ cl ((hd.prod hd) (v,v'))
    rintro ⟨a,b⟩ ⟨⟨w,h⟩,⟨w',k⟩⟩
    change ⟪f a, f b⟫_ℂ = ⟪a,b⟫_ℂ
    rw [eq h, eq k, hi h k]
  let F : E →ₗ[ℂ] F :=
    { toFun := f
      map_add' := by
        intro a b
        rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
        simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inn]
        ring
      map_smul' := by
        intro c x
        rw [RingHom.id_apply, ← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inn]
        ring }
  exact ⟨F.isometryOfInner inn, fun _ _ => eq⟩

end OAI.NumberTheory.Langlands

end

public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Scalar.Similarity

open ArithmeticIntersections
open scoped InnerProductSpace

variable [Division] {R S : Arith} {s : Scalar R} {t : Scalar S} {c : ℝ}
variable {F : TFun R.B S.B} (h : s.Similarity t F c)
variable {d e : Type} [Fintype d] [Fintype e]
variable {A : Diagram d R.B} {B : Diagram e R.B} {D : Set (Width d)}

include h

theorem pencil (hp : IsPencil s.target D A) : IsPencil t.target D (A.post F.toAF) :=
  hp.post h.tgt.effective h.preserves

theorem family (ha : s.Family D A) : t.Family D (A.post F.toAF) where
  valid := h.tgt
  upper := ha.upper
  pencil := h.pencil ha.pencil

theorem horiz (ha : s.Horizontal A) : t.Horizontal (A.post F.toAF) where
  pencil := h.pencil ha.pencil
  pos := by rw [Diagram.post_obj, h.rank]; exact ha.pos

theorem product {X : Diagram (d ⊕ e) R.B} (hp : s.Product A B X) :
    t.Product (A.post F.toAF) (B.post F.toAF) (X.post F.toAF) :=
  hp.post_tensor h.tgt.effective F h.preserves

variable [PencilExtension.{0}]

theorem rank_post (ha : s.Family D A) :
    euler brank D (A.post F.toAF) = euler brank D A := by
  refine (h.family ha).isRank.eq_of_eval ha.upper ha.isRank.poly (fun W hw => ?_)
  rw [Diagram.post_obj, h.rank, ha.isRank.eval hw]

theorem degree_post (ha : s.Family D A) :
    euler bdeg D (A.post F.toAF) = fun W => c * euler bdeg D A W := by
  refine (h.family ha).isDegree.eq_of_eval ha.upper
    (.mul (.const _) ha.isDegree.poly) (fun W hw => ?_)
  rw [Diagram.post_obj, h.degree, ha.isDegree.eval hw, Complex.ofReal_mul]

theorem gram_post (ha : s.Horizontal A) (x y : d → ℂ) :
    gram (A.post F.toAF) x y = c * gram A x y := by
  rw [gram, gram, h.degree_post (ha.family h.src), Diagram.post_obj, h.rank, dxy, dxy]
  ring

variable [Division.Laws]

theorem pair_post (ha : s.Horizontal A) (hb : s.Horizontal B) (x : d → ℂ) (y : e → ℂ) :
    t.pair (A.post F.toAF) (B.post F.toAF) x y = c * s.pair A B x y := by
  have hx := ha.product_cross h.src hb
  rw [(h.horiz ha).pair_eq h.tgt (h.horiz hb) (h.product hx),
    h.gram_post (ha.cross h.src hb), ha.pair_eq h.src hb hx]

theorem exists_isometry {E : Space R} {G : Space S} (he : s.IsHeight E) (hg : t.IsHeight G) :
    ∃ i : E.H →ₗᵢ[ℂ] G.H, ∀ ⦃d : Type⦄ [Fintype d] ⦃A : Diagram d R.B⦄,
      s.Horizontal A → ∀ x, (Real.sqrt c : ℂ) • i (E.vec A x) = G.vec (A.post F) x := by
  have hc : (Real.sqrt c : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 h.pos).ne'
  let r (v : E.H) (w : G.H) := ∃ (d : Type) (_ : Fintype d) (A : Diagram d R.B) (x : d → ℂ),
    s.Horizontal A ∧ v = E.vec A x ∧ (Real.sqrt c : ℂ) • w = G.vec (A.post F) x
  suffices ∃ i : E.H →ₗᵢ[ℂ] G.H, ∀ ⦃v w⦄, r v w → i v = w by
    obtain ⟨i,hi⟩ := this
    refine ⟨i, fun d _ A ha x => ?_⟩
    let w := (Real.sqrt c : ℂ)⁻¹ • G.vec (A.post F) x
    have e : (Real.sqrt c : ℂ) • w = _ := smul_inv_smul₀ hc _
    rw [hi ⟨_, _, A, x, ha, rfl, e⟩, e]
  apply isometry_from_inner
  · apply he.dense.mono
    rintro _ ⟨A,ha,rfl⟩
    exact ⟨_, _, _, A, _, ha, rfl, smul_inv_smul₀ hc _⟩
  · rintro _ _ w w' ⟨_,_,A,_,ha,rfl,e⟩ ⟨_,_,B,_,hb,rfl,f⟩
    rw [he.inner_vec hb ha]
    apply mul_left_cancel₀ (show (c : ℂ) ≠ 0 by exact_mod_cast h.pos.ne')
    rw [← h.pair_post hb ha, ← hg.inner_vec (h.horiz hb) (h.horiz ha), ← e, ← f,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, Real.mul_self_sqrt h.pos.le]

variable [R.Coherent] [S.Coherent]

/-- The induced isometry. Post-composition on families multiplies vectors
under this map by `√c`. -/
def isometry : s.H →ₗᵢ[ℂ] t.H :=
  (h.exists_isometry h.src.isHeight h.tgt.isHeight).choose

theorem vec_post (ha : s.Horizontal A) (x : d → ℂ) :
    t.vec (A.post F) x = (Real.sqrt c : ℂ) • h.isometry (s.vec A x) :=
  ((h.exists_isometry h.src.isHeight h.tgt.isHeight).choose_spec ha x).symm

omit h in
theorem vec_post_one (k : s.Similarity t F 1) (ha : s.Horizontal A) (x : d → ℂ) :
    t.vec (A.post F) x = k.isometry (s.vec A x) := by
  rw [k.vec_post ha, Real.sqrt_one, Complex.ofReal_one, one_smul]

end OAI.NumberTheory.Langlands.ED.Scalar.Similarity

end
