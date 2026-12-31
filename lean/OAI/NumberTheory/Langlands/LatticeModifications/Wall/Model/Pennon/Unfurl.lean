module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Pennon
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Shawm

/-!
# Vertical class operations and deployment

Unit, scalar, product, frame hom; section compatibility is also
a special case of the last. Thus after equipping actual
representative lines with pennons one needn't guess which
representatives to use to implement vertical pricing.
-/

noncomputable section

open scoped TensorProduct

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Pennon
open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S} {N : Precision S}
  {M : Model O T} {A : R.Alg}
  {s : M.FlexLift N} {L L' : VLine M.param}

private lemma split {K : Type} [Field K] [Algebra R.k K] {x y : M.space (.of R.k K)}
    {e a} (h : s.Edge e a x y) :
    M.flexBase.app x = (0 : R.Coord (.of R.k K)) ∨
    (IsUnit (M.param.val x) ∧ IsUnit (M.param.val y)) := by
  rw [h.val,and_self]
  by_cases hx : M.param.val x = 0
  · exact .inl (Rattle.proj_injective_domain _ (hx.trans (map_zero (core.proj _ _).hom).symm))
  · exact .inr ((isUnit_iff_ne_zero (G₀ := K)).mpr hx)


variable [IsReduced A] {x y : M.space A} {e : S.inputs A} {a : S.Actor O.level A}
  (h : s.Edge e a x y)

public lemma respects (p : Pennon s L) (q : Pennon s L')
    (g : L.line.sheaf ⟶ L'.line.sheaf)
    (hg : ∀ ⦃A⦄ (x : M.space A) (hx),
      g.hom.app x (L.frame x hx).vec = (L'.frame x hx).vec)
    (l) :
    g.hom.app y (p.act h l) = q.act h (g.hom.app x l) := by
  refine ext_field L'.line.isLine.isBundle ?_
  intro K _ _ f
  rw [q.natural,← g.hom.naturality,← g.hom.naturality,p.natural]
  rcases split (h.map f) with hx | ⟨hx,hy⟩
  · rw [p.special _ hx,q.special _ hx]
    exact g.app_act _ _
  · let ℓ := L.line.val.sheaf.map (x := x) f rfl l
    change g.hom.app _ (p.act (h.map f) ℓ) = q.act (h.map f) (g.hom.app _ ℓ)
    erw [← (L.frame _ hx).coeff_smul_vec ℓ,map_smul,
      p.frame _ hx hy,g.hom.app_smul,g.hom.app_smul,hg,hg,map_smul,q.frame _ hx hy]

public lemma flag (p : Pennon s L) (b : L.Sec)
    (hb : L.line.sheaf.Inv b) (he : L.Extends b) :
    p.act h (b.eval x) = b.eval y := by
  refine ext_field L.line.isLine.isBundle ?_
  intro K _ _ f
  rw [p.natural,b.naturality,b.naturality]
  rcases split (h.map f) with hx | ⟨hx,hy⟩
  · rw [p.special _ hx]
    exact hb _
  · rw [he _ hx,he _ hy,p.frame _ hx hy]


public lemma unit (p : Pennon s (VLine.one _)) (l : A) :
    p.act h l = l := by
  let b := QC.Sec.ofHom (𝟙 (QC.unit M.space))
  have e : l • b.eval x = l := mul_one _
  erw [← e,(p.act h).map_smul,p.flag h b (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl)]
  rfl

public lemma scalar (p : Pennon s (VLine.scalar _)) (l : A) :
    p.act h l = l := by
  let L := VLine.scalar M.param
  refine ext_field L.line.isLine.isBundle ?_
  intro K _ _ f
  erw [p.natural]
  rcases split (h.map f) with hx | ⟨hx,hy⟩
  · rw [p.special _ hx]; rfl
  · let ℓ := L.line.val.sheaf.map (x := x) f rfl l
    change p.act (h.map f) ℓ = (show CommAlgCat.of R.k K from ℓ)
    erw [← (L.frame _ hx).coeff_smul_vec ℓ,map_smul,p.frame _ hx hy,
      ← VLine.extends_scalar,← VLine.extends_scalar]
    exact congrArg (_ • ·) (h.map f).val


omit [IsReduced A] in
private lemma pure_generic (p : Pennon s L) (q : Pennon s L') (r : Pennon s (L.mul L'))
    (hx : IsUnit (M.param.val x))
    (l : L.line.val.sheaf.obj x) (m : L'.line.val.sheaf.obj x) :
    r.act h (l ⊗ₜ[A] m) = (p.act h l) ⊗ₜ[A] (q.act h m) := by
  have hy : IsUnit (M.param.val y) := by rwa [h.val]
  rw [← (L.frame _ hx).coeff_smul_vec l, ← (L'.frame _ hx).coeff_smul_vec m,
    TensorProduct.smul_tmul_smul]
  erw [(r.act _).map_smul,map_smul,map_smul,p.frame _ hx hy,q.frame _ hx hy,
    TensorProduct.smul_tmul_smul]
  exact congrArg (_ • ·) (r.frame h hx hy)

public lemma pure (p : Pennon s L) (q : Pennon s L') (r : Pennon s (L.mul L'))
    (l : L.line.val.sheaf.obj x) (m : L'.line.val.sheaf.obj x) :
    r.act h (l ⊗ₜ[A] m) = (p.act h l) ⊗ₜ[A] (q.act h m) := by
  refine ext_field (L.mul L').line.isLine.isBundle ?_
  intro K _ _ f
  erw [r.natural]
  change r.act (h.map f) ((L.line.val.sheaf.map f rfl l) ⊗ₜ[_] (L'.line.val.sheaf.map f rfl m)) =
    (L.line.val.sheaf.map f rfl _) ⊗ₜ[_] (L'.line.val.sheaf.map f rfl _)
  rw [p.natural,q.natural]
  rcases split (h.map f) with hx | ⟨hx,_⟩
  · rw [p.special _ hx,q.special _ hx,r.special _ hx]; rfl
  · exact pure_generic _ _ _ _ hx _ _

public lemma twin (p : Pennon s L)
    {N' : Precision S} {s' : M.FlexLift N'} (q : Pennon s' L) {e'}
    (k : s'.Edge e' a x y) : p.act h = q.act k := by
  ext ℓ
  refine ext_field L.line.isLine.isBundle ?_
  intro K _ _ f
  rw [p.natural,q.natural]
  rcases split (h.map f) with hx | ⟨hx,hy⟩
  · rw [p.special _ hx,q.special _ hx]
  · erw [← (L.frame _ hx).coeff_smul_vec (L.line.val.sheaf.map f rfl ℓ),
      map_smul,map_smul,p.frame _ hx hy,q.frame _ hx hy]

public lemma variable_offset (v : M.Valid) {N' : Precision S} (s' : M.FlexLift N') {e'}
    (eq : T.adjust N (M.flexBase.app x) e = T.adjust N' (M.flexBase.app x) e') :
    s.Edge e a x y → s'.Edge e' a x y := by
  rintro ⟨hx,rfl⟩
  refine ⟨by rwa [← eq],offset_ext v ?_ ?_⟩
  · rw [s'.over,s.over]; exact O.lift_congr eq.symm rfl rfl
  · intro _ f z
    rw [s'.t,← M.flexBase.naturality] at z
    rw [s'.natural,s.natural,s'.special _ _ _ _ z,s.special _ _ _ _ z]

public lemma nominal_edge (s : M.FlexLift N) (v : M.Valid)
    {c} (i : M.gd.Edge c x y) : s.Edge 0 c.actor x y := by
  obtain ⟨rfl,rfl⟩ := i
  refine ⟨by erw [T.adjust_zero,← M.input_eq]; exact c.fits,offset_ext v ?_ ?_⟩
  · rw [s.over]
    exact (O.lift_congr (T.adjust_zero _ _) rfl rfl).trans (M.equivariant.act ..).symm
  · intro _ f z
    rw [s.t,← M.flexBase.naturality] at z
    rw [s.natural,s.special _ _ _ _ z]
    exact (M.act.map_act ..).symm

public lemma nominal (p : Pennon s L) {c} (i : M.gd.Edge c x y) (hc : c.actor = a) :
    p.act h = L.line.sheaf.act i := by
  subst a
  ext ℓ
  refine ext_field L.line.isLine.isBundle ?_
  intro K _ _ f
  rw [p.natural,L.line.sheaf.map_act f i (i.map f) rfl rfl rfl]
  rcases split (h.map f) with hx | ⟨hx,hy⟩
  · rw [p.special _ hx]
    obtain ⟨rfl,rfl⟩ := i
    rfl
  · erw [← (L.frame _ hx).coeff_smul_vec (L.line.val.sheaf.map f rfl ℓ),
      map_smul,map_smul,p.frame _ hx hy,L.act _ hx hy]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Pennon
