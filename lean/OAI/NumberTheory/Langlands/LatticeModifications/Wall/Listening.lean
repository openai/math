module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AuditoriumAPI.Auditorium
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LiningAPI.Lining
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Residency

/-! # Lifting a tune through an étale layer -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory
open scoped RingTheory

noncomputable section
namespace Osc

variable {G : Ground} {F : FieldOver G} (Q : Osc F)

def hush : Ideal Q.poolBall where
  carrier := {x | Q.pnBall x < 1}
  zero_mem' := (norm_zero (E := Q.B)).trans_lt zero_lt_one
  add_mem' {x y} hx hy := (IsUltrametricDist.norm_add_le_max x.val y.val).trans_lt
    (max_lt hx hy)
  smul_mem' c x hx := (norm_mul_le c.val x.val).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg _) c.property).trans_lt hx)

abbrev floor : G.Alg := CommAlgCat.of G.k (Q.poolBall ⧸ Q.hush)

def down : Q.poolBall ⟶ Q.floor := CommAlgCat.ofHom (Ideal.Quotient.mkₐ _ _)

lemma down_zero (x) : Q.down x = 0 ↔ Q.pnBall x < 1 :=
  Ideal.Quotient.eq_zero_iff_mem

instance : PerfectRing Q.floor G.p := by
  have : IsReduced Q.floor := by
    refine Q.hush.isRadical_iff_quotient_reduced.mp ((Ideal.isRadical_iff_pow_one_lt
      2 (by decide)).mpr ?_)
    intro x h
    change ‖x.val ^ 2‖ < 1 at h
    change ‖x.val‖ < 1
    rw [NormPowClass.norm_pow_eq] at h
    exact lt_of_not_ge fun e => h.not_ge (one_le_pow₀ e)
  refine ⟨?_, ?_⟩
  · cases subsingleton_or_nontrivial Q.floor
    · exact fun _ _ _ => Subsingleton.elim ..
    · have : CharP Q.floor G.p :=
        charP_of_injective_algebraMap (algebraMap G.k Q.floor).injective _
      exact frobenius_inj ..
  · intro x
    obtain ⟨y,hy⟩ := Ideal.Quotient.mkₐ_surjective G.k Q.hush x
    obtain ⟨z,rfl⟩ := (PerfectRing.bijective_frobenius (p := G.p)).2 y
    exact ⟨Q.down z,(map_pow _ _ _).symm.trans hy⟩


variable {A : G.Alg}

lemma hush_div (t : unitBall F.K) (ht : (t : F.K) ≠ 0)
    (x : Q.poolBall) (hx : x ∈ Q.hush) :
    ∃ n : ℕ, Q.incl.ball t ∣ x ^ n := by
  have p : 0 < ‖(t : F.K)‖ := norm_pos_iff.mpr ht
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one p (show ‖x.val‖ < 1 from hx)
  let y := (t : F.K)⁻¹ • x.val ^ n
  have hy : ‖y‖ ≤ 1 := by
    unfold y
    rw [norm_smul,norm_inv,NormPowClass.norm_pow_eq]
    exact (inv_mul_le_one₀ p).mpr hn.le
  refine ⟨n,⟨y,hy⟩,Subtype.ext ?_⟩
  change x.val ^ n = algebraMap F.K Q.B (t : F.K) * y
  rw [← Algebra.smul_def]
  exact (smul_inv_smul₀ ht _).symm

lemma down_factor (φ : Q.poolBall ⟶ A)
    (h : ∀ x ∈ Q.hush, φ x = 0) :
    ∃ ψ, Q.down ≫ ψ = φ :=
  ⟨CommAlgCat.ofHom (Ideal.Quotient.liftₐ _ φ.hom h),rfl⟩


lemma down_dive (φ : Q.poolBall ⟶ A)
    (t : unitBall F.K) (ht : (t : F.K) ≠ 0)
    (u : G.line Q.poolBall)
    (hu : core.proj G.p _ u = Q.incl.ball t)
    (e : G.line.map φ u = (0 : G.Coord A)) :
    ∃ ψ, Q.down ≫ ψ = φ := by
  have : IsReduced (core G.p A) := (isReduced_iff_pow_one_lt G.p
    (Fact.out : G.p.Prime).one_lt).mpr (fun x hx =>
      (pfrobEquiv (core G.p A) G.p).injective
        ((show pfrobEquiv _ G.p x = 0 from hx).trans (map_zero _).symm))
  let g := inv (core.proj G.p Q.poolBall) ≫ core.map G.p φ
  have fac : φ = g ≫ core.proj G.p A := by rw [Category.assoc,core.map_proj,
    IsIso.inv_hom_id_assoc]
  have hz : g (Q.incl.ball t) = 0 := by
    erw [← hu, ← ConcreteCategory.comp_apply, IsIso.hom_inv_id_assoc]
    exact e
  refine Q.down_factor _ fun x hx => ?_
  obtain ⟨n,y,hy⟩ := Q.hush_div t ht x hx
  have h : g x = 0 := IsNilpotent.eq_zero ⟨n, by
    rw [← map_pow,hy,map_mul,hz,zero_mul]⟩
  rw [fac,ConcreteCategory.comp_apply,h,map_zero]

lemma down_fades : Fades Q.down := fun _ => (Q.down_zero _).mpr

lemma down_epimorph {f g : Q.floor ⟶ A} (h : Q.down ≫ f = Q.down ≫ g) : f = g := by
  ext x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mkₐ_surjective G.k Q.hush x
  exact ConcreteCategory.congr_hom h y

end Osc


private lemma pbij (G : Ground) (A : G.Alg) [PerfectRing A G.p] :
    Function.Bijective (core.proj G.p A) :=
  (ConcreteCategory.isIso_iff_bijective _).mp inferInstance

public theorem listening (R : Roster) [LiningAPI R] : AuditoriumAPI R where
  seated := by
    intro S O D F C Q v r t ht x
    have nn : (t : F.K) ≠ 0 := fun e =>
      (show -Real.log ‖(t : F.K)‖ = 0 by rw [e];simp).not_gt ht
    have lt : ‖(t : F.K)‖ < 1 := lt_of_not_ge fun h =>
      (neg_pos.mp ht).not_ge (Real.log_nonneg h)
    obtain ⟨u,hu⟩ := (pbij R.toGround Q.poolBall).2 (Q.incl.ball t)
    have hz : R.line.map Q.down u = (0 : R.Coord Q.floor) := by
      apply (pbij R.toGround _).1
      rw [map_zero]
      simp only [show core.proj R.p _ (R.line.map Q.down u) =
          Q.down (core.proj R.p _ u) from ConcreteCategory.congr_hom (core.map_proj R.p Q.down) u,hu]
      exact Q.down_fades _ ((Q.incl.bound t.val).trans_lt lt)
    let B := x.resident Q.down_fades
    let X := R.line ×ₛ S.atlas O.level
    let w : X Q.poolBall := (u, (S.forget le_top).app x.penthouse)
    let Z := Set.range (r.pick B.inspector)
    have lift (z : Z) : ∃ y, O.forget.app y = w ∧
        O.space.map Q.down y = O.spIncl.app z.val := by
      obtain ⟨g,hg,eg⟩ := LiningAPI.lift v (ofPoint w)
        (Spec.map Q.down) (ofPoint (O.spIncl.app z.val)) (by
          apply ext_spec
          erw [comp_app,ofPoint_id,comp_app,Spec.map_app,Category.comp_id]
          refine Prod.ext (z.val.property.trans hz.symm) ?_
          rcases z with ⟨_,d,rfl⟩
          change O.spBase.app _ = (S.atlas _).map _ ((S.forget _).app _)
          rw [r.base, ← Space.Hom.naturality]
          exact congrArg _ (x.resident_data ..))
        (fun h => Q.down_epimorph h)
        (fun φ => Q.down_dive φ t nn u hu)
      refine ⟨g.app (𝟙 _), ?_, ?_⟩
      · erw [← comp_app,hg,ofPoint_id]
      · erw [← g.naturality, Spec_map, Category.id_comp]
        conv => lhs; arg 2; rw [← Category.comp_id Q.down, ← Spec.map_app]
        erw [← comp_app,eg,ofPoint_id]
    choose y hy ey using lift
    let k : LocallyConstant D.Stone Z :=
      ⟨fun d => ⟨_,d,rfl⟩, (IsLocallyConstant.iff_exists_open _).mpr
        fun d => ⟨_,r.lc B.inspector (r.pick B.inspector d),
          rfl,fun _ h => Subtype.ext h⟩⟩
    refine ⟨k.map y, fun d => ?_, ?_⟩
    · exact (congrArg (core.proj R.p _) (congrArg Prod.fst (hy (k d)))).trans hu
    intro d f
    let a := O.space.map f.poolBallMap (y (k d))
    have ha : O.forget.app a = X.map f.poolBallMap w := by
      rw [O.forget.naturality,hy]
    refine ⟨?_,(congrArg Prod.snd ha).trans ?_,?_⟩
    · refine (congrArg (core.proj R.p _) (congrArg Prod.fst ha)).trans ?_
      refine (ConcreteCategory.congr_hom (core.map_proj _ _) u).trans ?_
      rw [ConcreteCategory.comp_apply,hu]
      exact congrArg (fun g => g.ball t) f.comp_incl
    · exact ((S.forget _).naturality _ _).symm.trans (congrArg _ (x.penthouse_eval f))
    · obtain ⟨ψ,hψ⟩ := Q.down_factor (f.poolBallMap ≫ F.red) (fun x hx =>
        F.residue_eq_zero.mpr ((f.bound x.val).trans_lt hx))
      change O.space.map F.red (O.space.map _ (y (k d))) = _
      rw [← Space.map_comp, ← hψ, Space.map_comp, ey, ← O.spIncl.naturality]
      change O.spIncl.app (O.sp.map _ (r.pick B.inspector d)) = _
      rw [r.map, Badge.map_inspector]
      congr 3
      exact x.resident_eval _ f _ hψ

end
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
