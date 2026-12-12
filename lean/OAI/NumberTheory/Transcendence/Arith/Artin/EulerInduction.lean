module

public import OAI.NumberTheory.Transcendence.Arith.Artin.EulerMackey
public import OAI.NumberTheory.Transcendence.Arith.Artin.EulerMultiplicity

/-!
# Local induction

Double cosets of the decomposition group correspond to places above the
given one; stabilizer corresponds to the decomposition group upstairs.
Thus ranks for induction are sums of ranks. Applying also to twists,
obtain induction of Euler polynomials by root multiplicities.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open NumberField Arith Local
namespace Artin

variable {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
  (e : F ≤ L) (v : FinPlace F)

open scoped Classical in
abbrev above := overPlaces (inc e) ({v} : Finset (FinPlace F))

@[simp] theorem mem_above {w} : w ∈ above e v ↔ w.comap (inc e) = v := by
  simp [above]

namespace Double

variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

def point (r : GK F) : qbar →+* Qpbar p :=
  ι.comp (r⁻¹ : GK F).val.toRingHom

theorem point_above (r : GK F) :
    finPlace L (point ι r) ∈ above e (finPlace F ι) := by
  rw [mem_above,comap_finPlace]
  exact ((finPlace_eq_iff ..).mpr (samePlace_pre ι r⁻¹)).symm


theorem exists_point (w : above e (finPlace F ι)) :
    ∃ r : GK F, finPlace L (point ι r) = w := by
  have hw := (mem_above ..).mp w.prop
  have hp : w.val.resPrime.val = p := by
    rw [← FinPlace.resPrime_comap (inc e), hw, resPrime_finPlace]
  obtain ⟨κ,hκ⟩ := pPlace_surjective L p ⟨w,hp⟩
  have hk : finPlace L κ = w := congrArg Subtype.val hκ
  rw [← hk,comap_finPlace] at hw
  obtain ⟨g,r,rfl⟩ := samePlace_iff_orbit.mp ((finPlace_eq_iff ..).mp hw.symm)
  refine ⟨r⁻¹,?_⟩
  rw [← hk,point,inv_inv]
  exact (finPlace_eq_iff ..).mpr (samePlace_post _ _ g)

omit [NumberField F] [NumberField L] in
theorem relate (a b : GK F) (t : GK L) :
    b⁻¹ * (inclusion_GK e t * a) ∈ decompAt F ι ↔
      ∀ x : qbar, ‖point ι b (t.val x)‖ = ‖point ι a x‖ := by
  rw [decompAt,mem_range_resK,(a⁻¹).val.surjective.forall]
  exact forall_congr' fun x => by
    have hx : a.val ((a⁻¹).val x) = x :=
      (DFunLike.congr_fun (congrArg Subtype.val (mul_inv_cancel a)) x)
    change (‖point ι b (t.val (a.val ((a⁻¹).val x)))‖ = ‖point ι a x‖) ↔ _
    rw [hx]

variable (r : above e (finPlace F ι) → GK F)
  (hr : ∀ i, finPlace L (point ι (r i)) = i)
include hr

lemma cover (a : GK F) :
    ∃ i, ∃ t : GK L, ∃ d : decompAt F ι, inclusion_GK e t * (r i * d) = a := by
  let i := (⟨_,point_above e ι a⟩ : above e (finPlace F ι))
  obtain ⟨g,t,h⟩ := samePlace_iff_orbit.mp
    ((finPlace_eq_iff L _ (point ι a)).mp (hr i))
  have hd := (relate e ι a (r i) t).mpr (fun x => by
    rw [← h]
    exact (norm_gqp_apply g _).symm)
  refine ⟨i,t⁻¹,⟨_,hd⟩,?_⟩
  dsimp only
  rw [map_inv,mul_inv_cancel_left,inv_mul_cancel_left]

lemma stab (i j) (t : GK L) :
    (r j)⁻¹ * (inclusion_GK e t * r i) ∈ decompAt F ι ↔
      i = j ∧ t ∈ decompAt L (point ι (r i)) := by
  rw [relate,decompAt,mem_range_resK]
  constructor
  · intro h
    have he : i = j := by
      apply Subtype.ext
      rw [← hr, ← hr, finPlace_eq_iff]
      intro x hx
      rw [← h,(mem_GK L).mp t.prop x hx]
    subst j; exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩; exact h

end Double

variable {k : Type} [Field k]

theorem localRank_ind (A : Artin k (GK L)) :
    (A.ind e).localRank v = ∑ w ∈ above e v, A.localRank w := by
  let ι := pointAt v
  choose r hr using Double.exists_point e ι
  rw [← show finPlace F ι = v from finPlace_pointAt _, localRank_finPlace, ind,
    A.finrank_coind_invariants _ _ _ _ _
      (Double.cover e ι r hr) (Double.stab e ι r hr), ← Finset.sum_attach (above e _)]
  apply Finset.sum_congr rfl
  intro i _
  exact (A.localRank_finPlace _).symm.trans (congrArg A.localRank (hr i))

open scoped Classical in
theorem sum_localRank_ind (A : Artin k (GK L)) (S : Finset (FinPlace F)) :
    ∑ v ∈ S, (A.ind e).localRank v =
      ∑ w ∈ overPlaces (inc e) S, A.localRank w := by
  simp only [localRank_ind]
  rw [← Finset.sum_biUnion]
  · apply Finset.sum_congr _ (by intros; rfl)
    ext w; simp
  · intro v _ u _ hne
    exact Finset.disjoint_left.mpr fun w hw hw' =>
      hne (((mem_above ..).mp hw).symm.trans ((mem_above ..).mp hw'))

theorem r_ind (A : Artin k (GK L)) (p : ℕ) : (A.ind e).r p = A.r p := by
  rw [r,r,sum_localRank_ind,overPlaces_pPlaces]


theorem r_overQ (A : Artin k (GK L)) (p : ℕ) : A.overQ.r p = A.r p :=
  r_ind ..

open Polynomial

variable (A : Artin qbar (GK L))

omit [NumberField F] in
theorem character_ind_twist (χ : CFT.GalChar F) :
    ((A.ind e).twist χ).character =
      ((A.twist (χ.baseChange e)).ind e).character := by
  rw [character_twist_tensor, ← A.character_tensor_ind]
  rw [← CFT.GalChar.toArtin_baseChange]
  exact character_ind_congr e (A.character_twist_tensor (χ.baseChange e)).symm

/-- Local Artin formalism. -/
theorem localPoly_ind :
    (A.ind e).localPoly v =
      ∏ w ∈ above e v, (A.localPoly w).comp (X ^ w.relF (inc e)) := by
  have hw (w : FinPlace L) (_ : w ∈ above e v) :=
    (A.good_localPoly w).comp (w.relF_pos (inc e))
  refine (good_localPoly ..).ext (Euler.Good.finset hw) fun z hz => ?_
  obtain ⟨χ,he,hχ⟩ := CFT.exists_atPrime v z hz
  have hn := hz.isUnit.ne_zero
  rw [mult_localPoly _ _ χ z hn he, localRank_congr _ (character_ind_twist e A χ),
    localRank_ind, Euler.Good.mult_finset hw]
  refine Finset.sum_congr rfl fun w hm => ?_
  rw [(A.good_localPoly w).mult_comp (w.relF_pos (inc e)) _ hn,
    mult_localPoly A _ _ _ (pow_ne_zero _ hn) (hχ e w ((mem_above ..).mp hm))]


end Artin

end OAI.NumberTheory.Transcendence
