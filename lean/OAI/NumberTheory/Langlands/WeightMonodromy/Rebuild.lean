module

public import OAI.NumberTheory.Langlands.WeightMonodromy.RankAPI
public import OAI.NumberTheory.Langlands.WD.PureTheory
import OAI.NumberTheory.Langlands.WeightMonodromy.Rebuild.RebuildSingle
import OAI.NumberTheory.Langlands.WeightMonodromy.Rebuild.PairDescent
import OAI.NumberTheory.Langlands.FRep.Inertia
import OAI.NumberTheory.Langlands.FRep.Delta
import OAI.NumberTheory.Langlands.MapPurity
import OAI.NumberTheory.Langlands.WD.MapFiltration
import OAI.NumberTheory.Langlands.WD.TopBasic
import OAI.NumberTheory.Langlands.WD.Endpoints
import OAI.NumberTheory.Langlands.WDCommon
import OAI.NumberTheory.Langlands.SameRoots
import OAI.NumberTheory.Langlands.FRep.FRepJordan

/-!
# Reconstruction and descent over arbitrary coefficients
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Rebuild

open FRep WeilDegree

variable {k l W : Type} [Field k] [CharZero k] [Field l] [CharZero l]
  [Group W] [TopologicalSpace W] [WeilDegree W]

variable {ι : AlgClosure ℚ →+* k} {ι' : AlgClosure ℚ →+* l}
  {X : WD k W} {Y : WD l W} {M : WD (AlgClosure ℚ) W}

private lemma top (hx : (M.map ι).Iso X) (i : ℕ) :
    ((M.top i).map ι).Iso (X.top i) := (M.map_top_iso ι i).trans (hx.top i)

private lemma coinv (hx : (M.map ι).Iso X) :
    (M.coinv.map ι).Iso X.coinv := (M.map_coinv ι).trans hx.coinv

private lemma rat_top {E : IntermediateField ℚ (AlgClosure ℚ)}
    (hr : RationalWD ι E X) (i : ℕ) (g : W) :
    JordanOver ι E ((X.top i).ρ g) := by
  intro j hj
  obtain ⟨σ, rfl⟩ := exists_gal_emb ι j
  let τ : AlgClosure ℚ ≃ₐ[E] AlgClosure ℚ :=
    { σ with commutes' := fun x => ι.injective (hj x x.property) }
  obtain ⟨M, hx, hy⟩ := rationalWD_iff.mp hr τ
  exact sameJordan_of_model (top hx i) (top hy i) g

variable [WD.PureTheory]

lemma inertia : BoundedInertiaDescent where
  extension E _ n := by
    obtain ⟨D, hED, hD, hδ⟩ := exists_uniform_delta E n
    refine ⟨D, hED, hD, ?_⟩
    intro W _ _ _ k _ _ _ ι X w hx hn hr
    let := X.openKer.finite_inertia_quot
    apply pair_descend (WD.PureTheory.split hx) (fun i g _ => rat_top hr i g) _
      (fun x h => ⟨⟨x, hED h⟩, rfl⟩) (QuotientGroup.mk' X.r.inertiaKer)
      (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _).le
    exact (hδ _ hn).map ι

variable [PureFacts] [IsAlgClosed k] [IsAlgClosed l] {w : ℝ}

open Jordan

private lemma model (ι : AlgClosure ℚ →+* k) (hx : X.Pure w) :
    ∃ M : WD (AlgClosure ℚ) W, (M.map ι).Iso X ∧ M.Pure w ∧ M.r.dim = X.r.dim ∧
      (∀ i, (M.top i).dim = (X.top i).dim) ∧ M.coinv.dim = X.coinv.dim ∧
      ∀ g x b, nullity (M.coinv.ρ g) x b = nullity (X.coinv.ρ g) (ι x) b := by
  have hd (i : ℕ) (g : W) : JordanOver ι ⊤ ((X.top i).ρ g) := by
    intro j hj
    obtain rfl : j = ι := RingHom.ext (fun x => hj x trivial)
    exact ⟨SameRoots.refl fun x h => (PureFacts.norm hx i h).1, fun _ _ => rfl⟩
  let := X.openKer.finite_inertia_quot
  obtain ⟨M, he⟩ := pair_descend (WD.PureTheory.split hx) (fun i g _ => hd i g) ι
    (fun x _ => ⟨x, rfl⟩) (QuotientGroup.mk' X.r.inertiaKer)
    (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _).le
    (deltaExpansion_algClosed ι)
  refine ⟨M, he, (WD.pure_map_iff ι M).mp (PureFacts.iso he hx),
    (dim_map _ _).symm.trans he.r.dim, fun i => (dim_map _ _).symm.trans (top he i).dim,
    (dim_map _ _).symm.trans (coinv he).dim, ?_⟩
  intro g x b
  rw [← (coinv he).nullity, nullity_map]

private lemma compare_null (hx : X.Pure w) (hy : Y.Pure w) {n : ℕ}
    (dx : ∀ i, (X.top i).dim ≤ n) (dy : ∀ i, (Y.top i).dim ≤ n)
    (ht : ∀ g, 0 < deg g → deg g ≤ n → ∀ x b,
      nullity (X.coinv.ρ g) (ι x) b = nullity (Y.coinv.ρ g) (ι' x) b) :
    SameWD ι ι' X Y := by
  obtain ⟨M, ex, px, -, tx, -, cx⟩ := model ι hx
  obtain ⟨N, ey, py, -, ty, -, cy⟩ := model ι' hy
  suffices M.Iso N from ⟨M, ex, (this.map ι').trans ey⟩
  exact bounded px py (fun i => (tx i).trans_le (dx i)) (fun i => (ty i).trans_le (dy i))
    fun g hg hn x b => (cx ..).trans ((ht g hg hn x b).trans (cy ..).symm)

lemma reconstruction : Reconstruction where
  algebraic hx ι := by obtain ⟨M, e, -⟩ := model ι hx; exact ⟨M, e⟩
  bounded hx hy dx dy :=
    ⟨by rintro ⟨M, ex, ey⟩ g _ _; exact sameJordan_of_model (coinv ex) (coinv ey) g,
      fun ht => compare_null hx hy dx dy fun g hg hn => (ht g hg hn).nullity⟩
  compare hx hy ht := compare_null hx hy
    (fun i => (WD.isSubquotient_top _ i).dim_le.trans (le_max_left _ _))
    (fun i => (WD.isSubquotient_top _ i).dim_le.trans (le_max_right _ _))
    fun g hg _ => (ht g hg).nullity

lemma rankReconstruction : RankReconstruction where
  compare := by
    intro W _ _ _ k l _ _ _ _ _ _ ι ι' X Y w hx hy hd ht
    obtain ⟨M, ex, px, dx, -, tx, cx⟩ := model ι hx
    obtain ⟨N, ey, py, dy, -, ty, cy⟩ := model ι' hy
    suffices M.Iso N from ⟨M, ex, (this.map ι').trans ey⟩
    apply bounded px py
      (fun i => (M.isSubquotient_top i).dim_le.trans (le_max_left _ _))
      (fun i => (N.isSubquotient_top i).dim_le.trans (le_max_right _ _))
    intro g hg _
    exact rank px py (dx.trans (hd.trans dy.symm)) hg fun x b => by
      rw [cx, cy, tx, ty]
      exact ht g hg x b

end OAI.NumberTheory.Langlands.WeightMonodromy.Rebuild
