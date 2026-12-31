module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Ledger
public import OAI.NumberTheory.Langlands.Tensor.TensorAdelic
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.CpTariff
import OAI.NumberTheory.Langlands.Tensor.ComparisonChange
import OAI.NumberTheory.Langlands.WeightSum
import OAI.NumberTheory.Langlands.Place.ExtendEmbedding

/-!
# Building thermal ledgers from the Euclidean adelic result
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open MeasureTheory Tensor Bose Thread

private lemma ae_support {X : Type} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) (hμ : μ.InnerRegular) :
    ∀ᵐ x ∂μ, x ∈ μ.support := by
  change μ μ.supportᶜ = 0
  by_contra pne
  obtain ⟨K, hK, c, pos⟩ :=
    μ.isOpen_compl_support.measurableSet.exists_lt_isCompact (pos_iff_ne_zero.mpr pne)
  apply pos.ne'
  apply compl_mem_ae_iff.mp
  apply c.isLindelof.compl_mem_sets_of_nhdsWithin
  intro x hx
  obtain ⟨U, hU, z⟩ := μ.notMem_support_iff_exists.mp (hK hx)
  exact ⟨U, nhdsWithin_le_nhds hU, compl_mem_ae_iff.mpr z⟩

private lemma homogeneous_over {K L : Type} [Field K] [Field L]
    {H : Price Space L} (h : H.Homogeneous) (i : K →+* L) :
    (H.over i).Homogeneous := by
  intro r hr
  apply Price.ext
  intro α _ A t
  simpa only [Price.along_eval, Price.scale_eval, Price.over_eval] using
    congrArg (fun q : Price Space L => q.eval A (i ∘ t)) (h r hr)

theorem ledger_proof (a : EuclideanAdelic) : LedgerAPI where
  make {K E} _ _ _ _ f emb h := by
    let Tag := fun v : FinPlace K => ↥(v.over f)
    let J := Σ v, Tag v
    let p (j : J) : FinPlace E := j.2.1
    have hp (j) : (p j).restrict f = j.1 := ((p j).mem_over ..).mp j.2.2
    have inj : Function.Injective p := by
      rintro ⟨v, w⟩ ⟨u, t⟩ e
      have vu : v = u :=
        (hp ⟨v, w⟩).symm.trans (by rw [e]; exact hp ⟨u, t⟩)
      subst u
      cases (Subtype.ext e : w = t)
      rfl
    have ext (j) := Place.exists_extend_embedding f
      (show (p j).toPlace.restrict f = j.1.toPlace from congrArg _ (hp j))
      (emb j.1) (h j.1)
    choose g hg he using ext
    let τ := fun (i : Index) (v : FinPlace K) => cpTariff v.p i.b⁻¹ (inv_pos.mpr i.b_pos)
    have rel (i : Index) (j : J) : (τ i j.1).Realizes (p j).toPlace (g j) := by
      have pe : j.1.p = (p j).p :=
        (congrArg _ (hp j).symm).trans ((p j).p_restrict f)
      exact cpTariff_realizes _ _ _ _ (congrArg _ pe) _ (hg j)
    let incl := (IsAlgClosed.lift (R := ℚ) (S := E) (M := AlgebraicClosure ℚ)).toRingHom
    obtain ⟨H, hH⟩ := @a Space _ _ _ (AlgebraicClosure ℚ) _ _ (by
      convert! AlgebraicClosure.instIsAlgClosure ℚ using 1)
    have laws (i : Index) := hH.laws incl (fun j => (p j).toPlace)
      (fun _ _ e => inj (Place.finite_inj.mp e)) (fun _ => trivial) g _ (rel i)
    choose μ hμ using laws
    exact ⟨{
      H := H.over incl
      law := hH.toMetricLaw.over (Tariff.compatible_trivial incl)
      hom := homogeneous_over hH.homogeneous incl
      Tag := Tag
      nonempty v := by
        obtain ⟨w, rfl⟩ := FinPlace.restrict_surjective f v
        exact ⟨⟨w, (w.mem_over ..).mpr rfl⟩⟩
      place := p
      inj := inj
      sum v := ((v.over f).sum_attach (fun w => w.toPlace.weight)).trans (v.sum_weight_over f)
      g := g
      norm := hg
      extendsEmb := he
      τ := τ
      side _ _ := rfl
      scale _ _ := rfl
      abs _ _ _ := rfl
      μ := μ
      localLaw i := (hμ i).localLaw
      ae i j := ae_support _ ((hμ i).localLaw j).innerRegular
      budget i := (hμ i).budget
    }⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
