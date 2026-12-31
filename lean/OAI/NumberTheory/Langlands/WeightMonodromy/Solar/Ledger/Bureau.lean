module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Ledger.Mixture
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.License

/-!
# Office from a ledger and a nonempty set of measured places
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Ledger

open Tensor Thread Bose _root_.MeasureTheory _root_.NumberField
open scoped Classical

variable {K : GField} {E : Type} [Field E] [NumberField E]
  {f : K →+* E} {emb : ∀ v : FinPlace K, K →+* Cp v.p}
  (D : Ledger f emb)

variable [ThreadAPI]

def station (v : FinPlace K) : Station K v (𝓞 E) where
  T := D.localThermal v
  M := (ThreadAPI.model _).some
  cast := D.localCast v
  rated := ⟨fun i _ => D.abs i v, fun i _ => D.scale i v⟩

def center : Port (𝓞 E) where
  K := E
  T := .generic D.law
  M := (ThreadAPI.model _).some
  cast _ := algebraMap (𝓞 E) E

/-- A finite integrable upper bound of given expectation. -/
private def quote {R : Type} [CommRing R] (i : Index) (s : Sheet Space R)
    (P : Port R) (a : ℝ) : Prop :=
  ∃ u : P.T.Sample i → ℝ, Integrable u (P.T.μ i) ∧ (∀ w, P.cost i w s ≤ u w) ∧
    ∫ w, u w ∂(P.T.μ i) = a

variable (t : Finset (FinPlace K))

private lemma pay [ScoreBudgetAPI] [SheetAPI]
    (ne : t.Nonempty) {s s' : Sheet Space (𝓞 E)}
    (i : Index) (W : ℝ) (hW : ∑ z ∈ t, z.toPlace.weight = W)
    (st : Stamp (W*i.b) (roof E) s s' 1)
    (a : FinPlace K → ℝ)
    (h : ∀ z ∈ t, quote i s (D.station z).port (a z))

    (w : D.center.T.Sample i) :
    D.center.cost i w s' ≤ ↑((∑ z ∈ t, z.toPlace.weight * a z) / W) := by
  choose u int bound eq using fun z : t => h z z.property
  have hs : (∑ z : t, z.val.toPlace.weight * ∫ x, u z x ∂((D.station z).port.T.μ i)) =
      ∑ z ∈ t, z.toPlace.weight * a z := by
    simp only [eq]
    exact Finset.sum_attach t (fun z => z.toPlace.weight * a z)
  rw [← hs]
  exact D.balance t ne i W hW st u int bound

structure Manned (O : Office (𝓞 E) (FinPlace K)) : Prop where
  wt : O.wt = fun v => v.toPlace.weight
  center : O.star = D.center
  measured : ∀ v ∈ t, O v = (D.station v).port
  outside : ∀ v ∉ t, O v = D.center
  house : O.house = roof E

theorem bureau [ScoreBudgetAPI] [ScoreAPI] [SheetAPI]
    (ne : t.Nonempty) {b : FinPlace K} (hb : b ∉ t) :
    ∃ O, D.Manned t O := by
  let P (v : FinPlace K) := if v ∈ t then (D.station v).port else D.center
  have yes (v) (hv : v ∈ t) : P v = (D.station v).port := ite_eq_left hv
  have no (v) (hv : v ∉ t) : P v = D.center := ite_eq_right hv
  have pb := no b hb
  refine ⟨{
    atV := P
    base := b
    marked := t
    clone := fun v hv => (no v hv).trans pb.symm
    single := by rw [pb]; exact Thermal.generic_single _
    hom := by rw [pb]; exact Thermal.generic_homogeneous _ D.hom
    wt := fun v => v.toPlace.weight
    nonneg := fun _ => (Place.weight_pos _).le
    mass := ∑ v ∈ t, v.toPlace.weight
    mass_pos := Finset.sum_pos (fun _ _ => Place.weight_pos _) ne
    total := rfl
    house := roof E
    one := roof_one
    dom := ?_
    balance := ?_
  }, rfl, pb, yes, no, rfl⟩
  · intro i s v
    rw [pb]
    by_cases hv : v ∈ t
    · rw [yes v hv]
      exact fun w _ => D.dom v s i w
    · rw [no v hv]
      intro w w'
      change Unit at w w'
      cases w; cases w'; exact le_rfl

  · intro i s s' st u int bound
    let a (z) := ∫ x, u z x ∂((P z).T.μ i)
    rw [pb]
    refine D.pay t ne i _ rfl st a (fun z hz => ?_)
    rw [← yes z hz]
    exact ⟨u z, int z hz, bound z hz, rfl⟩

/-- Certified slot at v, uniformly for every tag. -/
def Certified (v : FinPlace K) (q : ℕ) {A : Type} (y : A → 𝓞 E) : Prop :=
  ∀ t, ResSlot q (fun a => D.g ⟨v,t⟩ (y a))

variable {D t} {O : Office (𝓞 E) (FinPlace K)}

lemma Manned.int (m : D.Manned t O) (x : 𝓞 E) (v) (i) (w) :
    ((O v).T.τ i w).abs ((O v).cast ((O v).T.tag i w) x) ≤ 1 := by
  revert w
  by_cases hv : v ∈ t
  · rw [m.measured v hv]
    rintro ⟨j,p⟩
    exact (D.abs i v (D.g ⟨v,j⟩ x)).trans_le (D.small _ x)
  · rw [m.outside v hv]
    intro _
    change AbsoluteValue.trivial (x : E) ≤ _
    by_cases h : (x : E) = 0
    · rw [h, map_zero]; exact zero_le_one
    · exact (AbsoluteValue.trivial_apply h).le

variable [FreshAPI] {A : Type} [Finite A] [Nonempty A] {y : A → 𝓞 E} {q : ℕ}
    {v : FinPlace K}

lemma Certified.station (h : D.Certified v q y) :
    (D.station v).T.Slot q ((D.station v).port.tint y) :=
  fun i w => (h ((D.station v).T.tag i w)).fresh
    ((D.station v).T.law i w) ((D.station v).T.side i w) ((D.station v).rated.abs i w)

lemma Certified.center (h : D.Certified v q y) :
    D.center.T.Slot q (D.center.tint y) := by
  intro i _
  let k := Classical.arbitrary (D.Tag v)
  obtain ⟨p, hp⟩ := (D.ae i ⟨v,k⟩).exists
  have c := (D.localLaw i ⟨v,k⟩).support p hp
  have ho : D.H.over (.id E) = D.H := by
    apply Price.ext
    intro _ _ _ _
    rw [Price.over_eval]
    rfl
  exact FreshAPI.generic (p := D.H) (r := p) (D.side i v)
    (.id E) (D.g ⟨v,k⟩) (by rw [ho]; exact c.toDominatedBy)
    (fun (_ : Unit) a => (y a : E))
    ((h k).fresh c.toMetricLaw (D.side i v) (D.abs i v))

lemma Manned.slot (m : D.Manned t O) (ne : t.Nonempty)
    (h : ∀ v ∈ t, ∃ q, 2 ≤ q ∧ D.Certified v q y)
    (v : FinPlace K) :
    ∃ q, 2 ≤ q ∧ (O v).T.Slot q ((O v).tint y) := by
  by_cases hv : v ∈ t
  · obtain ⟨q,hq,c⟩ := h v hv
    rw [m.measured v hv]
    exact ⟨q,hq,c.station⟩
  · obtain ⟨w,hw⟩ := ne
    obtain ⟨q,hq,c⟩ := h w hw
    rw [m.outside v hv]
    exact ⟨q,hq,c.center⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Ledger
