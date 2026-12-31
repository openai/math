module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bong.Near
public import OAI.NumberTheory.Langlands.FrobAPI
import OAI.NumberTheory.Langlands.FRep.GlobalBasic
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.GeoInductionBasic
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.PlacesRational

/-! # Near the identity in an induced spectrum -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

open _root_.NumberField Filter

open Finset

private lemma enforce {S : Type} {n d : ℕ} {W T : Finset S}
    (hT : T ⊆ W) (hW : W.card ≤ d) (hn : 0 < n) (score : S → ℝ)
    (hs : ∀ w ∈ W, score w ≤ n) {η : ℝ} (hη : η ≤ 1)
    (hsum : (d : ℝ) * n - ∑ w ∈ T, score w < η) :
    W.card = d ∧ ∀ w ∈ W, n - score w < η := by
  have hT' : d ≤ T.card := by
    by_contra! ht
    have ht' : T.card * n < d * n := by gcongr
    have hx : (T.card : ℝ) * n + 1 ≤ d * n := by exact_mod_cast ht'
    have hu : ∑ w ∈ T, score w ≤ (T.card : ℝ) * n := by
      simpa using sum_le_sum (fun w hw => hs w (hT hw))
    linarith
  have e := eq_of_subset_of_card_le hT (hW.trans hT')
  subst T
  obtain rfl := le_antisymm hW hT'
  refine ⟨rfl, fun w hw => lt_of_le_of_lt ?_ hsum⟩
  simpa [sum_sub_distrib] using
    single_le_sum (f := fun w => n - score w)
      (fun w' hw' => sub_nonneg.mpr (hs w' hw')) hw


private lemma loss_nonneg (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ = 1) :
    s.sum.re ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at h
    simpa [add_comm] using add_le_add ((Complex.re_le_norm _).trans h.1.le) (ih h.2)

private lemma near_of_loss (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ = 1)
    {δ : ℝ} (hδ : 0 < δ) (ha : (s.card : ℝ) - s.sum.re < δ^2 / 2) :
    ∀ z ∈ s, ‖z - 1‖ < δ := by
  intro z hz
  obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem hz
  simp only [Multiset.mem_cons, forall_eq_or_imp] at h
  simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.sum_cons,
    Complex.add_re] at ha
  have hz : ‖z - 1‖^2 = 2*(1 - z.re) := by
    rw [Complex.sq_norm, Complex.normSq_sub]
    simp [Complex.normSq_eq_norm_sq, h.1]
    ring
  nlinarith [loss_nonneg s h.2]


private lemma forall_above {α β : Type} {P : α → Prop}
    (h : ∀ᶠ x in cofinite, P x) (f : α → β) :
    ∀ᶠ y in cofinite, ∀ x, f x = y → P x := by
  apply eventually_cofinite.mpr
  refine ((eventually_cofinite.mp h).image f).subset ?_
  intro y hy
  simp only [Set.mem_ofPred, not_forall] at hy
  obtain ⟨x,rfl,hx⟩ := hy
  exact ⟨x,hx,rfl⟩

namespace Packet

variable {p : ℕ} [Fact p.Prime] (A : Packet p)

def emb : ClosureHom ℚ A.F := .of (algebraMap _ _)

def total := A.X.galInd A.emb

open FinPlace

/-- The arithmetic trace detects splitting and closeness, outside finitely
many places. -/
lemma Ok.near [IndFrobAPI] [PeriodRings] (h : A.Ok)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ v : FinPlace ℚ in cofinite,
      A.total.dim - (A.ι (A.total.aFrobTrace v)).re < min (δ^2/2) 1 → A.Near δ v.p := by
  have hg := (h.1.finitelyRamified.galInd A.emb).eventually_good
  have hw := forall_above (FRep.hasWeight_iff_arithmetic.mp h.2.1) (·.restrict A.emb.base)
  filter_upwards [hg, hw] with v hv hw
  have de : A.total.dim = Module.finrank ℚ A.F * A.X.dim := by
    have hf : A.emb.base.Finite := RingHom.finite_algebraMap.mpr (by infer_instance)
    simpa [total, emb] using A.X.dim_galInd A.emb hf

  let W := v.over A.emb.base
  have we : W = placesOver A.F v.p := by
    ext w
    rw [mem_placesOver, ← w.p_restrict A.emb.base, p_injective.eq_iff]
    exact mem_over _ _ _
  let s (w : FinPlace A.F) := (A.X.aFrobRoots w).map A.ι
  have hs (w) (hw' : w ∈ W) : ∀ z ∈ s w, ‖z‖ = 1 := by
    simpa [s] using hw w ((mem_over _ _ _).mp hw')
  have sc w : (s w).card = A.X.dim := by simp [s, FRep.aFrobRoots]
  have st w : (s w).sum = A.ι (A.X.aFrobTrace w) := by
    simp only [s, FRep.aFrobRoots, ← map_multiset_sum, FRep.sum_roots, FRep.aFrobTrace]
  have bd w (hw : w ∈ W) : (A.ι (A.X.aFrobTrace w)).re ≤ A.X.dim := by
    rw [← sc w, ← st]
    exact loss_nonneg _ (hs _ hw)

  rw [de, Nat.cast_mul, total, FRep.aFrobTrace_galInd _ hv.2, map_sum, Complex.re_sum]
  intro hlo
  obtain ⟨hc,hdef⟩ := enforce (filter_subset _ W)
    (we ▸ card_placesOver_le A.F v.p) h.2.2 _ bd (min_le_right _ _) hlo
  refine ⟨we ▸ hc, ?_⟩
  intro w he
  have hm : w ∈ W := we ▸ (mem_placesOver _ _).mpr he
  refine ⟨hv.of_galInd ((mem_over _ _ _).mp hm), fun z hz => ?_⟩
  exact near_of_loss (s w) (hs w hm) hδ
    (by rw [sc, st]; exact (hdef w hm).trans_le (min_le_left _ _))
    _ (Multiset.mem_map_of_mem _ hz)

end Packet
end OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

