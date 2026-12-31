module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Tile
import OAI.NumberTheory.Langlands.Tensor.HeightProof.Patch
import OAI.NumberTheory.Langlands.Tensor.HeightProof.Units
import OAI.NumberTheory.Langlands.Tensor.Modular.Fits

/-! Extracting one profitable tile after normalization. -/

public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open _root_.NumberField
open scoped Classical

open Filter Modular

variable {X K α : Type} [Field K] [NumberField K] {H : Price X K}

private theorem profit (law : H.Law .trivial) (S : Stage K)
    {r : Finset X} (hr : r.Nonempty) {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {α : Type} [Finite α] (A : Format X α), A.On r →
      ∀ {t : α → K}, t ≠ 0 → (∀ s, Cost S s t (C*n)) →
      ∀ {h : ℝ}, H.eval A t = h →
      (∀ v ∈ S.places, ∃ z, H.eval A z ≤ ↑(h-δ*n) ∧ v.tariff.vec (t-z) ≤ ↑(-δ*n)) →
      Nonempty (Tile S H) := by
  obtain ⟨l,hl,h1,k⟩ : ∃ l, 0 < l ∧ l ≤ 1 ∧ l*C < δ := by
    exact ⟨min 1 (δ/2/C),by positivity,min_le_left ..,
      lt_of_le_of_lt ((le_div_iff₀ hC).mp (min_le_right ..)) (by linarith)⟩
  let w := H.width .trivial r
  let P := w * Real.log S.places.card
  let B := Real.log ((S.places.card:ℝ)+1)
  filter_upwards [slack hδ P, slack (show -δ<C by linarith) B,
    slack k (100+w+P+l*Real.log 2),
    slack (mul_pos hl hδ) (100+w+w*Real.log 2+l*B)] with n hp hb hz he α _ A ha t ht hc h eq appr
  have outside (v) (hv : v ∉ S.places) : v.tariff.vec t ≤ 0 := by
    simpa [hv] using hc (side v) v rfl
  choose z price cost using patch law hr ha outside appr
  let u (s) (j : Bool) := if j then z s else t-z s
  let a (_ : Side) (j : Bool) := if j then C*n+Real.log 2 else -δ*n+B
  refine ⟨⟨r,hr,α,A,ha,t,ht,h,eq,l,hl,h1,u,a,by simp [u],?_,?_⟩⟩
  · rintro s (_|_)
    · exact cost s
    · simpa [u,a] using (hc s).sub ((cost s).mono hb)
  · intro s
    have k' : H.eval A (z s) ≤ ↑(h-δ*n+P) := price s
    have k0 : H.eval A ((-1:K) • z s) ≤ h :=
      (eval_smul_le law _).trans (k'.trans (WithBot.coe_le_coe.mpr (by linarith only [hp])))
    rw [neg_one_smul] at k0
    rintro (_|_)
    · change H.eval A (t-z s) ≤ ↑(h-100-w-l*(-δ*n+B))
      rw [sub_eq_add_neg t]
      have k1 : H.eval A (t + -z s) ≤ ↑(h+w*Real.log 2) :=
        eval_add law hr ha eq.le k0
      exact k1.trans (WithBot.coe_le_coe.mpr (by linarith only [he]))
    · change H.eval A (z s) ≤ ↑(h-100-w-l*(C*n+Real.log 2))
      exact k'.trans (WithBot.coe_le_coe.mpr (by linarith only [hz]))

private theorem margin {S : Stage K} {a : Place K → ℝ} {d : ℝ} (hd : 0 < d)
    (ha : ∑ v ∈ S.places, v.weight * a v < 0) :
    ∃ δ, 0 < δ ∧ δ ≤ d ∧ ∑ v ∈ S.places, v.weight * (a v + 2*δ) < 0 := by
  have h : Continuous (fun x : ℝ => ∑ v ∈ S.places, v.weight * (a v + 2*x)) := by fun_prop
  open Topology in
  have e : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x ∧ x ≤ d ∧ ∑ v ∈ S.places, v.weight * (a v + 2*x) < 0 :=
    Eventually.and self_mem_nhdsWithin (eventually_nhdsWithin_of_eventually_nhds (Eventually.and (ge_mem_nhds hd)
      (h.continuousAt.eventually (gt_mem_nhds (by simpa)))))
  exact e.exists

variable [Finite α] [Nonempty X] {t : α → K}

theorem weight_nonneg (law : H.Law .trivial)
    (S : Stage K) (noTile : ¬ Nonempty (Tile S H))
    (A : Format X α) (ht : t ≠ 0) (hout : ∀ v ∉ S.places, v.logF t ≤ 0)
    (a : Place K → ℝ) {d : ℝ} (hd : 0 < d)
    (fre : ∃ᶠ n in atTop, ∀ v ∈ S.places,
      ∃ z, H.eval (A.pow n) z ≤ ↑((n : ℝ) * (value H (Test.mk A t) - d)) ∧
        v.tariff.vec (tpow t n - z) ≤ ↑((n : ℝ) * a v)) :
    0 ≤ ∑ v ∈ S.places, v.weight * a v := by
  by_contra! neg
  obtain ⟨δ,hδ,hd',ha⟩ := margin hd neg
  obtain ⟨C,hC,hcost⟩ : ∃ C, 0 < C ∧ ∀ v ∈ S.places, v.logF t - a v ≤ C := by
    obtain ⟨C,hC⟩ := (S.places.finite_toSet.image (fun v => v.logF t - a v)).bddAbove
    exact ⟨max C 1,by positivity,fun _ hv =>
      (hC (Set.mem_image_of_mem _ hv)).trans (le_max_left ..)⟩
  obtain ⟨r,hr,on_r⟩ : ∃ r : Finset X, r.Nonempty ∧ A.On r :=
    ⟨insert Classical.ofNonempty A.support,Finset.insert_nonempty ..,
      A.on_support.mono (Finset.subset_insert ..)⟩
  obtain ⟨D,scalar⟩ := scalar S
  obtain ⟨n,hn,large,k⟩ := (fre.and_eventually
    ((slack hδ D).and (profit law S hr hC hδ))).exists
  have n0 : (0:ℝ) ≤ n := by positivity
  obtain ⟨x,hx,norm⟩ := scalar (fun v => n * (a v + 2*δ)) (by
    simpa [Finset.mul_sum,mul_left_comm] using mul_nonpos_of_nonneg_of_nonpos n0 ha.le)
  have bal (v) (hv : v ∈ S.places) :
      Real.log (v.abv x) + n*a v ≤ -δ*n := by
    have := norm v; rw [ite_eq_left hv] at this; linarith only [this,large]
  have Dne : Test.mk A t ≠ 0 := by simpa
  have ne : Test.mk (A.pow n) (tpow t n) ≠ 0 := by
    rw [Test.mk_pow]; exact pow_ne_zero _ Dne
  have tne : tpow t n ≠ 0 := by simpa using ne
  apply noTile
  refine k (A.pow n) (fun _ hx _ _ _ => on_r hx _ _)
    (smul_ne_zero hx tne) ?_ (h := n * value H (Test.mk A t)) ?_ ?_
  · intro s v _
    change v.tariff.vec (fun i => x * tpow t n i) ≤ _
    rw [Tariff.vec_smul,v.tariff_charge' hx,v.tariff_vec tne,v.logF_tpow ht,
      ← WithBot.coe_add,WithBot.coe_le_coe]
    split
    · next hv =>
        linarith only [bal v hv, mul_nonneg hδ.le n0, mul_le_mul_of_nonneg_left (hcost v hv) n0]
    · next hv =>
        have := norm v
        rw [ite_eq_right hv] at this
        rw [this,zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos n0 (hout v hv)
  · rw [eval_smul law hx,eval_eq law tne,Test.mk_pow,value_pow law Dne]
  · intro v hv
    obtain ⟨z,hz,hc⟩ := hn v hv
    refine ⟨x • z,(eval_smul_le law _).trans (hz.trans (WithBot.coe_le_coe.mpr
      (by linarith only [mul_le_mul_of_nonneg_left hd' n0]))),?_⟩
    rw [← smul_sub]
    change v.tariff.vec (fun i => x * (tpow t n - z) i) ≤ _
    rw [Tariff.vec_smul,v.tariff_charge' hx]
    exact (add_le_add le_rfl hc).trans
      (by rw [← WithBot.coe_add]; exact WithBot.coe_le_coe.mpr (bal v hv))

end OAI.NumberTheory.Langlands.Tensor.HeightProof
