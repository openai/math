module

public import OAI.NumberTheory.Transcendence.Arith.CFT.SpecNorm
public import OAI.NumberTheory.Transcendence.Arith.CFT.SpecUpper
public import OAI.NumberTheory.Transcendence.Arith.CFT.Dual
public import OAI.NumberTheory.Transcendence.Arith.CFT.BaseChange
public import OAI.NumberTheory.Transcendence.Arith.Local.Frob

/-!
# Characters trivial on norms from a cyclic field

Prove uniqueness on the Galois side, by the lower norm bound
(which precludes a cyclic extension splitting almost everywhere).
The upper bound therefore controls all Hecke characters trivial on
norms whenever there's at least one match for a faithful character.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter NumberField Place Local

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]

lemma inc_over (h : K ≤ L) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    Place.comap (inc h) (fin (finPlace L ι)) = fin (finPlace K ι) :=
  FinPlace.over (comap_finPlace ι h)

lemma relF_of_frob (h : K ≤ L) {p : ℕ} [Fact p.Prime] {ι : qbar →+* Qpbar p}
    {g : GK K} (hg : IsGeoFrobK K ι g⁻¹) (hm : (g : GQ) ∈ GK L) :
    (finPlace L ι).relF (inc h) = 1 := by
  have he := hg.resDeg_eq h (inv_mem hm)
  have hv : FinPlace.comap (inc h) (finPlace L ι) = finPlace K ι := comap_finPlace ι h
  rw [resDeg_eq_f, resDeg_eq_f, FinPlace.f_eq hv] at he
  exact (mul_eq_left₀ (finPlace K ι).f_pos.ne').mp he

lemma Match.trivial_left (lo : NormBound) {χ : GalChar K} (h : Match χ 1) : χ = 1 := by
  have hb := lo K χ.H
  suffices he : Idele.diag.range ⊔ (Idele.normMap (algebraMap K χ.H)).range = ⊤ by
    have := hb.index.2
    rwa [he, Subgroup.index_top, Nat.dvd_one, χ.finrank_H, orderOf_eq_one_iff] at this
  apply Idele.eq_top_of_uniformizers (Subgroup.isOpen_mono le_sup_right hb.isOpen) le_sup_left
  rw [match_iff_frobMatch] at h
  rw [eventually_finPlace]
  filter_upwards [h] with p hp ι
  specialize hp ι
  obtain ⟨g,hg⟩ := exists_inverse_frob K ι
  have hm : g ∈ GKrel K χ.H := by
    rw [Char.GKrel_H, Char.mem_ker, hp g hg _ (finPlace K ι).ord_uniformizer]
    simp
  refine ⟨normMap (inc_over χ.le_H ι) (finPlace χ.H ι).uniformizer, ?_,
    Subgroup.mem_sup_right ?_⟩
  · rw [FinPlace.ord_normMap, relF_of_frob χ.le_H hg hm]; simp
  · exact ⟨_,Idele.normMap_single (inc_over χ.le_H ι) _⟩

lemma Match.eq_left {χ χ' : GalChar K} {ψ} (h : Match χ ψ) (h' : Match χ' ψ)
    (lo : NormBound) : χ = χ' :=
  div_eq_one.mp ((div_self' ψ ▸ h.div h').trivial_left lo)

lemma Match.order_eq {χ : GalChar K} {ψ} (h : Match χ ψ) (lo : NormBound) :
    _root_.orderOf χ = _root_.orderOf ψ := by
  apply Nat.dvd_antisymm <;> apply orderOf_dvd_of_pow_eq_one
  · exact (pow_orderOf_eq_one ψ ▸ h.pow (_root_.orderOf ψ)).trivial_left lo
  · exact (pow_orderOf_eq_one χ ▸ h.pow (_root_.orderOf χ)).eq_right Match.one

namespace Descent

/-- Norm subgroup for a cyclic character. -/
def norms (χ : GalChar K) : Subgroup (Idele K) :=
  Idele.diag.range ⊔ (Idele.normMap (inc χ.le_H)).range

/-- The Hecke characters trivial on norms for the cyclic extension cut out by χ. -/
def ann (χ : GalChar K) := Hecke.ann (norms χ)

variable {χ : GalChar K} {ψ η : Hecke K}

lemma mem_ann :
    ψ ∈ ann χ ↔ ψ.baseChange (inc χ.le_H) = 1 := by
  rw [ann, Hecke.mem_ann, norms, sup_le_iff, and_iff_right ψ.le_ker_diag,
    Hecke.baseChange_eq_one]

lemma matched_mem (h : Match χ ψ) : ψ ∈ ann χ :=
  mem_ann.mpr ((ψ.baseChange_eq_one _).mpr (h.trivial_norm _ χ.GKrel_H.le))

lemma ann_baseChange (h : ψ ∈ ann χ) (hL : K ≤ L) :
    ψ.baseChange (inc hL) ∈ ann (χ.baseChange hL) := by
  have hl : χ.H ≤ (χ.baseChange hL).H := by rw [Char.baseChange_H]; exact le_sup_right
  rw [mem_ann, ← Hecke.baseChange_comp,
    show (inc (χ.baseChange hL).le_H).comp (inc hL) = (inc hl).comp (inc χ.le_H) from rfl,
    Hecke.baseChange_comp, mem_ann.mp h]
  exact map_one (Hecke.baseChangeHom _)

/-- Both norm bounds. -/
class Counts : Prop where
  lo : NormBound
  hi : UpperNorm

lemma Counts.assemblyStep (lo : NormBound) (hi : UpperNorm) : Counts := ⟨lo,hi⟩

variable [Counts]

lemma ann_card (χ : GalChar K) : Nat.card (ann χ) = orderOf χ := by
  have hb := Counts.lo K χ.H
  have hi : (norms χ).index ≤ _ := Counts.hi K χ.H hb.isOpen
  have : (norms χ).FiniteIndex := ⟨hb.index.1⟩
  have ho : IsOpen ((norms χ) : Set (Idele K)) := Subgroup.isOpen_mono le_sup_right hb.isOpen
  rw [ann, Hecke.card_ann ho le_sup_left, ← Char.finrank_H]
  exact hi.antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero hb.index.1) hb.index.2)

lemma finite_ann (χ : GalChar K) : Finite (ann χ) :=
  (Nat.card_pos_iff.mp ((ann_card χ).symm ▸ χ.orderOf_pos)).2

lemma exists_match_pow (hψ : ψ ∈ ann χ) (h : Match χ η) :
    ∃ k : ℕ, Match (χ ^ k) ψ := by
  have := finite_ann χ
  let e : ann χ := ⟨η,matched_mem h⟩
  have he : orderOf e = Nat.card (ann χ) := by
    rw [ann_card, ← orderOf_injective (ann χ).subtype (ann χ).subtype_injective]
    exact (h.order_eq Counts.lo).symm
  have hall : Subgroup.zpowers e = ⊤ := Subgroup.eq_top_of_card_eq _ (by rwa [Nat.card_zpowers])
  obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr
    (hall.ge (Subgroup.mem_top ⟨ψ,hψ⟩))
  rw [← show η ^ n = ψ from congrArg Subtype.val hn]
  exact ⟨n,h.pow n⟩

end Descent
end OAI.NumberTheory.Transcendence.Arith.CFT
