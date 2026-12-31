module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fix.Fare

/-! # Construction of matrix and pair expansion -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fix
open AG Space Step

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {K : Type 1} [Field K]
  [ChowBM k] [Biv (Space k)] [Orientation k] [ChainOrientation p k n E]
  {u v w : List (Step n E)}

open Corr

/-- Pull relative class to torus input (linear version of `restrict`). -/
def restrictₗ : Corr p k u v →ₗ[ℚ] Op (theater p k u v) :=
  (Op.baseₗ (pb.isPullback ..)).comp rel

namespace Rail

variable (H : Rail p k n E K)

/-- Bridge characterizing matrix on the uncompleted group. -/
class Pulse [CorrMatrix p k n E] : Prop where
  beat {u v : List (Step n E)} {α : Corr p k u v} (ha : α ∈ Op.finiteSpan _)
    (a : Idxs u) (b : Idxs v) :
    H.ι (loc α b a) * H.price a = H.φ (probe p k a b (restrict α))

variable [ChainOrientationLaws p k n E]

omit [Orientation k] in
lemma restrict_fin {α : Corr p k u v} (ha : α ∈ Op.finiteSpan _) :
    restrict α ∈ Op.finiteSpan _ :=
  Op.span_map (l := restrictₗ) (fun _ _ h => ((rel_degree h).base _).fin) ha


lemma exists_pulse : ∃ _ : CorrMatrix p k n E, H.Pulse := by
  let : CorrMatrix p k n E := ⟨LinearMap.pi fun b => LinearMap.pi fun a =>
    (eu a)⁻¹ • H.lift.comp ((probe p k a b).comp restrictₗ)⟩
  refine ⟨‹_›,⟨?_⟩⟩
  intro _ _ α ha a b
  change H.ι ((eu a)⁻¹ * H.lift (probe _ _ a b (restrict α))) * H.ι (eu a) = _
  have hf : probe p k a b (restrict α) ∈ Op.finiteSpan _ :=
    Op.span_map (fun _ _ h => (probe_degree _ _ _ _ h).fin) (restrict_fin ha)
  rw [map_mul,map_inv₀,H.lift_spec hf,mul_right_comm,inv_mul_cancel₀ (H.price_ne a), one_mul]

variable [ProperCancel (Space k)] [PairProper p k n E]

def quote (x : Op (theater p k u v)) : Matches u v → Frac n E ℚ :=
  fun i => H.lift (probe p k i.val.1 i.val.2 x) / (eu i.val.1 * eu i.val.2)

def reading (x : Op (theater p k u v)) : Matches u v → K :=
  Op.coeff (fixedPair p k) (fun i => probe p k i.val.1 i.val.2) H.φ x


variable {x : Op (theater p k u v)}

lemma expansion_iff (hx : x ∈ Op.finiteSpan _) (c) :
    HasExpansion x (fixedPair p k) c ↔ ∀ i, H.ι (c i) = H.reading x i := by
  have g := H.gallery u v
  constructor
  · rintro ⟨d,hd,z,hz,e⟩ i
    apply mul_left_cancel₀ (H.char_ne hd)
    rw [reading,g.expr H.inj e,H.coeff,H.coeff,← map_mul,hz]
  · intro h
    obtain ⟨d,m,hd,hfd,hfm,e⟩ := g.clear H.inj hx
    obtain ⟨D,-,rfl⟩ := H.ring.2.2 hfd
    choose z _ hz using fun i => H.ring.2.2 (hfm i)
    have hm : m = _ := (funext hz).symm
    subst m
    refine ⟨D,fun h => hd (by rw [h,map_zero]),z,fun i => ?_,e⟩
    apply H.ι.injective
    rw [map_mul, h, ← H.coeff,reading,g.expr H.inj e,H.coeff]

include H in
lemma basis (hx : x ∈ Op.finiteSpan _) : ∃! c, HasExpansion x (fixedPair p k) c := by
  have h (i) : H.ι (H.quote x i) = H.reading x i := by
    rw [quote,map_div₀,H.lift_spec ((H.gallery ..).map_fin i _ hx), map_mul,
      reading,Op.coeff,H.probe_duo,ite_eq_left rfl]
  exact ⟨_,(H.expansion_iff hx _).mpr h,fun _ g => funext fun i =>
    H.ι.injective (((H.expansion_iff hx _).mp g i).trans (h i).symm)⟩

variable [CorrMatrix p k n E] [H.Pulse] {α : Corr p k u v}

include H

abbrev rates (α : Corr p k u v) (a : Idxs u) (b : Idxs v) :=
  H.ι (loc α b a) / H.price b

lemma read_rel (ha : α ∈ Op.finiteSpan _) (i : Matches u v) :
    H.reading (restrict α) i = H.rates α i.val.1 i.val.2 := by
  rw [reading,Op.coeff,H.probe_duo,ite_eq_left rfl, ← Pulse.beat ha,
    mul_comm _ (H.price i.val.1),mul_div_mul_left _ _ (H.price_ne _)]

lemma expansion (ha : α ∈ Op.finiteSpan _) :
    HasExpansion (restrict α) (fixedPair p k)
      (fun i => loc α i.val.2 i.val.1 / eu i.val.2) :=
  (H.expansion_iff (restrict_fin ha) _).mpr
    (fun i => by rw [H.read_rel ha,map_div₀])

lemma loc_inj : Set.InjOn loc (Op.finiteSpan (pair.fst p k u v) : Set (Corr p k u v)) := by
  intro α ha β hb e
  apply rel_injective
  apply H.detect ((pair.fst_proper ..).rep.comp (chain.src_proper ..).rep) (pb.isPullback ..)
  change restrict α = restrict β
  refine (H.gallery ..).ext H.inj (restrict_fin ha) (restrict_fin hb) (fun i => H.inj ?_)
  rw [← Pulse.beat ha, ← Pulse.beat hb,e]

variable (p k) in
def pairSeat (i : Matches u v) := duo p k i ≫ foyer ..

lemma master (ha : α ∈ Op.finiteSpan _) :
    Op.Ticket H.φ (rel α) (input ..) (pairSeat p k)
      (fun i => H.rates α i.val.1 i.val.2) := by
  refine ⟨(pair.fst_proper ..).rep.comp (chain.src_proper ..).rep, _, _, _,
    pb.isPullback ..,duo p k,(fun _ => rfl),(fun _ => rfl),?_⟩
  rw [← funext (H.read_rel ha)]
  exact (H.gallery ..).expansion H.inj (restrict_fin ha)

lemma fare {I : Type} [Fintype I] {z : I → _} {c : I → K}
    (ha : α ∈ Op.finiteSpan _)
    (h : Op.Ticket H.φ (rel α) (input ..) z c) (x : I → Idxs u) (y : I → Idxs v)
    (hx : ∀ i, z i ≫ pair.fst .. = fixedChain p k (x i))
    (hy : ∀ i, z i ≫ pair.snd .. = fixedChain p k (y i)) (a : Idxs u) (b : Idxs v) :
    H.ι (loc α b a) = H.price b * ∑ i, if x i = a ∧ y i = b then c i else 0 := by
  obtain ⟨_,_,w,d⟩ := h.chart (pb.isPullback ..)
  apply mul_right_cancel₀ (H.price_ne a)
  rw [Pulse.beat ha]
  refine (H.probe_sum d (x := x) (y := y)
    (fun i => by rw [← Category.assoc,foyer,w,hx])
    (fun i => by rw [← Category.assoc,foyer,w,hy]) a b).trans ?_
  ac_rfl

lemma zeros (ha : α ∈ Op.finiteSpan _) (a : Idxs u) (b : Idxs v)
    (hne : a.wt ≠ b.wt) : loc α b a = 0 := by
  apply H.ι.injective
  rw [H.fare ha (H.master ha) (fun i => i.val.1) (fun i => i.val.2)
      (fun _ => rfl) (fun _ => rfl),
    map_zero,Finset.sum_eq_zero,mul_zero]
  exact fun i _ => ite_eq_right (by rintro ⟨rfl,rfl⟩; exact hne i.property)

lemma transpose_price {m} (ha : α.HasDegree m) (a : Idxs u) (b : Idxs v) :
    loc (transpose α) a b = loc α b a * eu a / eu b := by
  have ht := (transpose_degree ha).fin
  by_cases h : a.wt ≠ b.wt
  · rw [H.zeros ht b a (Ne.symm h), H.zeros ha.fin a b h,zero_mul,zero_div]
  have t := (H.master ha.fin).post (.iso (pair.swap ..))
    ((pair.fst_proper ..).rep.comp (chain.src_proper ..).rep) pair.condition_src.symm
  rw [← rel_transpose] at t
  apply H.ι.injective
  let I : Matches u v := ⟨(a,b),not_not.mp h⟩
  rw [H.fare ht t (fun i => i.val.2) (fun i => i.val.1) (fun _ => rfl) (fun _ => rfl),
    Fintype.sum_eq_single I,
    ite_eq_left (by exact ⟨rfl,rfl⟩),rates,map_div₀,map_mul,mul_div_assoc']
  · rw [mul_comm]
  · exact fun i g => ite_eq_right (fun e => g (Subtype.ext (Prod.ext e.2 e.1)))

end OAI.NumberTheory.Langlands.LatticeModifications.Fix.Rail
