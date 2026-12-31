module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Radio
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Fix

/-!
# Signal between separated regions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open MeasureTheory.Langlands

open ArithmeticIntersections Arith Set Filter TimeGroup Topology
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}
variable {C : B.R.N}
variable [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable (q : G →ₜ* H)

def Muted (p : Dial B D C) : Prop :=
  Invar D {k | q k = 1} C p.Y

open scoped Pointwise

private theorem room {F U : Set H} (hf : IsCompact F) (hu : IsOpen U) (sub : F ⊆ U) :
    ∃ N, IsOpen N ∧ (1 : H) ∈ N ∧ ∀ r ∈ N, ∀ s ∈ N, ∀ k ∈ F, r⁻¹ * (s*k) ∈ U := by
  have op : IsOpen {z : (H × H) × H | z.1.1⁻¹ * (z.1.2 * z.2) ∈ U} :=
    hu.preimage (continuous_fst.fst.inv.mul (continuous_fst.snd.mul continuous_snd))
  obtain ⟨A,B,oa,_,ha,hb,h⟩ := generalized_tube_lemma
    (s := {((1,1) : H × H)}) isCompact_singleton hf op (by
      rintro ⟨x,k⟩ ⟨hx,hk⟩; cases hx; simpa using sub hk)
  obtain ⟨X,Y,ox,oy,x,y,s⟩ := isOpen_prod_iff.mp oa 1 1 (ha rfl)
  exact ⟨X ∩ Y, ox.inter oy, ⟨x,y⟩, fun r hr t ht k hk =>
    @h ((r,t),k) ⟨s ⟨hr.1,ht.2⟩,hb hk⟩⟩

open _root_.MeasureTheory

theorem beacon [B.R.Coherent] (s : Stage B D C)
    {F U : Set H} (hf : IsCompact F) (hu : IsOpen U) (sub : F ⊆ U) :
    ∃ p : Dial B D C, Muted q p ∧ ∃ a, Radio p (q ⁻¹' F) (q ⁻¹' Uᶜ) a := by
  obtain ⟨N,on',one,h⟩ := room hf hu sub
  let L := q ⁻¹' N
  let S := q ⁻¹' (N * F)
  have ol : IsOpen L := on'.preimage q.continuous
  have ms : MeasurableSet S := (on'.mul_right.preimage q.continuous).measurableSet
  let L' (k : G) := (· * k⁻¹) ⁻¹' L
  have mm k : MeasurableSet (L' k) :=
    (ol.preimage (continuous_id.mul continuous_const)).measurableSet
  have sy : Invar D {k | q k = 1} C (s.cell L) := by
    refine ⟨s.member L, fun k (hk : q k = 1) => ?_⟩
    have e : L' k = L := by ext x; simp [L', L, hk]
    rw [s.rotate, show (· * k⁻¹) ⁻¹' L = L from e]
  have vl : 0 < vol L := ENNReal.toReal_pos
    (ol.measure_pos (haarProb G) ⟨1, by simpa only [L, mem_preimage, map_one] using one⟩).ne'
    (measure_ne_top _ _)
  let a := vol L / 4
  have ha : 0 < a := by unfold a; positivity
  have he : 0 < a/4 := by positivity
  obtain ⟨X,hx,rx,dx⟩ := (s.member S).code s.cover he
  obtain ⟨Y,hy,ry,dy⟩ := sy.approx s.cover he
  let p : Dial B D C := ⟨X,Y,hx,hy.1,rx,ry⟩
  have close (k : G) :
      |rk (s.cell S ⊓ s.cell (L' k)) - p.bar k| ≤ a / 2 := by
    unfold L'
    rw [← s.rotate k L]
    refine (Dial.inf_lip ..).trans ?_
    dsimp only [kLift,p]
    rw [← dist_eq_rdist, ← dist_eq_rdist, (s.member L).dist_eq hy.1]
    linarith only [dx,dy]
  have av : 4*a = vol L := by unfold a; ring
  refine ⟨p,hy,a,ha,by rw [av]; exact measureReal_le_one, ?_, ?_⟩
  · intro k hk
    have sub : L' k ⊆ S := by
      intro x (hx : q (x*k⁻¹) ∈ N)
      change q x ∈ N * F
      simpa [mul_assoc] using mul_mem_mul hx (show q k ∈ F from hk)
    have c := close k
    rw [← s.inter ms (mm k), inter_eq_self_of_subset_right sub] at c
    unfold L' at c
    rw [← s.rotate, (s.member L).rk_turn, s.size ol.measurableSet] at c
    linarith only [(abs_le.mp c).2,ha,av]
  · intro k hk
    have dis : S ∩ L' k = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro x ⟨hx,h'⟩
      obtain ⟨n,hn,y,hy,e⟩ := mem_mul.mp (show q x ∈ N * F from hx)
      have vu := h (q (x*k⁻¹)) h' n hn y hy
      rw [e,map_mul,map_inv,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one] at vu
      exact hk vu
    have c := close k
    rw [← s.inter ms (mm k), dis, s.empty, Sb.rk_bot] at c
    linarith only [(abs_le.mp c).1]

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
