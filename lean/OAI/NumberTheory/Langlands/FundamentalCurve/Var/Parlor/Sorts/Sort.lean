module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.Domain

/-!
# Exchange pact
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m d : Machine D.P} {E G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}
variable {J : Shape} {δ q H : ℝ} {n : ℕ} {F : M.Rect m.A.pos J.pos}
open Voice Arc Filter Topology
variable {R ε μ : ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] {g : Gallery D}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {P : Parlor g V ι E L} {α : L}


variable {K l u w r : ℝ}
variable {C : Type} [Fintype C]
variable {H' : Type} [CompleteLattice H'] [Ranked H'] [CutOK H']

namespace Parlor
variable [MetricSpace L] [MetricSpace H']

variable (P) in
structure Sorts (Q : Parlor g V ι G H') (f : Mor E G)
    (lo : L → H' → L) (hi : L → H' → H') : Prop where
  contLo : Continuous (Function.uncurry lo)
  contHi : Continuous (Function.uncurry hi)
  view {m : Machine D.P} (B : Book g ι m) {T U} : D.Formula T → D.Formula U →
    P.view B (Rule.sortLo f T U) = lo (P.view B T) (Q.view B U) ∧
    Q.view B (Rule.sortHi f T U) = hi (P.view B T) (Q.view B U)

variable {Q : Parlor g V ι G H'} {f : Mor E G}
variable {lo : L → H' → L} {hi : L → H' → H'} {β : H'}

lemma Sorts.plain (s : P.Sorts Q f lo hi) (ha : P.Plain α) (hb : Q.Plain β) :
    P.Plain (lo α β) ∧ Q.Plain (hi α β) := by
  obtain ⟨_,B,T,ht,rfl⟩ := ha
  obtain ⟨_,b,e,h,U,hu,rfl⟩ := hb.above B
  rw [← P.extend h]
  obtain ⟨E,F⟩ := s.view b (ht.extend e) hu
  exact ⟨⟨_,_,_,(ht.extend e).sortLo hu _, E⟩,⟨_,_,_,(ht.extend e).sortHi hu _, F⟩⟩

lemma Sorts.seen (s : P.Sorts Q f lo hi) (ha : P.Seen α) (hb : Q.Seen β) :
    P.Seen (lo α β) ∧ Q.Seen (hi α β) :=
  ⟨map_mem_closure₂ s.contLo ha hb (fun _ a _ b => (s.plain a b).1),
    map_mem_closure₂ s.contHi ha hb (fun _ a _ b => (s.plain a b).2)⟩

variable [RankMetric L] [RankMetric H'] [SurfaceTheorem] [PriceTheorem]
variable (v : V.Resident)
include v

lemma Sorts.better (s : P.Sorts Q f lo hi) (ha : P.Seen α) (hb : Q.Seen β)
    (x : M.Rect ι κ) (hr : 0 ≤ r) :
    P.charge x r r (lo α β) + Q.charge x r r (hi α β) ≤
      P.charge x r r α + Q.charge x r r β := by
  have p := cont_charge (P := P) x hr hr
  have q := cont_charge (P := Q) x hr hr
  refine closure_minimal ?_ (isClosed_le ((p.comp s.contLo).add (q.comp s.contHi))
    ((p.comp continuous_fst).add (q.comp continuous_snd))) (show (α,β) ∈ closure
      ({u| P.Plain u} ×ˢ {u| Q.Plain u}) by rw [closure_prod_eq]; exact ⟨ha,hb⟩)
  rintro ⟨_,β⟩ ⟨⟨_,B,T,ht,rfl⟩,hb⟩
  obtain ⟨_,b,e,h,U,hu,rfl⟩ := Plain.above hb B
  obtain ⟨E,F⟩ := s.view b (ht.extend e) hu
  change P.charge _ _ _ (lo (P.view _ _) _) + Q.charge _ _ _ (hi (P.view _ _) _) ≤
    P.charge _ _ _ (P.view _ _) + Q.charge _ _ _ (Q.view b U)
  rw [← P.extend h, ← E, ← F, ← charge_eq b (ht.extend e), ← charge_eq b hu,
    ← charge_eq b ((ht.extend e).sortLo hu _), ← charge_eq b ((ht.extend e).sortHi hu _)]
  simp only [taxes, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => v.toRegulated.tax_exchange b.legal (ht.extend e) f hu _
    (add_nonneg hr hr)

variable [GrowthTheorem]

lemma Sorts.clear (s : P.Sorts Q f lo hi) (ha : P.Clear α) (hb : Q.Clear β) :
    P.Clear (lo α β) ∧ Q.Clear (hi α β) := by
  let x := M.eye ι
  have hx : M.PD (x*xᴴ) := by simp [x]
  have g {r} (hr : 0 ≤ r) := (s.better v ha.seen hb.seen x hr).trans
    (add_le_add ((ha.quote_glow v x).cap hr hr) ((hb.quote_glow v x).cap hr hr))
  obtain ⟨_,p,_⟩ := Quoted.ofBound (fun _ hr =>
    (le_add_of_nonneg_right (charge_nn _ hr hr)).trans (g hr))
  obtain ⟨_,q,_⟩ := Quoted.ofBound (fun _ hr =>
    (le_add_of_nonneg_left (charge_nn _ hr hr)).trans (g hr))
  exact ⟨p.clear v (s.seen ha.seen hb.seen).1 hx,q.clear v (s.seen ha.seen hb.seen).2 hx⟩

lemma Sorts.glow (s : P.Sorts Q f lo hi) (ha : P.Clear α) (hb : Q.Clear β)
    {Y} (p : M.PSD Y) :
    P.glow Y α + Q.glow Y β ≤ P.glow Y (lo α β) + Q.glow Y (hi α β) := by
  obtain ⟨x,rfl⟩ := p.gram
  obtain ⟨c,d⟩ := s.clear v ha hb
  rw [← neg_le_neg_iff,neg_add,neg_add]
  exact le_of_tendsto_of_tendsto'
    ((c.quote_glow v x).limit.add (d.quote_glow v x).limit)
    ((ha.quote_glow v x).limit.add (hb.quote_glow v x).limit)
    (fun r => s.better v ha.seen hb.seen x r.2)

end Parlor
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
