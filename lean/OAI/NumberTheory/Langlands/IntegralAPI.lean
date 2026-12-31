module

public import OAI.NumberTheory.Langlands.FRep.LocalWDGlobal
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.HT

/-!
# Valuation bounds for WD roots of geometric representations

Proposition localintegral (interface). We write the valuation bounds
multiplicatively with the p-adic norm of q. Thus this covers both the
p-adic and away-from-p cases.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open WeilDegree

class LocalWDIntegralAPI [PeriodRings] [LocalWDData] : Prop where
  norm_le_of_mem_localWD_roots {p : ℕ} [Fact p.Prime]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {X : FRep (QpBar p) (AbsGal K)} (hX : X.LocalGeometric)
    (a : ℤ) (ha : ∀ τ i, i ∈ X.localHT τ → a ≤ i)
    {w : LocalWeil K} (hw : 0 ≤ deg w) {x : QpBar p} (hx : x ∈ X.localWD.r.roots w) :
    ‖x‖ ≤ ‖(q (LocalWeil K) : QpBar p)‖ ^ (deg w * a)
  le_norm_of_mem_localWD_roots {p : ℕ} [Fact p.Prime]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {X : FRep (QpBar p) (AbsGal K)} (hX : X.LocalGeometric)
    (b : ℤ) (hb : ∀ τ i, i ∈ X.localHT τ → i ≤ b)
    {w : LocalWeil K} (hw : 0 ≤ deg w) {x : QpBar p} (hx : x ∈ X.localWD.r.roots w) :
    ‖(q (LocalWeil K) : QpBar p)‖ ^ (deg w * b) ≤ ‖x‖

variable [PeriodRings] [LocalWDData] [LocalWDIntegralAPI] {p : ℕ} [Fact p.Prime]

namespace FRep.LocalGeometric

export LocalWDIntegralAPI (norm_le_of_mem_localWD_roots le_norm_of_mem_localWD_roots)

theorem norm_le_one_of_mem_localWD_roots
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {X : FRep (QpBar p) (AbsGal K)} (hX : X.LocalGeometric)
    (he : ∀ τ i, i ∈ X.localHT τ → 0 ≤ i)
    {w : LocalWeil K} (hw : 0 ≤ deg w) {x : QpBar p} (hx : x ∈ X.localWD.r.roots w) :
    ‖x‖ ≤ 1 := by
  simpa only [mul_zero, zpow_zero] using hX.norm_le_of_mem_localWD_roots 0 he hw hx

end FRep.LocalGeometric

namespace FRep.Geometric

variable {F : Type} [Field F] [NumberField F]
  {X : FRep (QpBar p) (AbsGal F)} (hX : X.Geometric)
  {v : FinPlace F} {w : LocalWeil v.Comp} {x : QpBar p}

include hX

theorem norm_le_of_mem_wd_roots (a : ℤ) (ha : ∀ τ i, i ∈ X.ht τ → a ≤ i)
    (hw : 0 ≤ deg w) (hx : x ∈ (X.wd v).r.roots w) :
    ‖x‖ ≤ ‖(q (LocalWeil v.Comp) : QpBar p)‖ ^ (deg w * a) :=
  (hX.loc v).norm_le_of_mem_localWD_roots a (fun _ i => by rw [← ht_local]; exact ha _ i) hw hx

theorem le_norm_of_mem_wd_roots (b : ℤ) (hb : ∀ τ i, i ∈ X.ht τ → i ≤ b)
    (hw : 0 ≤ deg w) (hx : x ∈ (X.wd v).r.roots w) :
    ‖(q (LocalWeil v.Comp) : QpBar p)‖ ^ (deg w * b) ≤ ‖x‖ :=
  (hX.loc v).le_norm_of_mem_localWD_roots b (fun _ i => by rw [← ht_local]; exact hb _ i) hw hx

theorem norm_le_one_of_mem_wd_roots (he : X.Effective)
    (hw : 0 ≤ deg w) (hx : x ∈ (X.wd v).r.roots w) :
    ‖x‖ ≤ 1 := by
  simpa only [mul_zero, zpow_zero] using hX.norm_le_of_mem_wd_roots 0 he hw hx

end FRep.Geometric

end OAI.NumberTheory.Langlands
