module
public import OAI.NumberTheory.ShaFiniteness.Gauge.Gain
public import OAI.NumberTheory.ShaFiniteness.Fee.Shrink

/-!
# Additivity of gains on blocks
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Cabinet
open Filter OAI.NumberTheory.RankCircuits NSA Growth

set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square (Stamp)
open Stage.Obj
variable {D : Script} (C : Cabinet D) (s : C.menu)
variable {ι : Type} (b : D.S ⟶ᵢ fixed ι)

theorem stable_block_web {κ : Type} (d : D.S ⟶ᵢ fixed κ) (t) (i) :
    ((C.slot s).block b i).Stable (C.web s d t) := by
  refine Hom.Stable.iSup fun k => (C.block_suffix s b i _).map ?_
  exact ((C.slot s).act_commute (D.rat_lift (Op.rat_block ..))
    (D.rat_lift (Op.rat_block ..)) ((Op.block_commute ..).map D.lift)).eq

variable [Fintype ι]

private theorem gain_sum (L : (C.slot s).Bases)
    (h : ∀ᶠ u in cofinite, L u = (C.slot s).base u)
    (e : ∀ u, Unram D.K u.1 → L u = (C.slot s).enf u)
    (k : let A := ((C.slot s).can 0).modify L h; ∀ i, A.Integral A ((C.slot s).block b i))
    {X} (g : (C.slot s).Good X) (hs : ∀ i, ((C.slot s).block b i).Stable X) :
    (C.slot s).gain L X =
      ∑ i, (C.slot s).gain L (((C.slot s).block b i).map X) := by
  let A := ((C.slot s).can 0).modify L h
  have j (i) : ((C.slot s).sep 0).Integral ((C.slot s).sep 0) ((C.slot s).block b i) :=
    (C.full s).integral_sep_vert (Op.good_block ..) (by simp)
  have ga : A.Good X := ((C.slot s).can 0).good_modify.mpr g
  have key {Y} (g : (C.slot s).Good Y) :
      (C.slot s).gain L Y = ((C.slot s).sep 0).price Y - A.price Y :=
    eq_sub_of_add_eq' ((C.slot s).price_gain g 0 L h e).symm
  have o := (C.slot s).block_ortho b
  have r := (C.slot s).sum_block b
  rw [key g, o.price_eq_sum j r (g.sep 0) hs, o.price_eq_sum k r ga hs, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (key (g.map (C.full s)
    (D.rat_lift (Op.rat_block ..)))).symm

theorem gain_web {κ : Type} [Finite κ] (d : D.S ⟶ᵢ fixed κ) (t) :
    (C.slot s).gain (C.slot s).base (C.web s d t) =
      ∑ i, (C.slot s).gain (C.slot s).base (((C.slot s).block b i).map (C.web s d t)) :=
  C.gain_sum s b _ (Eventually.of_forall fun _ => rfl)
    (fun _ u => ((C.slot s).enf_eq u).symm)
    (fun i => C.integral_block s b 0 i) (C.good_web s d t) (C.stable_block_web s b d t)

theorem gain_probe (p : Fee.Probe D) (a : ∀ i, Commute (D.lift (Op.block b i)) p.A)
    (e : ∀ i E, E ∈ p.extra → Commute (D.lift (Op.block b i)) E) :
    (C.slot s).gain (C.shrink s p) (C.probe s p) =
      ∑ i, (C.slot s).gain (C.shrink s p) (((C.slot s).act p.A).map
        (((C.slot s).block b i).map (C.web s p.block p.thinner))) := by
  have k (i) : Commute ((C.slot s).block b i) ((C.slot s).act p.A) :=
    (C.slot s).act_commute (D.rat_lift (Op.rat_block ..)) p.okA.rat (a i)
  rw [C.gain_sum s b _ (C.shrink_fin s p) _ _ (C.good_probe s p)
      (fun i => (C.stable_block_web s b _ _ i).map (k i).eq)]
  · refine Finset.sum_congr rfl ?_
    intro i _
    rw [probe, ← Hom.mul_map, (k i).eq, Hom.mul_map]
  · intro u hu
    rw [(C.slot s).enf_eq hu]
    exact C.shrink_eq s p ((C.slot s).enf_eq hu)
  · exact fun i => C.integral_shrunk s p (Op.good_block ..) (e i) 0 0 (by simp)

end OAI.NumberTheory.ShaFiniteness.Cabinet
