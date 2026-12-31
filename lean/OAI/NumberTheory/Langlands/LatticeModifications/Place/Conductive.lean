module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Tailor
public import OAI.NumberTheory.Langlands.LatticeModifications.Tailor.Conductive
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Down
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Lattice
import OAI.NumberTheory.Langlands.GraphSquare
import OAI.NumberTheory.Langlands.Wires.Ticks
import OAI.NumberTheory.Langlands.Wires.Free
import OAI.NumberTheory.Langlands.AF.AFGraph
import OAI.NumberTheory.Langlands.ThroughTransverse

/-!
# Conductivity from coherent active cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac

open Supply

section
variable [Wires.ExtensionKit.{0,0}]

/-- Coherent graph panels with empty support are induced by a centred arrow. -/
lemma graph_center (A : Cloud)
    {K : Ac.{0}} (F : AF K A.N) {X Y : K}
    (f : ∀ v : Size, Mor (A.W.eval v (F X)) (A.W.eval v (F Y)))
    (hdown : ∀ (s v : Size) (le : s.val ≤ v.val),
      (A.W.down le (F (bip X Y))).push ((F.seq (A.W.eval v)).graphSb (f v)) =
        (F.seq (A.W.eval s)).graphSb (f s))
    (hfree : ∀ v : Size, A.R.SupportsSb ⊥ ((F.seq (A.W.eval v)).graphSb (f v))) :
    ∃ g : Mor (A.intoCenter.F (F X)) (A.intoCenter.F (F Y)),
      ∀ v : Size, (A.center.W.eval v).map g = f v := by
  have hr (s v : Size) (le : s.val ≤ v.val) : A.W.res le (f v) = f s := by
    let t : AT (F.seq (A.W.eval v)) (F.seq (A.W.eval s)) :=
      ⟨fun X => A.W.down le (F X), fun g => A.W.down_nat le (F.map g)⟩
    exact (F.seq (A.W.eval s)).graphSb_inj.mp <| Eq.trans
      (t.graphSb_eq _ _ (A.W.down_epic le _) (A.W.down_res le (f v))).symm
      (hdown s v le)

  let v (n : ℕ) : Size := ⟨n + 1, by positivity⟩
  have mono (n) : (v n).val ≤ (v (n+1)).val := by dsimp [v]; push_cast; linarith
  have cofinal (t : ℝ) : ∃ n, t ≤ (v n).val := by
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ⟨n, hn.le.trans (le_add_of_nonneg_right zero_le_one)⟩
  obtain ⟨m, e⟩ := A.W.of_tower _ mono cofinal (fun n => f (v n))
    (fun n => hr _ _ (mono n))
  refine ⟨A.R.stored.centerMk m ?_, fun s => ?_⟩
  · change A.R.stored.Supports (X := F X) (Y := F Y) ⊥ m
    intro p q h
    refine A.W.coeff_ext_cofinal fun t => ?_
    obtain ⟨n, le⟩ := cofinal t
    refine ⟨_, le, ?_⟩
    rw [A.R.coeff_move, A.R.coeff_move, e, ← A.R.movePP_map, ← A.R.movePP_map]
    apply (F.seq (A.W.eval (v n))).graphSb_inj.mp
    rw [← RawPP.Hom.wireSb_graph_seq, ← RawPP.Hom.wireSb_graph_seq]
    exact hfree (v n) h
  · change A.W.coeff m s = _
    obtain ⟨n, le⟩ := cofinal s
    rw [← A.W.res_coeff le, e, hr]

end


open WireSys

private lemma flat_op {K : Ac} [Tensor K] {S : WireSys K} {X : K} {p : S.pred X}
    (h : S.Flat p) : S.op.Flat (S.toOp X p) :=
  fun {Y} q => sub_eq_zero.mp ((S.rk_rect_toOp_sub (Y := Y.unop) p q).trans
    (sub_eq_zero.mpr (h q)))

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {g : Foundry B S}
variable {d : Podium B} {p : Nat.Primes}

attribute [local instance] Podium.minusQ

theorem Issuer.conductive (t : Issuer d) : t.tailor.Conductive where
  independent := t.bullet.independent
  flat v X p := ⟨_, d.turn v, _, rfl, flat_op (t.flat _ (X := X.unop) p)⟩
  graph {X Y} p f h := by
    let F : AF B.N.op d.A.op.N := d.emb.op.toAF
    let r := (t.rail (X := (bip X Y).unop) p).op
    let n := d.A.op.armorCompare
    let g (v : Size) := (n v).map (X := F X) (Y := F Y) (f v)
    have e (v : Size) : (F.seq (d.A.op.W.eval v)).graphSb (g v) = r.cut v.property :=
      ((n v).hom.wireSb_graph_seq F (f v)).symm.trans
        ((congrArg ((n v).sb (X := F (bip X Y))) (h v).symm).trans
          (d.A.armorCompare_turnCut v
            (Y := d.emb (bip X Y).unop) ((t.rail (X := (bip X Y).unop) p).cut v.property)))
    obtain ⟨a, k⟩ := graph_center d.A.op F g
      (by
        intro s v le
        rw [e, e]
        exact r.down s.property le)
      (by
        intro v
        rw [e]
        exact d.A.R.supportsSb_op (t.free v.property (X := (bip X Y).unop) p))

    refine ⟨a, fun v => ?_⟩
    exact (k v).trans (d.A.op.armorCompare_map v (X := F X) (Y := F Y) (f v))

end OAI.NumberTheory.Langlands.LatticeModifications.Place
