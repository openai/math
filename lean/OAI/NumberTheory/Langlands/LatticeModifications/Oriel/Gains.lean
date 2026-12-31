module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Foils
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.WitnessSlot
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Hood
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Locket
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Gilt

/-! # Fee at an ordinary packet -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable [DayLaw] [CastLaw] [CanvasLaw] [WhAPI]
    [Service] [MonocleAPI] [OpenWater] [HarborCore]

section

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {t : Narrow x}
  {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {b : x.Buttons} {s : ℕ → ℕ}
  {c z : Seal.Mode}
  {w : (x.scene U F m).seed.Obj} {y : ℚ}
  {B : (x.venue U c F m).C.Obj}
  {f : B ⟶ ((x.scene U F m).gen c).obj w}
  (hb : t.Backed U F a m b s)
  {n : ℕ} {fare : Qty → ℚ → ℝ}
  (ht : XP.Brilliance t U F a m n fare)
  (hw : Ordinary w) (hf : Wh t U F a m c z w y f)

include hb ht hw hf

lemma gains {p} (one : (bare x U F m).test.rank p = 1)
    (live : Live F a (port U F m w p).tag.width y) :
    MvPolynomial.eval (rc (qr ((bare x U F m).test.label p))) (duelist w B) =
      -(fare (port U F m w p).tag.width y : ℂ) := by
  have k := hb.choose_spec
  have slot : WitnessSlot w p := witnessSlot hb live.white
  rw [foils hb hf one live slot.ok slot.forms]
  have z := xray_bino hb.life.polished.toStocked (show BareLive p a w y from live)
  have R := HarborCore.reckon k.aboard.sail.anchor z.paid.swarm slot.forms
  obtain ⟨g,G,mass⟩ := gild k.age.polished.toSetup (w := w) one hw
  have fee := R.rate (P := ⊤) (Q := brow t m y) (fun _ _ => ht.fee live) G mass
  rw [mul_one] at fee
  have e := tendsto_nhds_unique (locket slot.ok k.age.lamp R (brow t m y)) fee
  rw [← neg_sub]
  apply congrArg Neg.neg
  rw [← Complex.ofReal_sub]
  exact congrArg Complex.ofReal e

end

theorem annualProof [HoodAPI] : AnnualAPI where
  eval {_ I K _ T x t U F a m b s c z w y B f} hb {_ fare} ht hw hf q live := by
    obtain ⟨_,_,d,k,surj,_⟩ := (HoodAPI.hood hb).wheel
    obtain ⟨u,hu⟩ := surj q
    let p := k.point (bundle d u)
    have one : (bare x U F m).test.rank p = 1 := k.cal.pencil.rank u
    have lab : (bare x U F m).test.label p = q := (k.cal.pencil.label u).trans hu
    have width : (port U F m w p).tag.width = w.1.val.width + F.extend q := by
      refine (Playbill.plate_width ..).trans (congrArg (_ + ·) ?_)
      exact p.2.approaches.supports.extend_pack.symm.trans (congrArg F.extend lab)
    rw [← width] at live ⊢
    exact (congrArg (fun r => MvPolynomial.eval (rc (qr r)) (duelist w B)) lab.symm).trans
      (gains hb ht hw hf one live)

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
