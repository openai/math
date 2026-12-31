module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.MarketAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Site.FadesEO
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion.FadesBlend
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Predict

/-! # The mix theorem -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  [Finite σ]
  {C : City S σ T} [C.Flourishes] {i j : C.Site}
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [C.Detects] [Node.Dulling R.k]

lemma Site.mix (t : T.Warm) {n x y z α β γ} (q : ℚ)
    (hx : i.w.Voucher x n α) (hy : i.w.Voucher y n β) (hz : i.w.Voucher z n γ)
    (he : EO.part n α = EO.part n β + q • EO.part n γ) :
    Later i (fun j a => (C.battalion.q j).desk.Blend (a.script x) (a.script y) q (a.script z)) := by
  obtain ⟨u,mu,eu⟩ := hx.witness
  obtain ⟨v,mv,ev⟩ := hy.witness
  obtain ⟨w,mw,ew⟩ := hz.witness
  have e : EO.part n (EO.charge (u - (v + q • w))) = 0 := by simp [eu,ev,ew,he]
  apply later_blend
  intro d d' d'' _ _ _ p p' p''
  let pix := i.healthy.pixel d ⊓ i.healthy.pixel d' ⊓ i.healthy.pixel d''
  apply Site.fadesEO (z:=pix) t e
  rw [map_sub,map_add,map_smul,Rat.cast_smul_eq_qsmul]
  exact (Site.entry (z:=pix) mu p (fun _ h => h.1.1)).sub
    ((Site.entry (z:=pix) mv p' (fun _ h => h.1.2)).add
      ((Site.entry (z:=pix) mw p'' (fun _ h => h.2)).smul q))


lemma market_of (t : T.Warm) (h : C.Gates → C.Issuing) : C.Market where
  issue := h
  mix {a i _ _ _ _ _ _ _} q hx hy hz he :=
    let ⟨j,f,m⟩ := (Site.mix (i:=⟨a,i⟩) t q hx hy hz he).some
    ⟨_,j.2,f,m⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
