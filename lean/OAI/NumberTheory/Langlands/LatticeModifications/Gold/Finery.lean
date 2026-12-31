module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Backing
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Silk
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Premiere
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Head

/-! # Financing premieres from high clearance -/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open Clearance Mandate PIT Supply Ministry Clerk

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}
  {D : Domain S.clock} {ps : PriceSheet D} {tc : TariffCard}
  {x : Qty} {a : ℝ}

variable {I : Type} {M : Machine I} {Ω : Worth.Mask S}

structure Salon (H : Head P) (ps : PriceSheet D) (tc : TariffCard)
    (r : Cab M P) (e : Eagle P.s Ω) : Prop extends Silk P ps tc where
  basic : (r.floor e).Basic
  rent : e.rent = P.rent
  crown : e.P = H.k.province
  back : Backing P.s H.neutral H.D

def silkColor (r : Cab M P) (e : Eagle P.s Ω) (d : Bool) (u : Qty) :=
  (r.floor e).color d ((wing r.wheel P.s d).here u)

namespace Salon

variable {r : Cab M P} {e : Eagle P.s Ω} {H : Head P}
  (s : Salon H ps tc r e)
include s

lemma finance {d} {u : Qty} (t : Thread P tc d u a) (ha : 0 < a)
    {κ v : ℝ} (hk : 1/4 ≤ κ) (hv : 0 ≤ v) (vc : v ≤ 2 / D.θ * a) :
    Backed H.k κ (silkColor r e d u) v := by
  let G := sideFace P d
  let z : G → ℝ := (wing r.wheel P.s d).here u
  let q : Stage l := ⟨_,s.back.ord (),H.neutral false⟩
  refine ⟨?_,hv,?_⟩
  · rw [← s.crown]
    exact (s.basic.good d).extensive t.white le_rfl
  have col : H.rise.cloth (silkColor r e d u) = q.arrange (P.span G z) := by
    ext i
    rw [Rise.cloth_apply,silkColor,r.wing_polar]
    rfl
  have eg : G = P.side d := s.good.wing d
  have sub : G ⊆ P.F := eg ▸ P.side_sub d
  have nz : 0 ≤ z := fun i ↦ Rat.cast_nonneg.mpr (t.white.nonneg i)
  have high : tc.g * a ≤ ∑ i, z i := by
    let i : G := ⟨button P d,by rw [eg]; exact (button P d).property⟩
    exact (show tc.g * a ≤ z i from t.high).trans
      (Finset.single_le_sum (fun j _ ↦ nz j) (Finset.mem_univ i))
  rw [col]
  exact s.sheet.finance s.offers s.good (r := q) rfl sub
    (fun i h ↦ s.colors i (sub h)) ha nz high hk hv vc


lemma speed : Speed P.s D.θ :=
  .of_le s.sheet.domain.θ_pos (min_le_left ..)
    (fun i ↦ (min_le_right ..).trans (s.blue.speed i))

variable (sep : Separate) [(l.roster Unit).Valid]
include sep

lemma premier {j : ℚ} (vel : Velvet P tc x j)
    {n} (a : Standard H.D.A n) {U} (u : H.D.A.D.Coin U)
    (sol : Solid l (under l U)) (cl : Clear l (under l U) Ω)
    {f : e.P.O.Fee} (hf : e.P.O.Valid f) {d : ℝ} (dj : d ≤ j)
    (pay : ∀ z, f (e.P.site P.s.q z) ≤
      d * H.k.coupon a.m a.sign n U (H.k.province.site P.s.q z)) :
    Premiere (r.floor e) P.feather.paint x j f := by
  obtain ⟨M,certified⟩ := a.certify s.back H.k
  let v : ℝ := j / D.θ
  have jv : j ≤ v := by
    apply (le_div_iff₀ s.speed.pos).mpr
    exact mul_le_of_le_one_right vel.pos.le (min_le_left ..)
  have vv : 0 ≤ v := vel.pos.le.trans jv
  have backs {d u w} (t : Thread P tc d u j) (hw : 0 ≤ w) (wv : w ≤ 2*v) :
      M.Backs e.P (silkColor r e d u) w := by
    rw [s.crown]
    exact a.backs s.back H.k certified sep (s.finance t vel.pos a.aperture hw (wv.trans (by
      dsimp [v]; exact le_of_eq (by ring))))
  have v2 : v ≤ 2*v := by linarith
  refine ⟨hf,M,v,_,sol,cl,
    ⟨certified.nn,vv,backs (vel.thread s.toSilk false) vv v2,2*v,D.θ,s.speed,vv.trans v2,?_,
      backs (vel.thread s.toSilk true) (vv.trans v2) le_rfl⟩,?_,?_⟩
  · rw [show 2*v-v=v by ring, div_mul_cancel₀ _ s.speed.pos.ne']
  · let := (l.setting Unit).action
    intro z
    refine (pay z.1).trans ?_
    have bill := certified.read sol z.1
    rw [Standard.coupon,bezel_under u.clopen] at bill
    rw [bill]
    exact mul_le_mul_of_nonneg_right (dj.trans jv) (by
      rw [← M.toll_eq certified.nn sol]
      exact Wall.Shape.Center.toll_nonneg ..)
  · obtain ⟨u,th,b⟩ := vel.hem s.toSilk r s.basic.eagle s.rent false
    obtain ⟨f,hf,_⟩ := backs th vv v2
    obtain ⟨live,read⟩ := hf _ sol
    exact ⟨_,Or.inr ⟨_,u,(sub_add_cancel x u).symm,b,th.white,live⟩,
      funext fun z ↦ read z.1⟩

end Salon

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
