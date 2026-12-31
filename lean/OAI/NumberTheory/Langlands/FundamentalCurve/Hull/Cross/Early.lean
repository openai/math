module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross.Station.Connections
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross.API

/-!
# The pre geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross

open ED ED.Torsion ED.Code
open Mirror Spindle
open scoped Ac Space Matrix

variable {G : Ac.{0}} [Abel G] [Space G] {X : G} {n : Type} [Fintype n]
    [Division] [TorsionData] [Phases]
variable {I J : Type} [Fintype I] [Fintype J]

namespace Station

variable {b : Bundle n X} (s : Station b I J)

variable [Measured G] [PhaseLaws] [TorsionLaws] [UnaryLaws]

lemma early :
    LocalPre X s.cost.m s.cost.n (CopiesOn X (Middle s.B)) s.P s.Jcut s.edge where
  weightP j ℓ := by
    rw [← rangeP, ← Length.rk, ℓ.rk_monic (s.liftP_monic j),
      s.gear.inLength (s.entersP j)]
    change _ = ↑(Fintype.card I * (s.left j).d.toNat) * ℓ X
    rw [Nat.cast_mul,mul_assoc]
  weightJ k ℓ := by
    rw [← rangeJ, ← Length.rk, ℓ.rk_monic (s.liftJ_monic k),
      s.gear.inLength (s.entersJ k)]
    change _ = ↑(Fintype.card I * (s.right k).d.toNat) * ℓ X
    rw [Nat.cast_mul,mul_assoc]
  fans := by
    have hs := s.ok.ample
    have h p (hp : vp p ᵥ* mp s.L ≠ 0) : Denominators s.A (vp p ᵥ* mp s.L) := by
      rw [s.vp_row] at hp ⊢
      exact (s.gear.matches' (fun e => hp (by rw [e]; simp))).denominators
    obtain ⟨m⟩ := s.gear.stars.middle hs.symm hs.neg.ne h
    let i : IsoA (central s.A s.B (mp s.L)) (CopiesOn X (Middle s.B)) :=
      (bipro.iso (fun _ => (s.gear.e.trans m).symm)).trans (adapter _ _)
    refine ⟨_,_,s.liftP,s.downJ,fun j => s.spokes.fromPos j ≫ₐ i.hom,
      fun k => i.inv ≫ₐ s.spokes.toNeg k,s.liftP_monic,s.downJ_epic,s.rangeP,s.kerJ,?_⟩
    intro j k e
    rw [Mor.seq_assoc, ← Mor.seq_assoc i.hom,i.hom_inv,Mor.aid_seq,s.connect e]

end Station

open Down

omit [Abel G] [Division] [TorsionData] [Phases] in
lemma tints : Tints (ink G) where
  add a b Z := map_add (Space.scalar Z) ..
  mul a b Z := by rw [mul_comm]; exact map_mul (Space.scalar Z) ..
  one Z := map_one (Space.scalar Z)
  natural := Space.nat

lemma preResult [Measured G] [PhaseLaws] [TorsionLaws] [UnaryLaws]
    [StarLaw] [MatchingLaw] {b : Bundle n X} (h : b.Valid) (zero : b.T = 0)
    {L} (full : Full L) : GeoPre L (Space.scalar _) b.scanner := by
  intro I J _ _ c B ok
  obtain ⟨A,e,p,ma⟩ := MatchingLaw.exists_matches (tints (G := G)).effective
    (fun _ => rfl) h.coordinates
  let z : Gear b :=
    { T := gallery (ink G)
      A := A
      e := e
      stars := StarLaw.stars tints.effective p
      short := fun sh =>
        have sh : ShortExactA _ _ := sh
        ⟨sh.monic,sh.epic,sh.exact.range⟩
      scalar := fun _ => rfl
      matches' := ma _
      valid := h }
  let s : Station b I J := ⟨z,c,B,B,L,full,by simp [toll,zero],ok⟩
  exact s.early

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross
