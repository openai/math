module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Parade
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Cab.Pod
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Free
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Jubilee
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.ULaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.EarnAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Bitscope
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Burner

/-!
# A parade at weak layouts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

section

open Cube PIT Supply LongBridge Mandate Sleeve Rees Peak Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {M : Machine I} {P : Site l y}
  [Serre.Available.{0}]

variable (r : Cab M P) (H : Head P)

/-- Move schedule at an axis Pod. -/
abbrev march (d : Bool) (X : H.D.Rig) :=
  (r.till H d X).deposit.teller.schedule

def Marshal :=
  ∀ d X J h, Single (r.pod H d X J h) ∧
    Payroll (r.pod H d X J h) (march r H d X) r.bare (S.clock.totalDim+1)

/-- Pair collaboration at mask Ω. -/
def Cheers (L : Layout P) (X Y : H.D.Rig) (J K : Job M) (Ω : Worth.Mask S) :=
  let x := r.pod H false X J L.hx
  let y' := r.pod H true Y K L.hy
  ∃ (v : Arena _ M) (p : Duo x y' v) (b : Booth (Worth.Mask S) (dial r) x y')
      (A : High v) (R : Rees.Crown v),
    v.wharf.st = r.wheel ∧ p.C = L.C ∧
    ClearAt b Ω ∧ (b.bourse Ω).Valid p A R ∧
    Sleeve.Capsule (b.bourse Ω) p A (march r H false X) (march r H true Y)

/-- For every weak layout we can occupy both witness pods,
jointly supplying pair receipts for every positive mask. -/
def Marches :=
  Marshal r H ∧ ∃ J : Job M, ∀ X, ∀ L : Layout P, L.Weak →
    ∀ Ω, 0 < Worth.mass Ω Ω → Cheers r H L X X J J Ω

variable {r H}

theorem Marches.roll (h : Marches r H) (good : P.Good)
    (ladle : HasLadle r.U r.bare.lamp (Worth.Mask S)) :
    Roll r H := by
  obtain ⟨m,J,cheer⟩ := h
  refine ⟨fun d X w ray => ⟨(m d X J 0).2 w ray,?_⟩⟩
  intro c g j wide shines clear pos ok n _ _ f vouch
  obtain ⟨L,gap⟩ := exists_gap good clear
  have sx := (m false X J L.hx).1
  have sy := (m true X J L.hy).1
  have parade : Parade r g (r.pod H false X J L.hx) (r.pod H true X J L.hy)
      (march r H false X) (march r H true X) := by
    intro Ω pos
    obtain ⟨v,p,b,A,R,wheel,e,ct,val,cap⟩ := cheer X L gap.toWeak Ω pos
    refine ⟨v,p,b,A,R,wheel,ct,val,cap,?_⟩
    intro i ip z bw wh
    obtain ⟨wx,wy⟩ := gap.white good wh ip bw
    refine ⟨.inl rfl, (sx.margin_iff _ _ rfl).mpr ?_, (sy.margin_iff _ _ rfl).mpr ?_⟩
    · rw [e]; exact wx
    · rw [e]; exact wy
  refine parade.redeems good clear ladle pos shines ok ray.nonneg ?_
  intro _ _ _ _ _ cap
  cases d
  · rw [pivot_left good ray.supports]
    exact cap.left vouch
  · rw [pivot_right good ray.supports]
    exact cap.right vouch

end

/-! ## Annual deposition -/

open PIT Sleeve Peak Supply Rees Mandate

section

lemma single_white {F : Face} (one : F.HasOneSlot)
    {w : Qty} (ray : F.Sunray w) : F.White w where
  supports := ray.supports
  nonneg := ray.nonneg
  positive a ha := by
    obtain ⟨r,e⟩ := one
    rw [e, Finset.mem_singleton] at ha
    by_contra! h
    apply ray.ne
    funext c
    by_cases hc : c ∈ F
    · have s := Face.slot_mem hc
      rw [e, Finset.mem_singleton, ← ha] at s
      exact le_antisymm (by simpa [←s] using h c.2) (ray.nonneg _)
    · exact ray.supports _ hc

variable {ρ : Wall.Roster} {T : Wall.Shape ρ}
    {I : Type}

open Emission

variable {K : Ac.{0}} [Tensor K] {S : Theme I} {U : UFrame I}
    {x : Years K S} {p : x.Wide} {m : S.Records} {F : Face}
    {Q : Wall.Counter T F}
    {b : x.Buttons} {g : ℕ → ℕ}
    {D : Teller.Deposit (m.station U F) (x.wide p m) Q}

variable [Teller.Deposit.EarnLaw]

lemma payroll (e : D.Fits b g) (J : Job (x.machine m)) (t : F → ℚ)
    (n : ℕ) (big : F.light g < n) :
    let pod := D.pod (J.wharf (m.station U F)) t
    Single pod ∧ Payroll pod D.teller.schedule (x.viewer m) n := by
  intro pod
  have sx : Single pod := ⟨e.healthy,e.one⟩
  refine ⟨sx,?_⟩
  intro w ray
  have live : Q.ledger.live w 0 :=
    (sx.live_iff _).mpr (single_white sx.one ray)
  obtain ⟨bat,s,pay⟩ := e.toPosted.breathes live
  refine ⟨bat,s,?_⟩
  intro Y P f h
  have voucher := pay (e.dim ▸ big) h
  exact ⟨voucher,e.earn _ _ rfl voucher.setup voucher.authorized⟩

end

open Lander Author
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
    {U : UFrame I} {K : Ac.{0}} [Tensor K] {E : Costumer K}
    {σ : Script} {T : Lander.Plate l E σ}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Lander.Tape T D} {b : Album x U} {P : Site l y}
    {a : Year b P} {H : Head P}

lemma marshal_of_grant [Teller.Deposit.EarnLaw] (grant : a.Grant H) (good : P.Good)
    (ages : ∀ d, ∃ n deck, b.run.years.Age U b.run.buttons n deck (P.side d) a.m ∧
      n (P.s.slot d) = S.clock.totalDim) :
    Marshal a.cab H := by
  intro d X J h
  obtain ⟨n,deck,age,dim⟩ := ages d
  have slots : (P.side d).slots = {P.s.slot d} := by cases d; exact good.left; exact good.right
  have fits := grant.fits d X n ⟨_,age⟩ dim
  have big : (P.side d).light n < S.clock.totalDim+1 := by simp [Face.light,slots,dim]
  exact payroll fits J h _ big

omit [GenericKit] in
theorem marches_of_cast [Serre.Available.{0}] {M : Machine I}
    (r : Cab M P) (H : Head P)
    {c : Census} {g : Sovereign} (m : Marshal r H)
    (cast : ∀ Ω, 0 < Worth.mass Ω Ω → ∃ T σ, (Plot.mk H T Ω σ).Approved c g)
    (J : Job M)
    (cheer : ∀ j : Jubilee P, j.Valid c g →
      Cheers r j.H j.L j.X j.Y J J j.Ω) :
    Marches r H := by
  refine ⟨m,J,?_⟩
  intro X L hw Ω pos
  obtain ⟨T,σ,h⟩ := cast Ω pos
  obtain ⟨i,_,⟨u⟩,⟨v⟩⟩ := (Plot.mk H T Ω σ).issuePairing
    (Filter.Eventually.of_forall fun _ => True.intro) X X
  obtain ⟨scope⟩ := Clerk.scope_exists Ω pos
  exact cheer ⟨⟨_,L,X,X,i,u,v⟩,scope⟩ ⟨h,hw⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
