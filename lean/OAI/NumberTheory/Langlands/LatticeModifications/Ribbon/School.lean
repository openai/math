module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Coda
public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Reel
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Aura
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Stable
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Star
import OAI.NumberTheory.Langlands.LatticeModifications.WorthBasic

/-!
# The Clerk pays by dominant cost

For any audience and slot on the actual Ministry floor, read a pair
of valid unary fees on the province. At every sticker the corresponding
cut is antitone in that fee. We only need this for the vaults at
**joint width** on the base, not in the aperture charge.

The low cut agrees definitionally with the high cut at a constant
shift up by W, so this also gives all gap and other order comparisons
needed in Coda.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open PIT Supply Peak Clerk Custodian LongBridge Sleeve Pillar

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
  {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}
  {Q : Ministry.Floor r h e} {paint : Worth.Paint S r}
  [Serre.Available.{0}] [PrintingKit]

theorem toll_cut (bank : Bank Q paint) (st : Q.Stable) (money : Wealth M)
    {x q} (aud : Audience (M := M) r x q) (b : Bool) {f g}
    (hf : e.P.O.Valid f) (hg : e.P.O.Valid g) (le : g ≤ f) :
    (chest Q b f x q).vault.cut r.U q false ≤ (chest Q b g x q).vault.cut r.U q false := by
  obtain ⟨a,m,c,v,_,_,i,_,edge⟩ := bank.wind.swap.invite aud
  have vr := aud.1.forms money
  have small {f} (hf : e.P.O.Valid f) : SmallFee (e.toll b f) :=
    ⟨bank.basic.eagle.toll_nonneg hf b, bank.basic.eagle.toll_bounded hf.mem b⟩
  exact (edge _ (st.toll b hf x x) _ vr).symm.trans_le
    ((i.push_mono ((bank.famous v).antitone (small hg) (small hf) (fun j => le _))).trans_eq
      (edge _ (st.toll b hg x x) _ vr))

omit [PrintingKit] in
lemma cut_low (b : Bool) (f) (x q) :
    (chest Q b f x q).vault.cut r.U q true =
      (chest Q b (addC f Q.W) x q).vault.cut r.U q false := by
  have k : (chest Q b f x q).vault true = (chest Q b (addC f Q.W) x q).vault false := by
    change Q.screen _ = Q.screen _
    exact congrArg Q.screen rfl
  exact congrArg (entry r (Office.forms M q)) k

section
variable (bank : Bank Q paint) (st : Q.Stable) (money : Wealth M)
    {x q} (aud : Audience (M := M) r x q) (b : Bool) {f g}
    (hf : e.P.O.Valid f) (hg : e.P.O.Valid g)
include bank st money aud hf hg

theorem toll_prev (le : g ≤ f) :
    Prev r.U q (chest Q b f x q).vault (chest Q b g x q).vault := by
  intro k
  cases k
  · exact toll_cut bank st money aud b hf hg le
  · rw [cut_low,cut_low]
    exact toll_cut bank st money aud b
      (hf.shift (bank.basic.good b).sound bank.basic.imprint.pos.le)
      (hg.shift (bank.basic.good b).sound bank.basic.imprint.pos.le)
      (fun i => add_le_add_left (le i) Q.W)

theorem toll_kill (le : ∀ i, g i + Q.W ≤ f i) :
    (chest Q b f x q).vault.cut r.U q false ≤ (chest Q b g x q).vault.cut r.U q true := by
  rw [cut_low]
  exact toll_cut bank st money aud b hf (hg.shift (bank.basic.good b).sound bank.basic.imprint.pos.le) le
end

section

variable {R : Wall.Roster} {D : Wall.Shape R} {x y : Pod D M}

/-- Clock sweeps for Booths meeting the Clerk criterion at poses of a slot. -/
theorem school (bank : Bank Q paint) (st : Q.Stable) (money : Wealth M)
    (booth : Booth (Worth.Mask S) (dial Q) x y) (b : Bool)
    (q : Batch M.N) (w : Qty)
    {J : Type} (sketch : J → Seat x y) (ok : J → Prop) (fee : J → e.P.O.Fee)
    (aud : ∀ a, ok a → Audience r w q)
    (ready : ∀ a, ok a → Ready r.U (Ribbon.house booth q sketch a) q)
    (valid : ∀ a, ok a → e.P.O.Valid (fee a))
    (eq : ∀ a, ok a → Ribbon.house booth q sketch a = (chest Q b (fee a) w q).vault) :
    Sweep (booth.bourse Ω) q sketch ok fee Q.W := by
  apply Order.sweep
  refine ⟨ready _, ?_, ?_⟩
  · intro a l ha hl le
    rw [eq a ha,eq l hl]
    exact toll_prev bank st money (aud a ha) b (valid a ha) (valid l hl) le
  · intro a l ha hl le
    rw [eq a ha,eq l hl]
    exact toll_kill bank st money (aud a ha) b (valid a ha) (valid l hl) le


/-- Criteria for a sweep through all single-slot poses.
Slot bit here coordinates province cost, not an ordering of faces. -/
theorem swept {v : Arena D M} (st_eq : r = v.wharf.st)
    (bank : Bank Q paint) (st : Q.Stable) (money : Wealth M)
    (booth : Booth (Worth.Mask S) (dial Q) x y)
    (p : Duo x y v) (b : Bool) (k : ℚ)
    (fee : (Seat.arm x y b).P.Yaw → e.P.O.Fee)
    (ready : ∀ a, Rees.Bracket.Open p k a → Ready r.U (booth.chest a).vault a.box)
    (check : ∀ X Y a q, let z := (Seat.pose x y b X Y a).bracket q
      Rees.Bracket.Open p k z → e.P.O.Valid (fee a) ∧
        (booth.chest z).vault = (chest Q b (fee a) (X+Y) q).vault) :
    Swept (booth.bourse Ω) p b fee Q.W k := by
  intro X Y A g E c slot
  refine school bank st money booth b _ (X+Y) _ _ _ ?_
    (fun a h => ready _ (valid slot h))
    (fun a h => (check _ _ _ _ (valid slot h)).1)
    (fun a h => (check _ _ _ _ (valid slot h)).2)
  intro a h
  rw [st_eq, ← pose_cost b X Y a]
  exact ⟨(valid slot h).closed, (valid slot h).badge⟩

end
end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon
