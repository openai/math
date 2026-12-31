module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Aura
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Late
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Stable
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Witness
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Air
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Get

/-!
# Passing deep lenses back to entry

For an aperture k, go out to a coupon aiming _exactly_ at aperture k;
these are eventually stable and cashable since their coupon inputs tend to k.
Compared at shallower depth, the resulting coupon is below the shallow
film link in plate order, because this can be tested on all speakers.
Thus deep cash is below the shallow entry for every customer.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

variable [Serre.Available.{0}]
variable {Q : Ministry.Floor r h e} {paint : Worth.Paint S r}

open Worth Epic.Crate

lemma entry_le {x} {b : Batch M.N} (hb : Swarm r x b)
    {u : Receipts M b} (hu : Receipts.Valid r.U u)
    {P R : Plate L} (h : Tight r x x P R) :
    entry r u P ≤ entry r u R := by
  let f : Tape M b b := fun i => Mat.id _ _ _
  have e : f.map L = fun _ => aid _ := by
    funext i
    simp [Tape.map, Tape.val, f]
  have g := h hb hb f u u hu hu
  rw [e] at g
  simp at g
  exact (subtle_iff_air ..).mp g

/-- Plate order can be tested against all speakers:
choose a speaker of mass 1 on a specified mark, then
use the exact whiskering formula for ν. -/
lemma heard_test (abo : Aboard r L) {x} {P R : Plate L}
    (h : ∀ a m c, Speaking r x a m c → heard r a P ≤ heard r a R) :
    OrdLE r x P R := by
  intro A m z
  obtain ⟨E, g⟩ := rent M r m zero_le_one
  have sh : Speaking r x (⟨A, E⟩ : Client M) m 1 :=
    ⟨z, tendsto_const_nhds.congr (fun i => (g i).symm)⟩
  have t := (subtle_iff_air ..).mpr (h _ _ _ sh)
  unfold Subtle Thin at t
  refine t.congr fun i => ?_
  have hu : 0 < r.unit m i := (r.s i).unit_pos _
  dsimp only [Client.sees, Plate.wr]
  rw [eq_div_iff hu.ne', (abo.full i).toGood.ν_defect_wr, mul_assoc, g i, mul_one]


namespace Bank
variable [PrintingKit] (B : Bank Q paint) (abo : Aboard r L)
include B abo

/-- Comparing display cuts suffices to compare plates at all
ordinary markers. -/
lemma ord_test {f g : s.Pair → ℝ} (hf : SmallFee f) (hg : SmallFee g)
    (h : ∀ a m, Fly Q a m → cut Q a f ≤ cut Q a g) (x) :
    OrdLE r x (Q.screen f) (Q.screen g) := by
  apply heard_test abo
  intro a m c z
  have k := B.fly z
  exact (k.famous.get hf).ge.trans (((window Q).dial.get_mono (h _ _ k)).trans
    (k.famous.get hg).le)

omit [Serre.Available] [PrintingKit] B abo in
private lemma back (j : ℝ) :
    ∃ k : ℕ → ℝ, Tendsto (fun n => (n, k n)) atTop (atTop ×ˢ 𝓝 j) ∧
      ∀ᶠ n in atTop, target n (k n) = j := by
  have h := yaw_tendsto
  refine ⟨fun n => j / (yaw n), tendsto_id.prodMk ?_, ?_⟩
  · simpa only [div_one] using! (tendsto_const_nhds (x := j)).div h one_ne_zero
  filter_upwards [h.eventually (lt_mem_nhds zero_lt_one)] with n hn
  rw [target, mul_div_cancel₀ j hn.ne']


/-- For entry at a fee ≤ link(K,j,t), positive aperture, same-aperture L
sufficiently deep in the chest is contained in that entry
(image in the audience). Compensate yaw to land an exact
deep slot; stability handles this perturbation. -/
lemma deep_entry_of_le [OpenWater] (stable : Q.Stable) {x b} (aud : Audience r x b)
    {u : Receipts M b} (hu : Receipts.Valid r.U u)
    (K : Worth.Mask S) {j t : ℝ} (hj : 0 < j) (ht : 0 ≤ t)
    {w : s.Pair → ℝ} (hw : SmallFee w) (hwl : w ≤ link s (Ω ⊓ K) j t) :
    ∃ T ≥ t, let C := (chest Q false 0 x b).cabin
      C.icon.push ((dial Q).get (C.prism.L K j T)) ≤
        entry r u (Q.screen w) := by
  obtain ⟨⟨_, _, y⟩, _, f⟩ := B.wind.swap.picked aud
  have z := B.fly y
  obtain ⟨k, h, equ⟩ := back j
  have v := B.basic.eagle
  obtain ⟨n, d, eqk, slot, stick, cheap⟩ :=
    ((v.air.depth_tendsto.eventually (eventually_ge_atTop t)).and
      (equ.and (h.eventually ((B.slot_joint false hj).and
        ((stable.coupon hj 0 .zero).and (coupon_small v hj e.O.costs.zero_mem)))))).exists
  have s1 {a m} (z : Fly Q a m) :
      cut Q a (e.coupon n K (k n) 0) = (lens Q a false 0).L K j (e.depth n) := by
    rw [← eqk]; exact slot K _ _ z
  refine ⟨_, d, ?_⟩
  have sm := cheap K
  have sq := stick K x x
  refine le_trans (b := entry r u (Q.screen (e.coupon n K (k n) 0))) ?_ ?_
  · refine Eq.le (Eq.trans ?_ (f.2 _ sq u hu))
    apply congrArg (pick r L x b).icon.push
    refine Eq.trans (congrArg (dial Q).get (s1 z).symm) (z.famous.get sm)
  apply entry_le (aud.1.of_zero B.wind.pad) hu
  apply abo.sail.tight
  refine .mono (B.ord_test abo sm sm (fun _ _ _ => le_rfl) x) sq ?_
  refine B.ord_test abo sm hw (fun a m y => ?_) x
  refine le_trans (b := cut Q a (link s (Ω ⊓ K) j t)) ?_ (y.famous.anti hw (link_small hj.le ht) hwl)
  have g : endpt e false 0 K j t = link s (Ω ⊓ K) j t := zero_add _
  rw [s1 y, ← g]
  exact (B.reach y false .zero K).nest hj.le ht d

/-- Same-aperture containment at the link. -/
lemma deep_entry [OpenWater] (stable : Q.Stable) {x b} (aud : Audience r x b)
    {u : Receipts M b} (hu : Receipts.Valid r.U u)
    (K : Worth.Mask S) {j t : ℝ} (hj : 0 < j) (ht : 0 ≤ t) :
    ∃ T ≥ t, let C := (chest Q false 0 x b).cabin
      C.icon.push ((dial Q).get (C.prism.L K j T)) ≤
        entry r u (Q.screen (link s (Ω ⊓ K) j t)) :=
  B.deep_entry_of_le abo stable aud hu K hj ht (link_small hj.le ht) le_rfl

end Bank
end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
