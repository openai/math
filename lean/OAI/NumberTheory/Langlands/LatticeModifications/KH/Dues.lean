module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Fuse
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Subsidy
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Station claims payable at a yaw

The epoch yaw calculation applies to marked tests against ordinary
or chip increments. A positive-yaw chip upgrades to an ordinary
test at the lower gate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH
open Supply PIT Emission Filter Lander _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}

namespace Stay

variable {n k : ℕ} {a : ℚ} {v : Stay h.plate U y}
    {x u : Qty} {z z' : ℚ} {A C : I → Tokens} {t : I → Marker}

lemma chip_width (w : v.g.White u)
    (c : Paycheck.Chip (v.test n k) n u z C) :
    HasWidth U v.g C u :=
  (Approaches.const w.supports).congr (c.width.mono fun _ e => e.symm)

lemma chip_ord (w : v.g.White u) (z₀ : 0 < z)
    (c : Paycheck.Chip (v.test n k) n u z C) :
    ∃ t, OrdMark (v.test n n) u C t := by
  classical
  let mk : I → Marker := fun i => Classical.epsilon fun m =>
    (v.sta.K i).Marked (C i) m ∧ m.For v.g ∧ m.addr.batch = n ∧ (C i \ m.word).Steps
  have ok : ∀ᶠ i in U.f, (v.sta.K i).Marked (C i) (mk i) ∧
      (mk i).slots = v.g.slots ∧ (mk i).addr.batch = n := by
    filter_upwards [c.struck z₀] with i h
    obtain ⟨a,⟨e,-⟩,q,-⟩ := Classical.epsilon_spec h
    exact ⟨a,e,q⟩
  exact ⟨mk,⟨w,.from_approach (chip_width w c) le_rfl,c.allowed,
    ok.mono fun _ h => ⟨h.1,h.2.1⟩,ok.mono fun _ h _ => h.2.2.ge,c.spare⟩,c.plain⟩

lemma pay_ord (e : n ≤ k) (l : XP.Live v.g a x z)
    (q : OrdMark (v.test n k) x A t) :
    v.Due n a x z A :=
  ⟨l,(v.test_tier q).load,fun _ => ⟨_,(v.test_tier q).drop e⟩⟩

lemma pay_claim (e : n ≤ k) (l : XP.Live v.g a u z)
    (c : Paycheck.Claim (v.test n k) n u z C) :
    v.Due n a u z C := by
  rcases c with ⟨_,q⟩ | c
  · exact pay_ord e l q
  refine ⟨l,⟨⟨?_,c.allowed.fits⟩,c.plain,chip_width l.white c⟩,fun p => ?_⟩
  · filter_upwards [v.kit,c.allowed.valid] with i h a
    rw [← h]
    exact a
  · exact (chip_ord l.white p c).imp fun _ q => v.test_tier q

abbrev adjoin (A C : I → Tokens) := fun i => A i ∪ C i

lemma more (q : OrdMark (v.test n k) x A t)
    (l : XP.Live v.g a u z)
    (c : Paycheck.Claim (v.test n k) n u z C)
    (f : PIT.Fits (v.test n k) A t C) :
    OrdMark (v.test n k) (x+u) (adjoin A C) t := by
  rcases c with ⟨_,c⟩ | c
  · exact q.more f c.allowed (c.width.to_approach rfl) c.plain (Buffered.union q.trim c.trim)
  · exact q.more f c.allowed (chip_width l.white c) c.plain (Buffered.union q.trim c.spare)

end Stay

namespace Canton
variable {standard : Bool}
open Stay

variable [Serre.Available.{0}] {D : Daylight S}
    {v : Stay h.plate U y}
    {H' : Legend.Patch l} {j : ℕ}
    {R : Province l} {site : Site R} {r : I → Ribbon m.outpost S} {n : ℕ} {a : ℚ}
variable {x u : Qty} {z z' : ℚ} {A C : I → Tokens} {t : I → Marker}

lemma fusion {c : Census} {k : ℕ}
    (g : Canton D H' v j site r n a standard) (e : Permit D c h)
    (le : n ≤ k)
    (l : XP.Live v.g a x z)
    (q : OrdMark (v.test n k) x A t)
    (l' : XP.Live v.g a u z')
    (c : Paycheck.Claim (v.test n k) n u z' C)
    (f : PIT.Fits (v.test n k) A t C) :
    v.Soft (v.gem r (z+z') (adjoin A C))
      (v.blend (v.gem r z A) (v.gem r z' C) (adjoin A C)) :=
  g.fuse e (pay_ord le l q) (pay_claim le l' c)
    (pay_ord le (l.add l') (more q l' c f))
    (f.disj.mono fun _ d => ⟨Tokens.pay_disjoint d, Tokens.pay_union.symm⟩)

end Canton
end OAI.NumberTheory.Langlands.LatticeModifications.KH
