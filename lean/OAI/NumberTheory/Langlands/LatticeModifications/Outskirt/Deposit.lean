module

public import OAI.NumberTheory.Langlands.LatticeModifications.Outskirt.Relay
public import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Agreement
public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Halo.Crop

/-!
## Depositing a renewed plate horizontally

Mirroring the loose prices is itself a renewal of the mirror prices —
provided we mirror through the maps doing the horizontal enlargement
on strict marks, and have the usual squeeze there.

And pushing these prices up to off-face words by excess steps
commutes with mirroring. Use the two facts together, then anchor
the narrow-face renewal to a wider renewal in the mirror.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Outskirt

open PIT Supply Bursary Filter WhFull.Halo
open scoped Ac

variable {I : Type} {M M' : Machine I} {p : Lamps M} {p' : Lamps M'}
  {s : Station I} {u : Cash M} {v : Cash M'} {g : Maps p p'}
  {P Q : Plate p} {P' : Plate p'} {y : Qty}

/-- Apply the yearwise horizontal enlargement to the whole plate. -/
def deposit (g : Maps p p') (Q : Plate p) : Plate p' :=
  fun i A => g i A (Q.cut i A)

private theorem ble {C : I → Tokens} {m : I → Marker}
    (wc : ∀ᶠ i in s.U.f, Works u v g P P' i (s.K i))
    (a : OrdMark s y C m)
    {R T : ∀ i, (p i).Cut (M.V i (C i))}
    {R' T' : ∀ i, (p' i).Cut (M'.V i (C i))}
    (r : ∀ᶠ i in s.U.f, g i _ (R i) = R' i)
    (t : ∀ᶠ i in s.U.f, g i _ (T i) = T' i)
    (e : Ble s p m R T) : Ble s p' m R' T' := by
  apply Tendsto.congr' _ e
  filter_upwards [wc, a.allowed.valid, a.plain, r, t] with i w hi pi r t
  rw [← r, ← t, w.cost hi pi]

theorem renew_deposit [Serre.Available.{0}] [LoanBank] [OpenWater]
    (wc : ∀ᶠ i in s.U.f, Works u v g P P' i (s.K i))
    (r : Renewal s y P Q)
    (b : Aboard s p') (h : Squeeze s y y P' P') :
    Renewal s y P' (deposit g Q) := by
  -- A successful bump in the source gives one in the mirror too.
  apply (renewal_iff b h).mpr
  intro m A a plain
  obtain ⟨D, d⟩ := LoanBank.advance b.toAdjusted a.spare a.need_tendsto
  have o := d.ordinary b.toAdjusted a plain
  let f : Coins M D := fun i => u i _
  let f' : Coins M' D := fun i => v i _
  have mint : ∀ᶠ i in s.U.f, Mint M i (D i) (f i) ∧ Mint M' i (D i) (f' i) := by
    filter_upwards [wc, d.allowed.valid, d.steps] with i w di si using w.mint di si.2
  have cmp := r.bump f a d.toTender (d.fits a) (mint.mono fun _ => And.left) o
  refine ⟨D, d.toTender, d.fits a, o, f', mint.mono fun _ => And.right, ?_⟩
  have eqr : ∀ᶠ i in s.U.f,
      g i _ ((kick p (f i) (A i)).push (Q.cut i (A i))) =
        (kick p' (f' i) (A i)).push ((deposit g Q).cut i (A i)) := by
    filter_upwards [wc, d.fresh, o.allowed.valid, o.plain, d.steps] with i w disj ai pi si
    exact w.push disj rfl ai pi si.2 _
  have eqt : ∀ᶠ i in s.U.f,
      g i _ (P.cut i (A i ∪ D i)) = P'.cut i (A i ∪ D i) := by
    filter_upwards [wc, o.allowed.valid, o.plain] with i w oi pi using w.plate oi pi
  exact ⟨ble wc o eqr eqt cmp.1, ble wc o eqt eqr cmp.2⟩

theorem Works.deposit_extend {i : I} {K : Kit} (w : Works u v g P P' i K)
    {A} (sub : A ⊆ K.tokens) (plain : A.Plain) (F : Face) (Q : Plate p) :
    g i A ((extendPrice F Q u).cut i A) =
      (extendPrice F (deposit g Q) v).cut i A :=
  w.push crop_disjoint crop_union sub plain waste_steps _

theorem funding {U : UFrame I} {K : I → Kit}
    (wc : ∀ᶠ i in U.f, Works u v g P P' i (K i)) :
    Funded U K u ∧ Funded U K v :=
  ⟨wc.mono fun _ w _ sub st => (w.mint sub st).1, wc.mono fun _ w _ sub st => (w.mint sub st).2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Outskirt
