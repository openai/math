module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment.Crossing
public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment.Gallery
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade.Burst
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Site

/-!
# Carrying WP calculations to arbitrary landings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment

open Wall AG

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]

open Filter Gallery

variable {A : Ordnance S} {f : Fan S} {F : A.Fort f}
  {L : F.bunker.Ledger}

section
omit [Finite σ]

/-- Bushel calculation on a docked fee. -/
def manifest (L : F.bunker.Ledger) {X : A.Rig} {i : F.I}
    (s : X.Dock (F.X i)) (fee : VDivR X.farm.param)
    (ψ : ℝ → ℝ) (j : ℝ) (x : Width S.Panel) :=
  bushel (M := (F.X i).farm) (L.crop i) (s.transplant.fee fee) (F.X i).P.xi ψ j x

variable {X Y : A.Rig}

private lemma manifest_higher (solid : F.Solid) (paid : L.Paid) {i k}
    (s : X.Dock (F.X i)) (b : X.Arrow Y) (c : (F.X i).Arrow (F.X k))
    (r : Y.Dock (F.X k)) (fee ψ j x) :
    manifest L s fee ψ j x =
      manifest L r (b.transplant.fee fee) ψ j x := by
  have eq : c.transplant.fee (s.transplant.fee fee) =
      r.transplant.fee (b.transplant.fee fee) := by
    have sq := solid.dock_uniq (s.post c) (r.pre b)
    rw [s.transplant_post, r.transplant_pre] at sq
    exact congrArg (fun f => f.fee fee) sq
  unfold manifest
  rw [← eq]
  exact (bushel_transplant (f := c.transplant)
    (paid.preserves (F.moves c)) (solid.policy.positive i)
    (solid.policy.transfer (F.moves c)).toOK c.pull_hrz
    ((paid.dim i).trans (paid.dim k).symm) c.pull_xi ..).symm

private lemma land (solid : F.Solid) (Y : A.Rig) :
    ∀ᶠ k in F.bunker.skyfilter, ∃ r : Y.Dock (F.X k), r.transplant.OK := by
  filter_upwards [F.bunker.eventually_below (F.port Y)] with k hk
  obtain ⟨c⟩ := (F.below_iff _ _).mp hk
  refine ⟨(F.dock Y).post c, ?_⟩
  rw [Ordnance.Rig.Dock.transplant_post]
  exact (solid.policy.transfer (F.moves c)).toOK.comp (solid.ok Y)

private lemma manifest_price {m₀ : Brocade S} {c₀} {n} {ν} {i} {G}
    (priced : m₀.Burst A c₀ n ν f (F.X i) (L.crop i) G)
    (s : X.Dock (F.X i)) {U fee} (h : m₀.Prices c₀ n U X fee) {j} (hj : 0 ≤ j)
    (x : Width S.Panel) :
    manifest L s fee id j x = (n:ℕ) * ν.amount U * G x.1 x.2 j := by
  simpa only [manifest, bushel, id_eq, sub_zero] using! priced h s x.1 x.2 j hj id

end

namespace Crossing

variable {P : Pattern S.Panel} {m₀ m : Brocade S} {d : Dial S σ}
  {u : S.Panel → σ → ℝ} {c₀ : m₀.Seal A.D} {c : m.Seal A.D} {n : ℕ+}
  {t : ℝ} {ν : A.D.Trace}

lemma sail (h : Crossing P m₀ m A d u c₀ c n) (solid : F.Solid) (paid : L.Paid)
    (funds : Funds d t F)
    (canopy : ∀ᶠ i in F.bunker.skyfilter,
      Canopy (counter d t (F.X i)) (inlet ∘ u) (highKnob t) S.dim)
    (waxy : ∀ i, (counter d t (F.X i)).Waxy (L.crop i))
    {κ : Type*} [Fintype κ] (num : κ → ℕ) (speed : κ → ℝ)
    (dir : κ → Width S.Panel) (hdir : ∀ i, (dir i).2 = 0)
    (priced : ∀ i, m₀.Burst A c₀ n ν f (F.X i) (L.crop i)
      (fun x z => Ribbon.charge num speed dir m₀.form (x, z))) (i) :
    m.Burst A c n ν f (F.X i) (L.crop i)
      (fun x z => Ribbon.charge num speed dir m.form (x, z)) := by
  intro X U fee hm s x z j hj test
  obtain ⟨Y, b, a, v, ha, hv, knot⟩ := h.cross hm
  have : (@Filter.NeBot F.I F.bunker.skyfilter) := solid.policy.toFiltered.neBot
  obtain ⟨k, can, above, r, ok⟩ := (canopy.and
    ((F.bunker.eventually_below i).and (land solid Y))).exists
  obtain ⟨lift⟩ := (F.below_iff _ _).mp above
  obtain ⟨a', v', ha', hv', knot'⟩ := funds.dock solid h.dial r ok knot
  have dim : (L.crop k).dim = S.dim + S.dim := (paid.dim k).trans (two_mul _)
  let ψ y := test y - test 0
  change manifest L s fee ψ j (x, z) =
    ψ n * ν.amount U * Ribbon.charge num speed dir m.form (x, z) j
  erw [manifest_higher solid paid s b lift r, ← hv, manifest, ← hv', h.form]
  refine knot'.bushel_price h.sound n.2 (aligned d t (F.X k) h.lifts) (xi ..)
    (paid.honest k) (waxy k) dim can m₀.form num speed dir hdir j _ ?_
    ψ (sub_self _) _
  intro y
  rw [ha']
  exact manifest_price (priced k) r ha hj y

end Crossing
end OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment
