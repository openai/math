module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Gain
public import OAI.NumberTheory.Langlands.SemiRotor
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Gap
import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Star

/-!
# Through a parameter cut

Upper prices via support, lower prices via powered Hall tests.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hum
open Filter Mirror
open scoped Ac ENNReal


private theorem plug_leads {g : Gear} {X Y Z W : g.N} {A : g.c.Cut X}
    {B : g.c.Cut Y} {C : g.c.Cut Z} {x : Spigot Y}
    {f : Mor (X ⊗ₒ Y) Z} (d : g.c.Dives W (g.c.wr B W) x)
    (h : g.c.Leads (g.g.rect A B) f C) :
    g.c.Leads (g.c.wr A _) (Palet.plug x.val f) (g.c.wr C _) := by
  obtain ⟨_, _, e, le⟩ := d.witness
  change g.c.Leads _ _ _ at le
  have j := (le.seq (g.c.assoc_wr_wr ..).leads).seq (g.c.wl_wr B e.inv_isIso).leads
  simp [Mor.seq_assoc, ← wl_seq] at j
  exact (Gadget.leads_rect (g.c.moves_aid A).leads j).seq
    ((g.g.assoc_wr ..).inv.leads.seq (h.wr _))


variable {I : Type} {g : I → Gear} {U : UFrame I}
  {X Y Z : Wire g}

abbrev one (g : I → Gear) : Wire g := fun i => tUnit (g i).N

lemma light_one : Light (one g) := fun i => (g i).g.unit_rank

abbrev Tap (Y : Wire g) := ∀ i, Spigot (Y i)


def cash (U : UFrame I) (m : I → ℝ) (x : Tap Y) (a : Cut X) (f : Pair X Y Z) (c : Cut Z) :=
  gain U m fun i => (g i).c.fee (x i) (a i) (f i) (c i)

def Wins (U : UFrame I) (s : Cut Y) (x : Tap Y) : Prop :=
  ∀ᶠ i in U.f, (g i).g.Star _ (carry s (one g) i) (x i)

lemma exists_winner [SemiRotorKit.{0,0}] (h : ∀ᶠ i in U.f, (g i).On) (s : Cut Y) :
    ∃ x, Wins U s x := by
  unfold Wins
  have hh (i) : ∃ x, (g i).On → (g i).g.Star _ (carry s (one g) i) x := by
    by_cases on : (g i).On
    · exact (on.toReady.exists_star (on.floats (light_one i)) _).imp fun _ p _ => p
    · exact ⟨⟨one g i, 0⟩, fun h => (on h).elim⟩
  choose x hx using hh
  exact ⟨x, h.mono hx⟩

variable {s : Cut Y} {x : Tap Y} {m : I → ℝ} {f : Pair X Y Z}
  {a : Cut X} {c : Cut Z}

lemma Wins.rank (h : Wins U s x) : ∀ᶠ i in U.f, (g i).c.rank (x i).carrier = 1 :=
  h.mono fun _ hx => hx.rank




lemma Wins.upper (h : Wins U s x) {p r}
    (hp : edge U m a p = 0) (hr : edge U m r c = 0) (hl : Lead U f p s r) :
    cash U m x a f c = 0 := by
  apply nonpos_iff_eq_zero.mp
  rw [← add_zero (0 : ℝ≥0∞)]
  refine le_trans (b := edge U m a p + edge U m r c) ?_ (by rw [hp, hr])
  refine le_trans ?_ (gain_add_le m)
  refine gain_mono _ ?_
  filter_upwards [h, hl] with i hi le
  have hit := plug_leads hi.toDives le
  rw [Palet.fee, Palet.cost_gap]
  exact (gap_triangle _ _ _).trans (add_le_add
    (((g i).c.gap_map _ _ _).trans_eq (by rw [Palet.gap_wr, hi.rank, mul_one]))
    ((gap_mono_left hit _).trans_eq (by rw [Palet.gap_wr, hi.rank, mul_one])))


lemma Wins.lower (h : Wins U s x) (pos : ∀ᶠ i in U.f, 0 < m i)
    {w : ℝ≥0∞}
    (pay : ∀ (D : Wire g), Light D → ∀ p r,
      Lead U (power f D (one g)) p (carry s (one g)) r →
        w ≤ edge U m (carry a D) p + edge U m r (carry c (pair D (one g)))) :
    w ≤ cash U m x a f c := by
  refine ENNReal.le_of_forall_pos_le_add fun ε he _ => ?_
  have step (i : I) : ∃ D p r, (g i).c.rank D = 1 ∧
      ((g i).g.Star _ (carry s (one g) i) (x i) → 0 < m i →
        (g i).c.Leads ((g i).g.rect p (carry s (one g) i)) (Palet.swim (f i) D _) r ∧
        gap ((g i).c.wr (a i) D) p + gap r ((g i).c.wr (c i) (D ⊗ₒ one g i)) ≤
          (g i).c.fee (x i) (a i) (f i) (c i) + ε * m i) := by
    by_cases hh : (g i).g.Star _ (carry s (one g) i) (x i) ∧ 0 < m i
    · obtain ⟨D, p, r, hd, hp, hr, hl, low⟩ := hh.1.hall (a i) (f i) (c i)
        (mul_pos (NNReal.coe_pos.mpr he) hh.2)
      refine ⟨D, p, r, hd, fun _ _ => ⟨hl, ?_⟩⟩
      rwa [Palet.gap_def, Palet.gap_def, inf_eq_right.mpr hp, inf_eq_right.mpr hr,
        Palet.size_wr, Palet.size_wr, (g i).c.isRank.tensor, hd,
        show (g i).c.rank (one g i) = 1 from light_one i, mul_one, mul_one, mul_one]
    · exact ⟨_, ⊥, ⊥, light_one i, fun h p => (hh ⟨h,p⟩).elim⟩
  choose D p r hd low using step
  refine (pay D hd p r ((h.and pos).mono fun i hh => (low i hh.1 hh.2).1)).trans ?_
  rw [edge, edge, ← gain_add _ (.of_forall (fun _ => gap_nonneg ..))
    (.of_forall (fun _ => gap_nonneg ..))]
  rw [← ENNReal.ofReal_coe_nnreal, ← gain_const_mul_meter pos]
  exact le_trans (gain_mono _ ((h.and pos).mono fun i hh => (low i hh.1 hh.2).2))
    (gain_add_le _)

end OAI.NumberTheory.Langlands.LatticeModifications.Hum
