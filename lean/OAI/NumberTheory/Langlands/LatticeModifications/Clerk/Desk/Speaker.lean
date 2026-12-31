module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Desk.Listens.Bill
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.Samples
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Wires

/-!
# Speaker cost

`Writes` is the year display of a yearbook charge on a client with a
battery. The annual cost of such displays tends to the corresponding
bill penalty times share. Pin displays contain literal deep ranges.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open Filter PIT Supply Custodian
open scoped Topology Ac

variable {I : Type} {M : Machine I} {p : Lamps M}

namespace Desk

variable {U : UFrame I} {h : Holders p} {S : Type*} {d : Desk U h S}
  {x : Client M} {m : ℝ} {a b : S → ℝ}


private theorem shown_gap {B : Bench} {q : Lamp B} {r : Holder q}
    (v : r.Valid) {X : B.N} {A C : r.c.Cut X} (l : r.sal A) (n : r.sal C) :
    q.factor * gap (r.showCut A) (r.showCut C) = gap A C / r.width := by
  rw [gap, mul_sub, ← v.inf l n]
  change _ * (len _).sb _ - _ * (len _).sb _ = _
  rw [v.length l, v.length (r.shelf.inf l n), ← sub_div]
  rfl

/-- A salably displayed charge seen with the speaker battery. -/
def Writes (d : Desk U h S) (x : Client M) (a : S → ℝ) (A : x.Cuts p) : Prop :=
  ∃ P : Receipt h x.A, d.Z.Charges d.ep x.A a P ∧ h.Shows U (h.wr P x.E) A

def fromKey (d : Desk U h S) (x : Client M) (k : ℝ) : x.Cuts p :=
  fun i => ((d.key k i).app _).range

variable {A C : x.Cuts p}

lemma Writes.small (w : d.Writes x a A) : SmallFee a :=
  w.choose_spec.1.small

lemma Writes.inf (u : d.Writes x a A) (v : d.Writes x b C) :
    d.Writes x (a ⊔ b) (A ⊓ C) := by
  obtain ⟨P,z,f⟩ := u
  obtain ⟨Q,s,g⟩ := v
  refine ⟨_,z.inf s,?_⟩
  have k : h.wr (P ⊓ Q) x.E = h.wr P x.E ⊓ h.wr Q x.E :=
    funext fun i => Palet.wr_inf ..
  rw [k]; exact f.inf g

namespace Listens

open Epic.Crate

variable (z : d.Listens x m)
include z

lemma writes_top : d.Writes x 0 ⊤ := by
  have k : h.wr (⊤ : Receipt h x.A) x.E = ⊤ := funext fun i => Palet.wr_top ..
  exact ⟨⊤,z.uses.top,k.symm ▸ Holders.shows_top z.valid⟩

lemma writes (ha : SmallFee a) : d.Writes x a (d.wordCut x a) :=
  ⟨_,z.uses.panel ha,(Holders.frames z.valid (Booklet.panel_sal ..)).wr ..⟩

lemma writes_pull (u : d.Writes x a A) {k : ℝ} (hk : 0 ≤ k) :
    d.Writes x (eraseFee a k) (fun i => ((d.key k i).app _).pull (A i)) := by
  obtain ⟨P,f,g⟩ := u
  refine ⟨_,f.pull z.uses hk,?_⟩
  rw [← Holders.pull_wr]
  exact g.pull _

private theorem shows_line (k : ℝ) :
    h.Shows U (h.wr (h.line (k/d.W) x.target) x.E) (d.fromKey x k) := by
  have ht : h.wr (⊤ : Receipt h x.A) x.E = ⊤ := funext fun i => Palet.wr_top ..
  have ee : h.line (k/d.W) x.target = h.push (k/d.W) ⊤ := by
    funext i
    simp only [Holders.line,Holders.push, Pi.top_apply, Mor.push_top, TauDepth.tau_range]
  rw [ee, ← Holders.push_wr, ht]
  have ee' : d.fromKey x k = fun i => ((d.key k i).app _).push ⊤ :=
    funext fun i => (Mor.push_top _).symm
  rw [ee']
  exact (Holders.shows_top z.valid).push _

lemma writes_key {k : ℝ} (hk : 0 ≤ k) :
    d.Writes x (fun _ => k) (d.fromKey x k) :=
  ⟨_,z.uses.line hk,z.shows_line k⟩

lemma below_key {k : ℝ} (hk : ∀ i, a i ≤ k) :
    ∀ᶠ i in U.f, d.fromKey x k i ≤ d.wordCut x a i := by
  have hline : ∀ᶠ i in U.f, h.line (k/d.W) x.target i ≤ (d.Z.panel d.ep a).on x.A i := by
    refine d.ep.eventually_iff.mpr ?_
    filter_upwards [z.uses.read,d.ep.fixed,z.uses.amount k] with t hr hf hw
    filter_upwards [hw,d.Z.pin_sync hr hf
      (a := fun _ => a) (w := a) (.of_forall fun _ => rfl)] with i h1 h2
    rw [Holders.line, h1]
    have forward : ∀ {X Y : M.N i} {P : (h i).c.Cut X} {Q : (h i).c.Cut Y} (a : ℝ),
        Sync (h i).c.Cut P Q → Depths.D a _ ≤ Q → Depths.D a _ ≤ P := by
      intro _ _ _ _ _ h; cases h; exact id
    exact forward _ h2 ((d.reg x t).sticker_thick (holders h) hk i)
  have hk' : h.Shows U (h.wr ((d.Z.panel d.ep a).on x.A) x.E) (d.wordCut x a) :=
    (Holders.frames z.valid (Booklet.panel_sal ..)).wr ..
  filter_upwards [hline, z.shows_line k, hk'] with i h1 h2 h3
  rw [← h2.2.2, ← h3.2.2, ← inf_eq_left, ← h2.1.inf h2.2.1 h3.2.1]
  congr 1
  exact inf_eq_left.mpr (Palet.wr_mono _ h1)

/-- With speaker battery, lamp cost tends to bill penalty times share. -/
lemma display_gap (u : d.Writes x a A) (v : d.Writes x b C) :
    Tendsto (fun i => (p i).factor * gap (A i) (C i)) U.f
      (𝓝 (m * (d.bill x (a ⊔ b) - d.bill x a))) := by
  obtain ⟨P,g,f⟩ := u
  obtain ⟨Q,l,k⟩ := v
  have g1 : Tendsto (fun i => gap (P i) (Q i) / (d.coin x).unit i)
      U.f (𝓝 (d.bill x (a ⊔ b) - d.bill x a)) := by
    rw [← zero_add (_ - _)]
    refine ((g.gap l z.uses).add
      ((z.cost_tendsto (g.small.sup l.small)).sub (z.cost_tendsto g.small))).congr ?_
    intro; exact sub_add_cancel _ _
  refine (z.income.mul g1).congr' ?_
  filter_upwards [f,k,(d.coin x).pos] with i fi ki pos
  rw [← fi.2.2, ← ki.2.2, shown_gap fi.1 fi.2.1 ki.2.1]
  have e : gap (h.wr P x.E i) (h.wr Q x.E i) =
      gap (P i) (Q i) * (M.bench i).rank (x.E i) := by
    rw [← fi.1.rank]
    exact Epic.gap_wr (g := h.gears i) ..
  rw [e, share]
  field_simp

lemma display_cost (u : d.Writes x a A) :
    Tendsto (fun i => (p i).factor * gap ⊤ (A i)) U.f (𝓝 (m * d.bill x a)) := by
  have ht := z.display_gap z.writes_top u
  rw [sup_eq_right.mpr u.small.nonneg, z.bill_zero, sub_zero] at ht
  exact ht

lemma linear {k : ℝ} (hk : 0 ≤ k) :
    Tendsto (fun i => (p i).factor * gap ⊤ (d.fromKey x k i)) U.f
      (𝓝 (k * (m * d.bill x 1))) := by
  rw [mul_left_comm, ← z.bill_const hk]
  exact z.display_cost (z.writes_key hk)

end Listens
end Desk
end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
