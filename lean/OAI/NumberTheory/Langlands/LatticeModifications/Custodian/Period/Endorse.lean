module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Marking
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Payment
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Listed
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.FareChit

/-! # Insurance from marked plates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period

open Filter PIT Supply
open scoped Ac
open Pillar (Orchard Annual Button)

variable {I : Type} {M : Machine I} {p : Lamps M} {σ : Type}
  {s : Station I} {h : Holders p} {O : Orchard σ}
  {q : Period s h O}

variable {x : Qty} {a : O.Fee} {m : Marking h.gears}

/-- Chipped claim uses only chips bought with marked plates. -/
def Endorsed (s : Station I) (m : Marking h.gears) (x : Qty) (f : Claim M) : Prop :=
  ∀ᶠ i in s.U.f, ∀ n : ℕ, 0 < n → ∀ (A : Tokens) v, portion x f n i A v →
    (Tokens.pay A).width = (n : ℚ)⁻¹ • x →
    ∃ c, m n i A.pay _ c ∧ Bought (g := h.gears i) (holders h i) c v

lemma sync_buy {g : Mirror.Gear} {l : Mirror.Shelf g.c} (P : ∀ X, g.c.Cut X → Prop)
    {X Y : g.N} {u : Spigot X} {v : Spigot Y} (s : Sync Spigot u v) :
    (∃ c, P _ c ∧ Bought (g := g) l c u) → ∃ c, P _ c ∧ Bought (g := g) l c v := by
  cases s; exact id

private lemma choose_ae {l : Filter I} {β : I → Type*} {P : ∀ i, β i → Prop}
    (z : ∀ i, β i) (h : ∀ᶠ i in l, ∃ b, P i b) : ∃ b : ∀ i, β i, ∀ᶠ i in l, P i (b i) := by
  classical
  exact ⟨fun i => if e : ∃ b, P i b then e.choose else z i, h.mono fun i hi => by
    dsimp; rw [dite_eq_left hi]; exact hi.choose_spec⟩

theorem Good.endorse (g : q.Good) (l : O.Live (q.annual.ink x) a)
    (fol : q.Follows m a) {f : Claim M} (e : Endorsed s m x f) :
    q.Insured x a f := by
  obtain ⟨_, t⟩ := g.trusted
  filter_upwards [t, g.ae_room l.valid, fol, q.D.epoch.eventually_iff.mp e]
    with u t r follow e n p α ok width y tags
  have live : O.Live (q.pigment α) ((n : ℝ)⁻¹ • a) := by
    unfold pigment
    rw [width, map_rat_smul, map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ,
      Rat.cast_inv, Rat.cast_natCast]
    exact l.smul g.sound (by positivity)
  have buys : ∀ᶠ i in (q.year u).f,
      ∃ c, m n i α _ c ∧ Bought (g := h.gears i) (holders h i) c (y i) := by
    filter_upwards [tags, e] with i j k
    obtain ⟨A, _, rfl, v, s, pv⟩ := j
    exact sync_buy _ s (k n p A v pv width)
  obtain ⟨E, buys⟩ := choose_ae (fun _ => ⊤) buys

  exact (t.promising ok).authorized_bought (room_small (r α ok) p)
    (follow α ok n p live E (buys.mono fun _ b => b.1))
    (buys.mono fun _ b => b.2)

lemma ok_white {F : Face} {T : Tray} {α : Badges} (sub : α ⊆ T.badges)
    (w : F.White x) {z : ℚ} (p : 0 < z) (width : α.width = z • x) :
    payOK F T α := by
  have mem (b) (m : b ∈ α) : b.col ∈ F := by
    have pos : 0 < α.width b.col := by
      refine Finset.sum_pos' (fun i _ => ?_) ⟨b, m, ?_⟩
      · unfold Badge.width
        split
        · exact i.pos.le
        · exact le_rfl
      simpa [Badge.width] using b.pos
    by_contra out
    rw [width, Pi.smul_apply, w.supports _ out, smul_zero] at pos
    exact (lt_irrefl _ pos).elim
  refine ⟨sub, Finset.image_subset_iff.mpr mem, Finset.Subset.antisymm ?_ ?_⟩
  · exact Finset.image_subset_iff.mpr fun b hb =>
      Finset.mem_image.mpr ⟨_, mem b hb, rfl⟩
  intro j hj
  obtain ⟨k, hk⟩ := w.positive j hj
  have pos : 0 < α.width (j, k) := by rw [width]; exact mul_pos p hk
  by_contra no
  exact pos.ne' (Finset.sum_eq_zero fun b hb => ite_eq_right fun e =>
    no (Finset.mem_image.mpr ⟨_, hb, congrArg Prod.fst e⟩))

lemma Good.mark_step (g : q.Good) (w : s.F.White x) :
    ∀ᶠ i in s.U.f, ∀ n : ℕ, 0 < n → ∀ A : Tokens,
      A ⊆ (s.K i).tokens → A.Steps → A.pay.width = (n : ℚ)⁻¹ • x →
      q.marking a n i A.pay _ (q.panel ((n : ℝ)⁻¹ • a) i A) := by
  filter_upwards [g.printing.kit, g.printing.written] with i k j n p A sub st width
  rw [k] at sub
  exact ⟨ok_white (st.plain.badges (g.printing.valid.tray_names i) sub) w (by positivity) width,
    panel_sync rfl (j.page sub st.plain)⟩

lemma Good.mark_page [PrintingKit] (g : q.Good) {A} (pg : PlainPage s A) :
    ∀ᶠ i in s.U.f, q.marking a 1 i (A i).pay _ (q.panel a i (A i)) := by
  filter_upwards [g.printing.kit, g.printing.written, (PrintingKit.claims g.printing).page pg,
    pg.valid, pg.plain] with i k j r sub p
  rw [k] at sub
  refine ⟨r.1, ?_⟩
  rw [Nat.cast_one, inv_one, one_smul]
  exact panel_sync rfl (j.page sub p)

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period
