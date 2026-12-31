module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Tag
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Wallet.Prorate
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.TwineBeats
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Incidence
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono

/-!
# Paying a twist

In each episode, freeze a chipped decomposition via `Tag` and
compose earnings via `Prorate`. Episode earnings need not be from
an authorized sale for the whole twist; earnings for chips suffice.

For raises, the new button can vary from episode to episode.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period

open Filter PIT Supply
open scoped Ac
open Pillar (Orchard Annual Button)

variable {I : Type} {M : Machine I} {p : Lamps M} {σ : Type}
  {s : Station I} {h : Holders p} {O : Orchard σ}
  {q : Period s h O}

lemma Good.ae_room (g : q.Good) {a : O.Fee} (v : O.Valid a) :
    ∀ᶠ t in s.U.f, ∀ β, q.ok t β → (q.wallet t β).crate.Room a := by
  obtain ⟨r, _, b⟩ := g.sound.bounded v.mem
  filter_upwards [g.imprint.deep (max r 0) (le_max_right ..)] with t h β e
  exact ⟨v.nonneg g.debit, _, h _ e, fun x => (b x).trans (le_max_left ..)⟩

lemma Bank.play (g : q.Bank) :
    ∀ᶠ t in s.U.f, Wallet.Playground (q.year t) q.b (q.ok t) (q.lag t) := by
  filter_upwards [q.D.epoch.eventually_iff.mp g.binding, g.printing.valid.tray_frozen]
    with t h f
  constructor
  · intro A B C e a b
    rw [← e.eq]
    refine ⟨Finset.union_subset a.subset b.subset, ?_, ?_⟩
    · rw [Badges.face, Finset.image_union]; exact Finset.union_subset a.face b.face
    · rw [Badges.slots, Finset.image_union]
      exact (congrArg₂ (·∪·) a.slots b.slots).trans (Finset.union_idempotent _)

  · intro A B A' B' _ _ _ _ a b l y m
    obtain ⟨x, k, hx⟩ := l y (b m)
    exact ⟨x, a k, hx⟩
  · intro A a
    filter_upwards [h, f] with i v e
    refine ⟨_, ?_, v⟩
    rw [← Tray.badges_eraseZoom, e, Tray.badges_eraseZoom]
    exact a.subset

variable {w : Qty} {a c : O.Fee} {m : Claim M} {B : I → Tokens} {x : Button M B}

private lemma sub_ok {t : I} {α β} (ok : q.ok t α) (sub : β ⊆ α)
    (white : s.F.White w) {z : ℚ} (pos : 0 < z) (e : Badges.width β = z • w) :
    q.ok t β := by
  refine ⟨sub.trans ok.subset, (Finset.image_subset_image sub).trans ok.face, ?_⟩
  refine Finset.Subset.antisymm ?_ ?_
  · rw [← ok.slots]
    exact Finset.image_subset_image sub
  · intro r h
    obtain ⟨k, hk⟩ := white.positive r h
    have p : 0 < Badges.width β (r, k) := by rw [e]; exact mul_pos pos hk
    by_contra bad
    apply p.ne'
    refine Finset.sum_eq_zero fun b hb => ite_eq_right fun eq => bad ?_
    exact Finset.mem_image.mpr ⟨_, hb, congrArg Prod.fst eq⟩
def beats (q : Period s h O) : Wallet.Better h.gears :=
  fun i _ x y => (q.annual.G i).Beats x y
variable [PrintingKit] [EpisodeKit] [RaiseKit]

variable {z : σ → ℝ}

omit [EpisodeKit] [RaiseKit] in
lemma Bank.writ (g : q.Bank) (page : PlainPage s B)
    (claim : Lodged s w m B x) (white : s.F.White w) (insured : q.Insured w a m)
    : q.Writ (q.annual.ink w) a x := by
  filter_upwards [g.twist page claim white, insured] with t h fee
  obtain ⟨ok, sync, n, tw⟩ := h
  refine ⟨_, sync, Wallet.prorate tw ?_⟩
  · intro α sub v used
    have pos : 0 < n := by obtain ⟨_, k⟩ := tw.exists; exact k.pos
    have width : Badges.width α = (n : ℚ)⁻¹ • w := by
      obtain ⟨_, k⟩ := used.exists; exact tags_width k
    have el := sub_ok ok sub white (by positivity) width
    refine ⟨el, ?_, fee n pos α el width v used⟩

    change q.paint (s.here (Badges.width α)) = _ • q.paint (s.here w)
    rw [width, map_smul, ← Rat.cast_smul_eq_qsmul ℝ, map_smul, Rat.cast_inv, Rat.cast_natCast]

omit [PrintingKit] [EpisodeKit] [RaiseKit] in
lemma room_small {t : I} {β : Badges}
    (r : (q.wallet t β).crate.Room a) {n : ℕ} (pos : 0 < n) :
    (q.wallet t β).crate.Room ((n : ℝ)⁻¹ • a) := by
  obtain ⟨nn, k, d, w⟩ := r
  refine ⟨fun x => mul_nonneg (by positivity) (nn x), k, d, fun x => ?_⟩
  have u : (1 : ℝ) ≤ n := by exact_mod_cast pos
  exact (mul_le_of_le_one_left (nn x) (inv_le_one_of_one_le₀ u)).trans (w x)

section Patch

omit [PrintingKit] [EpisodeKit] [RaiseKit] in
lemma paste {U : UFrame I} {E : U.Epoch} {T : I → Type*}
    {P : I → (∀ i, T i) → Prop}
    (congr : ∀ i x y, P i x → (∀ᶠ j in (E.inn i).f, y j = x j) → P i y)
    (fixed : E.Frozen P) (h : ∀ᶠ i in U.f, ∃ x, P i x) :
    ∃ y, ∀ᶠ i in U.f, P i y := by
  classical
  have : Nonempty (∀ i, T i) := by obtain ⟨_, x, _⟩ := h.exists; exact ⟨x⟩
  refine ⟨fun i => Classical.epsilon (P i) i, ?_⟩
  filter_upwards [fixed, h] with i fix hi
  refine congr i _ _ (Classical.epsilon_spec hi) ?_
  filter_upwards [fix] with j e
  rw [e]

omit [PrintingKit] [EpisodeKit] [RaiseKit] in
lemma ok_sync {F : Face} {T T' : Tray} (s : T.Sync T') {α}
    (p : payOK F T α) : payOK F T' α :=
  ⟨p.subset.trans (le_of_eq s.badges), p.face, p.slots⟩

def Raised (q : Period s h O) (x : Button M B) (z : σ → ℝ) (c : O.Fee)
    (t : I) (y₀ : Button M B) : Prop :=
  let β := (B t).pay
  (∀ᶠ i in (q.year t).f, (q.annual.G i).Beats (x i) (y₀ i)) ∧
  ∃ y : Move (q.b.v β),
    (∀ᶠ i in (q.year t).f, Sync (Spigot (N := M.N i)) (y₀ i) (y i)) ∧
    (q.wallet t).Spell O (holders h) q.pigment (q.ok t) z c β y

omit [EpisodeKit] [RaiseKit] in
lemma Bank.raised_frozen (g : q.Bank) (page : PlainPage s B) :
    q.D.epoch.Frozen (q.Raised x z c) := by
  filter_upwards [q.D.epoch.fixed, g.printing.valid.sync,
    (PrintingKit.claims g.printing).page page] with t e sy pg
  filter_upwards [e, sy, pg.2.paid] with i f s b
  funext y₀
  change q.year i = q.year t at f
  unfold Raised wallet
  have eq : q.ok i = q.ok t := funext fun _ => propext ⟨ok_sync s.symm, ok_sync s⟩
  rw [b, f, eq]

end Patch

omit [PrintingKit] [EpisodeKit] [RaiseKit] in
lemma income_of_hero
    (h : ∀ᶠ t in s.U.f, let β := (B t).pay
      ∃ y : Move (q.b.v β),
        (∀ᶠ i in (q.year t).f, Sync (Spigot (N := M.N i)) (x i) (y i)) ∧
        (q.wallet t).Hero O q.pigment (q.ok t) (q.lag t) β a y) :
    q.Income B a x := by
  filter_upwards [h] with t r
  obtain ⟨y, s, u⟩ := r
  refine ⟨y, s.and u.rank, ?_⟩
  intro α γ b g m l
  have p := u.profit b g m l
  intro _ c v _ E f
  exact ⟨fun h _ => p.carry v h f, fun _ pos h _ => p.mono v pos h f⟩

omit [PrintingKit] [EpisodeKit] [RaiseKit] in
private lemma beat_sync {i : I} {X Y : M.N i}
    {u v : Spigot X} {u' v' : Spigot Y}
    (e : Sync Spigot u u') (f : Sync Spigot v v')
    (r : (q.annual.G i).Beats u' v') : (q.annual.G i).Beats u v := by
  cases e
  rw [f.eq]
  exact r

omit [EpisodeKit] in
lemma Bank.raise (g : q.Bank) (page : PlainPage s B)
    (writ : q.Writ z a x) (lc : O.Live z c) (e : a ≤ c) :
    ∃ y, q.annual.Beats x y ∧ q.Writ z c y := by
  have stable : Wallet.Stable q.beats := by
    intro i _ _ _ f x y x' y' hx hy
    exact Palet.Beats.twine f hx hy
  obtain ⟨_, tr⟩ := g.trusted
  have one : ∀ᶠ t in s.U.f, ∃ v, q.Raised x z c t v := by
    filter_upwards [writ, tr, g.toGood.ae_room lc.valid, q.D.epoch.eventually_iff.mp g.sleeve]
      with t r trust room sleeve
    obtain ⟨_, sy, n, pos, r⟩ := r
    have le : (n : ℝ)⁻¹ • a ≤ (n : ℝ)⁻¹ • c :=
      fun s => mul_le_mul_of_nonneg_left (e s) (by positivity)
    obtain ⟨y, b, u⟩ := r.raise trust stable
      (sleeve.mono fun i hi _ _ _ h => hi.beats _ h) le (fun _ ok => room_small (room _ ok) pos)
    let z : Button M B := fun i => redirect _ (y i)
    have sy' : ∀ᶠ i in (q.year t).f, Sync (Spigot (N := M.N i)) (z i) (y i) :=
      sy.mono fun _ s => (redirect_sync s.src.symm _).symm
    refine ⟨z, ?_, y, sy', n, pos, u⟩
    filter_upwards [sy, sy', b] with i s s' h
    exact beat_sync s s' h
  obtain ⟨y, hy⟩ := paste (P := q.Raised x z c) (by
    rintro t _ _ ⟨b, y, s, u⟩ e
    refine ⟨?_, y, ?_, u⟩
    · filter_upwards [e, b] with i f g
      rwa [f]
    · filter_upwards [e, s] with i f g
      rwa [f]) (g.raised_frozen page) one
  exact ⟨y, q.D.epoch.eventually_iff.mpr (hy.mono fun _ h => h.1),
      hy.mono fun _ h => h.2⟩

omit [PrintingKit] [RaiseKit] in
lemma Bank.income (g : q.Bank) (l : O.Live z a) (r : q.Writ z a x) : q.Income B a x := by
  obtain ⟨_, tr⟩ := g.trusted
  apply income_of_hero
  filter_upwards [r, tr, g.play] with t r trust play
  obtain ⟨y, s, h⟩ := r
  exact ⟨y, s, h.hero trust play l⟩

lemma Bank.license [PeriodKit] (g : q.Bank) (page : PlainPage s B) (live : O.Live z a)
    (r : q.Writ z a x) : q.annual.License x O.native 0 z a := by
  have k := PeriodKit.sound g.toGood
  obtain ⟨earns, det⟩ := k.repaid page live.valid (g.income live r)
  refine ⟨earns, det, fun _ lc e => ?_⟩
  obtain ⟨y, b, j⟩ := g.raise page r lc e
  exact ⟨y, b, k.repaid page lc.valid (g.income lc j)⟩

theorem writKit [PeriodKit] : WritKit where
  license := Bank.license
  raise g p _ := g.raise p

lemma Bank.paid [PeriodKit] (g : q.Bank) (page : PlainPage s B)
    (claim : Lodged s w m B x) (white : s.F.White w) (insured : q.Insured w a m)
    (live : O.Live (q.annual.ink w) a) :
    q.annual.License x O.native 0 (q.annual.ink w) a :=
  g.license page live (g.writ page claim white insured)

omit [PrintingKit] [EpisodeKit] [RaiseKit] in
lemma bought_sync {g : Mirror.Gear} {L : Mirror.Shelf g.c} {X Y : g.N}
    {u : Spigot X} {v : Spigot Y} {a : g.c.Cut X} {b : g.c.Cut Y}
    (s : Sync Spigot u v) (t : Sync g.c.Cut a b)
    (h : Bought (g := g) L a u) :
    Bought (g := g) L b v := by
  cases s
  exact t.eq ▸ h

omit [PrintingKit] [EpisodeKit] [RaiseKit] in
lemma panel_sync {i : I} {A : Tokens} {β : Badges} (pay : A.pay = β)
    (e : M.V i A = (q.b i).v β) :
    Sync (h i).c.Cut (q.panel a i A)
      (q.booklet.sticker (q.year i) β a i) := by
  subst β
  exact reseat_sync (g := h.gears i) e.symm _

omit [PrintingKit] [EpisodeKit] [RaiseKit] in
lemma Good.insured (g : q.Good) (v : O.Valid a) :
    q.Insured w a (q.receipt a) := by
  obtain ⟨_, tr⟩ := g.trusted
  filter_upwards [tr, g.imprint.alignment, g.ae_room v, q.D.epoch.fixed]
    with t h k r f n p β ok _ y used
  have rn := room_small (r β ok) p
  refine (h.promising ok).authorized_bought rn (Register.Printable.full (k β ok).2.1 rn) ?_
  filter_upwards [used, f] with i used fix
  obtain ⟨A, _, pay, z, s, _, _, buy⟩ := used
  refine bought_sync s ?_ buy
  have hh := panel_sync (q := q) (a := (n : ℝ)⁻¹ • a) pay s.src
  change q.year i = q.year t at fix
  rw [fix] at hh
  exact hh

theorem Bank.bonded [PeriodKit] (g : q.Bank) : q.Bonded where
  insured _ v _ := g.toGood.insured v
  paid w l p i x := g.paid p x w i l

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period
