module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesBook
public import OAI.NumberTheory.Langlands.LatticeModifications.ScopeScan

/-!
# Reading tight coverage by quantiles

A loose height unit and a varying accuracy scale. Tests may be restricted
to tiers by taking an open set in sky; a clopen subset then belongs to a
single tier (or finite collection of tiers). For a fixed target and width, we
may have to pass to a further ultrafilter to read all these clopen challenges
at once.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SaleBook

open Filter
open scoped ENNReal Ac Topology

universe u v
variable {I : Type u} {U : UFrame I} (S : Sound U)
  {C : I → Ac.{v}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{max u v}]
  [∀ i, Tau (C i)]
  {X Y : ∀ i, C i}
  {sites : I → Type*}
variable {S} (B : SaleBook S X sites)
  {p q : (Σ i, sites i) → ℝ} {a : S.Pic X} {y : ∀ i, Sb (X i)}

open Set

variable (y) (s : Set (Σ i, sites i)) (h : ℝ)

omit [Serre.Available] in
/-- Microscopic shortfall at one sample, through the requested fee in
its individual units. -/
def miss (i : I) (x : sites i) (h : ℝ) :=
  gap (B.item i x h) (y i) / (S.width i * B.mass i x)

/-- Fitting, to infinitesimal loss, a constant-fee region. -/
def Fits : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, ∀ x, ⟨i, x⟩ ∈ s → B.miss y i x h ≤ ε

omit [Serre.Available] in
lemma miss_le {i : I} {x : sites i} {ε : ℝ} :
    B.miss y i x h ≤ ε ↔ gap (B.item i x h) (y i) ≤ ε * (S.width i * B.mass i x) :=
  div_le_iff₀ (mul_pos (S.width_pos i) (B.mass_pos i x))

variable {B y s h}

omit [Serre.Available] in
lemma fits_iff : B.Fits y s h ↔ B.Tight (s.indicator fun _ => h) y := by
  simp only [Fits, miss_le, Tight]
  refine forall_congr' fun ε => forall_congr' fun hε => ?_
  constructor
  · intro g
    filter_upwards [g] with i hi x
    by_cases hx : ⟨i, x⟩ ∈ s
    · simpa [hx] using hi x hx
    · rw [indicator_of_notMem hx, B.item_free _ _ le_rfl]
      exact (gap_nonpos.mpr bot_le).trans
        (mul_pos hε (mul_pos (S.width_pos i) (B.mass_pos i x))).le
  · intro g
    filter_upwards [g] with i hi x hx
    simpa [hx] using hi x

omit [Serre.Available] in
lemma Fits.up (g : B.Fits y s h) {z} (e : ∀ᶠ i in U.f, y i ≤ z i) : B.Fits z s h :=
  fits_iff.mpr ((fits_iff.mp g).up e)

lemma Fits.covers (g : B.Fits y s h) (e : S.Shows y a) :
    B.book.surface.Covers a (U.sees s) (fun _ => h) := (fits_iff.mp g).covers e

lemma covers_iff [U.CI] :
    B.book.surface.Covers a (U.sees s) (fun _ => h) ↔ ∃ y, S.Shows y a ∧ B.Fits y s h := by
  simp only [fits_iff]
  constructor
  · intro e
    exact (covers_sees.mp e).tight (H := max h 0)
      (.of_forall fun x => by by_cases hx : x ∈ s <;> simp [hx])
  · rintro ⟨_, e, t⟩
    exact t.covers e

lemma exists_fit [U.CI] {J : Type*} {s : J → Set (Σ i, sites i)} {h : J → ℝ} {l : Finset J}
    (g : ∀ j ∈ l, B.book.surface.Covers a (U.sees (s j)) (fun _ => h j)) :
    ∃ y, S.Shows y a ∧ ∀ j ∈ l, B.Fits y (s j) (h j) := by
  classical
  induction l using Finset.induction_on with
  | empty =>
    obtain ⟨y, hy⟩ := S.exists_shows a
    exact ⟨y, hy, by simp⟩
  | @insert j l _ ih =>
    simp only [Finset.forall_mem_insert] at g ⊢
    obtain ⟨y, hy, fy⟩ := covers_iff.mp g.1
    obtain ⟨z, hz, fz⟩ := ih g.2
    refine ⟨y ⊔ z, by simpa using hy.sup hz, fy.up (.of_forall fun _ => le_sup_left), ?_⟩
    exact fun k hk => (fz k hk).up (.of_forall fun _ => le_sup_right)

variable (B y) {Q : I → Type*}

/-- Link to microscopic scalar probes. For any tested region, most
accuracies (filter parameter `P`) are enough to distinguish vanishing
shortfall from every appreciable shortfall.

No condition on the target: the raw choice of probe `read` is allowed to
crop it first to the relevant width. -/
structure Listener {P : Type*} (p : Filter P) (r : ScopeScan sites Q)
    (D : Set (U.Sky sites)) (H : ℝ) where
  read (y : ∀ i, Sb (X i)) (u : P) (i : I) : Q i
  test (y : _) {m : _} : m ∈ r.test → ∀ᶠ u in p, ∀ᶠ i in U.f, ⟨i, read y u i⟩ ∈ m
  listens (y : _) (s : _) (hs : U.sees s ⊆ D) (h : _) (hh : h ∈ Icc 0 H)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ u in p, ∃ δ, 0 < δ ∧ ∀ᶠ i in U.f, ∀ x, ⟨i, x⟩ ∈ s →
      (B.miss y i x h ≤ δ → h - ε ≤ r.value i (read y u i) x) ∧
      (h + ε ≤ r.value i (read y u i) x → B.miss y i x h ≤ ε)

namespace Listener

variable {B} {P : Type*} {p : Filter P} {r : ScopeScan sites Q}
  {D : Set (U.Sky sites)} {H : ℝ} (L : B.Listener p r D H)

omit [Serre.Available] in
lemma positive (hs : U.sees s ⊆ D) (hh : h ∈ Icc 0 H) (f : B.Fits y s h) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u in p, ∀ᶠ i in U.f, r.High ⟨i, L.read y u i⟩ s (h-ε) := by
  filter_upwards [L.listens y s hs h hh ε he] with u hu
  obtain ⟨δ, hd, g⟩ := hu
  filter_upwards [g, f δ hd] with i hi e x hx
  exact (hi x hx).1 (e x hx)

omit [Serre.Available] in
lemma negative (hs : U.sees s ⊆ D) (hh : h ∈ Icc 0 H) (f : ¬ B.Fits y s h) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u in p, ∀ᶠ i in U.f, ¬ r.High ⟨i, L.read y u i⟩ s (h+ε) := by
  simp only [Fits, not_forall, exists_prop, ← Ultrafilter.eventually_not, not_le] at f
  obtain ⟨η, heta, f⟩ := f
  filter_upwards [L.listens y s hs h hh _ (lt_min he heta)] with u hu
  obtain ⟨_, _, g⟩ := hu
  filter_upwards [g, f] with i hi e high
  obtain ⟨x, hx, eh⟩ := e
  exact eh.not_ge (((hi x hx).2 ((add_le_add le_rfl (min_le_left ..)).trans
    (high x hx))).trans (min_le_right ..))

include L

lemma canTest [U.CI] [p.NeBot] (a : S.Pic X) :
    r.CanTest B.book.surface a D H := by
  intro pos neg hp hn m hm ε he
  obtain ⟨y, hy, fit⟩ := exists_fit (s := Prod.fst) (h := Prod.snd) (l := pos)
    fun z hz => (hp z hz).2.2
  have pp : ∀ᶠ u in p, ∀ᶠ i in U.f, ∀ z ∈ pos,
      r.High ⟨i, L.read y u i⟩ z.1 (z.2-ε) := by
    simp only [eventually_all_finset]
    intro z hz
    exact L.positive y (hp z hz).1 (hp z hz).2.1 (fit z hz) he
  have nn : ∀ᶠ u in p, ∀ᶠ i in U.f, ∀ z ∈ neg,
      ¬ r.High ⟨i, L.read y u i⟩ z.1 (z.2+ε) := by
    simp only [eventually_all_finset]
    intro z hz
    exact L.negative y (hn z hz).1 (hn z hz).2.1 (fun e => (hn z hz).2.2 (e.covers hy)) he
  obtain ⟨_, hm, pp, nn⟩ := ((L.test y hm).and (pp.and nn)).exists
  filter_upwards [hm, pp, nn] with i h p n
  exact ⟨_, h, p, n⟩

lemma exists_reads [U.CI] [p.NeBot] (a : S.Pic X) (hh : 0 ≤ H) :
    ∃ V, r.Reads B.book.surface a D H V :=
  ScopeScan.exists_reads (L.canTest a) hh

end Listener

omit [Serre.Available] in
lemma miss_osc (H : ℝ) :
    ∃ c, 0 < c ∧ ∀ᶠ i in U.f, ∀ x t, 0 < t →
      B.miss y i x H ≤ B.miss y i x (H-t) + c * t := by
  obtain ⟨c, hc⟩ := B.item_cost (H+1)
  refine ⟨max c 1, one_pos.trans_le (le_max_right ..), ?_⟩
  filter_upwards [hc, B.item_lower (H+1)] with i hi d x t ht
  let : Lowers (Sb (X i)) := {
    lower s := (tau (S.width i * s) _).push
    lower_le _ _ := push_tau_le ..
    lower_nonpos e _ := by rw [tau_nonpos (mul_nonpos_of_nonneg_of_nonpos (S.width_pos i).le e),
      Mor.aid_push]
    lower_sup _ _ _ := Mor.push_sup ..
    lower_add {s v} hs hv _ := by
      rw [add_comm s v, mul_add,
        tau_add (mul_nonneg (S.width_pos i).le hv) (mul_nonneg (S.width_pos i).le hs),
        Mor.seq_push]
    gap_lower_le _ _ _ := Mor.gap_push ..
  }
  have d' h t (hh : h ≤ H+1) (ht : 0 ≤ t) :
      lower t (B.item i x h) = B.item i x (h-t) := d x h t hh ht
  have p := mul_pos (S.width_pos i) (B.mass_pos i x)
  have h : clip (B.item i x (H+1)) (y i) 1 ≤ max c 1 * (S.width i * B.mass i x) := by
    apply (clip_le ..).trans
    apply (gap_anti_right bot_le _).trans
    rw [gap_eq, sup_bot_eq, Sb.rk_bot, sub_zero]
    exact (hi x).trans (mul_le_mul_of_nonneg_right (le_max_left ..) p.le)
  have e := TailLE_of_lower (B.item i x (H+1)) (y i) one_pos
  rw [div_one, d' _ _ le_rfl zero_le_one, add_sub_cancel_right] at e
  unfold miss
  rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ p, mul_right_comm _ t,
    ← d' _ _ (le_add_of_nonneg_right zero_le_one) ht.le]
  rw [mul_comm _ t]
  exact e.mono h t ht

omit [Serre.Available] in
lemma fits_close (g : ∀ b < h, B.Fits y s b) : B.Fits y s h := by
  obtain ⟨c, _, osc⟩ := B.miss_osc y h
  intro ε he
  obtain ⟨t, ht, ht'⟩ := exists_pos_mul_lt (half_pos he) c
  filter_upwards [osc, g _ (sub_lt_self h ht) _ (half_pos he)] with i o f x hx
  apply (o x t ht).trans
  exact (add_le_add (f x hx) ht'.le).trans (add_halves ε).le

omit [Serre.Available] in
lemma fits_free (he : h ≤ 0) : B.Fits y s h := by
  intro ε hε
  refine .of_forall fun i x _ => ?_
  rw [miss_le, B.item_free _ _ he]
  exact (gap_nonpos.mpr bot_le).trans (mul_pos hε (mul_pos (S.width_pos i) (B.mass_pos i x))).le

omit [Serre.Available] in
lemma Listener.fits_iff {P : Type*} {p : Filter P} [p.NeBot] {r : ScopeScan sites Q}
    {D : Set (U.Sky sites)} {H : ℝ} (L : B.Listener p r D H)
    (hs : U.sees s ⊆ D) (hh : h ∈ Icc 0 H) :
    B.Fits y s h ↔ ∀ b < h, ∀ᶠ u in p, ∀ᶠ i in U.f,
      r.High ⟨i, L.read y u i⟩ s b := by
  constructor
  · intro f b hb
    simpa using L.positive y hs hh f (sub_pos.mpr hb)
  · intro g
    apply B.fits_close
    intro b hb
    rcases le_total b 0 with e | e
    · exact B.fits_free y e
    by_contra hf
    obtain ⟨c, cb, ch⟩ := exists_between hb
    obtain ⟨u, e, f⟩ := ((g _ ch).and (L.negative y hs ⟨e, hb.le.trans hh.2⟩ hf
      (sub_pos.mpr cb))).exists
    obtain ⟨_, f, e⟩ := (f.and e).exists
    exact f (by simpa using e)

end OAI.NumberTheory.Langlands.LatticeModifications.SaleBook

