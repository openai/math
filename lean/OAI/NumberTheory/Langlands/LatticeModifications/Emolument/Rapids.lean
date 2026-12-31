module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Ripple

/-!
# Transfer envelopes from surface coverage

At a single station (possibly an inner epoch), through a finite window of
height Ω above the fee. We match each offer, pushed up into an arbitrarily
wide window, with a sale item in the capsule book. Sparse arrays of offers
are exactly writable (in their tier). Hence:

* having an approximation by arrays guarantees a finite rank bound in the
  picture;
* coverage in the micro-gap sense ⇔ coverage in the Sky (paying all
  arrays gives pointwise bearing because the neighbors in the Sky
  correspond to sets of poses).

Now if Sky coverage on Home implies coverage with only one side anchored
(or their union), we get actual offer-envelope transfer as well.
This is `Current.ripple`. It does not *itself* supply the Sky argument,
nor existence of Home envelopes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open CategoryTheory.Langlands

open PressureRoots Filter
open scoped Ac

namespace Offers
open Set

variable {I : Type} {U : UFrame I} {m : Micro U} {S : Sound U}
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Tau (C i)] [∀ i, Measured (C i)]
    {X Y : ∀ i, C i} (p : Offers m (fun i => Sb (X i)))

def domain : Set (U.Sky p.Pose) :=
  ⋃ n, U.sees {z | z.2 ∈ p.band n z.1}

/-- Compare narrow offers with wide sale items. Need not compare across
epochs or choices of yaw. -/
structure Mirrors (j : ∀ i, Mor (X i) (Y i)) (B : SaleBook S Y p.Pose)
    (h : (Σ i, p.Pose i) → ℝ) : Prop where
  monic i : (j i).Monic
  scale i : S.scale i = m.unit i
  load i x : B.load i x = m.mass i / m.unit i
  matchItems : ∀ᶠ i in U.f, ∀ x, (j i).push (p.offer i x) = B.item i x (h ⟨i,x⟩)
  bound : ∃ H, ∀ᶠ i in U.f, ∀ x, h ⟨i,x⟩ ≤ H

def embed (j : ∀ i, Mor (X i) (Y i)) (x : ∀ i, Sb (X i)) :=
  fun i => (j i).push (x i)

namespace Mirrors

open Combinatorics.Langlands

variable {p} {j : ∀ i, Mor (X i) (Y i)} {B : SaleBook S Y p.Pose} {h}
    (w : p.Mirrors j B h)

include w

lemma gap (x y) (i) : gap (embed j x i) (embed j y i) = gap (x i) (y i) := by
  rw [embed, embed, Mor.gap_gc, (w.monic i).pull_push]

lemma writes (s) :
    B.Writes s ↔ ∃ K, ∀ᶠ i in U.f, ∃ l : Finset (p.Pose i),
      (∀ x, (⟨i,x⟩ ∈ s ↔ x ∈ l)) ∧ l.card * m.mass i ≤ K * m.unit i := by
  classical
  simp only [SaleBook.Writes, w.load, Finset.sum_const, nsmul_eq_mul,
    ← mul_div_assoc, div_le_iff₀ (m.unit_pos _)]
  refine exists_congr fun K => ?_
  constructor <;> intro g <;> filter_upwards [g] with i hi <;> obtain ⟨l, hl, hl'⟩ := hi
  · refine ⟨l.filter (fun x => ⟨i,x⟩ ∈ s), fun x => ?_, le_trans ?_ hl'⟩
    · rw [Finset.mem_filter, iff_and_self]
      exact hl x
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le ..) (m.mass_pos _).le
  · exact ⟨l, fun x => (hl x).mp, hl'⟩

lemma sum (s : p.Array) :
    ∀ᶠ i in U.f, embed j (p.join s) i =
      (s i).sup fun x => B.item i x (h ⟨i,x⟩) := by
  filter_upwards [w.matchItems] with i hi
  exact eq_of_forall_ge_iff fun _ => by
    rw [embed, join, Mor.push_le_iff, Finset.sup_le_iff, Finset.sup_le_iff]
    simp only [← hi, Mor.push_le_iff]

variable [Serre.Available.{0}] {g : U.Sky p.Pose → ℝ}
    (lim : ∀ x ∈ p.domain, Tendsto h x.f (nhds (g x)))

lemma below (x y) :
    S.sub (embed j x) ≤ S.sub (embed j y) ↔ m.Below x y := by
  simp only [S.sub_le_iff, w.gap, w.scale, Micro.Below]

include lim

lemma file {s} (hs : p.Sparse s) :
    ∃ q, B.book.Files q ∧ OrderSheet.Within p.domain g q ∧
      ∀ᶠ i in U.f, embed j (p.join s) i = B.basket q i := by
  obtain ⟨n, K, hK⟩ := hs
  let t := {z : Σ i, p.Pose i | z.2 ∈ s z.1}
  let q := t.indicator h
  have sub (z) (hz : 0 < q z) : z ∈ t :=
    by_contra fun e => hz.ne' (indicator_of_notMem e _)
  refine ⟨q, ⟨?_,?_⟩, ?_, ?_⟩
  · obtain ⟨H, hH⟩ := w.bound
    refine ⟨max H 0, UFrame.eventually_sites.mpr ?_⟩
    filter_upwards [hH] with i hi x
    by_cases hz : ⟨i,x⟩ ∈ t <;> simp [q, hz, hi]
  · have hw : B.Writes t := (w.writes _).mpr
      ⟨K, hK.mono fun _ hi => ⟨_, fun _ => Iff.rfl, hi.2⟩⟩
    exact hw.subset_ae (.of_forall fun _ _ => sub _)
  · intro x c hc hxc
    change ∀ᶠ z in x.f, c ≤ q z at hxc
    have hx : x ∈ p.domain := by
      apply mem_iUnion.mpr
      refine ⟨n, ?_⟩
      have ht : ∀ᶠ z in x.f, z ∈ t → z.2 ∈ p.band n z.1 :=
        x.le_sites (UFrame.eventually_sites.mpr (hK.mono fun _ hi => hi.1))
      exact (ht.and hxc).mono fun z hz => hz.1 (sub z (hc.trans_le hz.2))
    refine ⟨hx, ge_of_tendsto (lim x hx) ?_⟩
    filter_upwards [hxc] with z hz
    exact hz.trans_eq (indicator_of_mem (sub z (hc.trans_le hz)) _)
  · filter_upwards [w.sum s] with i hi
    rw [hi, B.basket_eq q (s i) (fun x => sub ⟨i,x⟩)]
    refine Finset.sup_congr rfl fun x hx => ?_
    rw [show q ⟨i,x⟩ = _ from indicator_of_mem (show ⟨i,x⟩ ∈ t from hx) h]

variable {y : ∀ i, Sb (X i)} {a : S.Pic Y}

lemma capture (app : p.Approaches y) : ∃ a, S.Shows (embed j y) a := by
  obtain ⟨s, hs, le⟩ := app 1 one_pos
  obtain ⟨q, f, -, t⟩ := w.file lim hs
  obtain ⟨_, high⟩ := f.above
  obtain ⟨d, bound⟩ := SaleBook.basket_bound (B := B) f.pos (UFrame.eventually_sites.mp high)
  refine ⟨_, S.shows_capture _ ⟨1 + d, ?_⟩⟩
  filter_upwards [bound, le, t] with i hb hl ht
  rw [add_mul]
  refine (sub_le_iff_le_add.mp (sub_rk_le_gap _ (embed j (p.join s) i))).trans ?_
  apply add_le_add
  · rwa [w.gap, w.scale]
  · rwa [ht]

lemma covers (sh : S.Shows (embed j y) a) :
    B.book.surface.Covers a p.domain g ↔ p.Covers y := by
  constructor
  · intro cov s hs
    obtain ⟨q,f,l,t⟩ := w.file lim hs
    exact (w.below ..).mp (((B.shows_take f).congr (t.mono fun _ h => h.symm)).le_iff sh |>.mp
        (OrderSheet.covers_take cov f l))
  intro cov x hx d hd
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  refine ⟨{z | z.2 ∈ p.band n z.1 ∧ d ≤ h z},
    Filter.inter_mem hn ((lim x hx).eventually (le_mem_nhds hd)), ?_⟩
  intro t ht sub
  obtain ⟨K,hw⟩ := (w.writes t).mp ht
  classical
  choose! s hs using (fun i (hi : ∃ l : Finset (p.Pose i),
    (∀ x, ⟨i,x⟩ ∈ t ↔ x ∈ l) ∧ l.card * m.mass i ≤ K * m.unit i) => hi)
  have e : p.Sparse s :=
    ⟨n,K,hw.mono fun i hi => ⟨fun _ h => (sub ((hs i hi).1 _ |>.mpr h)).1, (hs i hi).2⟩⟩
  rw [((B.shows_take (B.book.files_tab ht d)).le_iff sh)]
  refine le_trans (S.sub_mono ?_) ((w.below ..).mpr (cov s e))
  obtain ⟨H,high⟩ := w.bound
  filter_upwards [hw, high, B.item_mono H, w.sum s] with i hi hH hm eq
  rw [eq, B.basket_eq _ (s i)]
  · refine Finset.sup_mono_fun fun z hz => ?_
    have hz' := (hs i hi).1 z |>.mpr hz
    rw [indicator_of_mem hz']
    exact hm _ _ _ (sub hz').2 (hH z)
  · exact fun z h => (hs i hi).1 z |>.mp (by_contra fun ne =>
      h.ne' (indicator_of_notMem ne _))

end Mirrors
end Offers

open Supply
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {I : Type}

private lemma wider (U : UFrame I) [U.CI] (Ω : I → ℝ) :
    ∃ v : Viewport U, (∀ i, v.width i = 1) ∧ ∀ i, Ω i ≤ v.W i :=
  let v := Viewport.one U
  ⟨{ v with
      W i := max (v.W i) (Ω i)
      W_pos i := (v.W_pos i).trans_le (le_max_left ..)
      wide H := (v.wide H).mono fun _ h => h.trans (le_max_left ..) },
    fun _ => rfl, fun _ => le_max_right ..⟩

variable [GenericKit.{0}]

lemma bid_tail (D : Vox R p C) (t : Terrain l y) (w : Sigils)
    {Z} (x : t.venue.Pose Z) {Ω r} (hr : r ≤ Ω) :
    bid D t w Ω x r = genTail Ω r (D.rect t w x) := by
  rw [genTail_of_le hr, ← genRed_up _ hr, Mor.push_pull,
    (ExactA.iff_range.mp (exact_up_tau _ hr)), tau_ker]
  rfl

theorem Current.ripple [Serre.Available.{0}] {U : UFrame I} [U.CI]
    {T : I → Terrain l y} {t} {z : I → Badge → ℕ}
    {D : Vox R p C} {q : Gears} {A : Badges} {h}
    (u : Current U (Terrain.land T t z) D q A h) :
    Ripple U D T q (fun i => A.withZoom (z i)) h := by
  intro Ω L hh X e b
  obtain ⟨v, one, wide⟩ := wider U Ω
  let r := Terrain.land T t z
  let c := r.capsule (fun _ => D) q ⊤ A
  obtain ⟨hc,g,lim,vary⟩ := u b
  let B := c.book hc v
  let j := fun i => up (c.bundle i) (wide i)
  let p := fun k => bankBids k U D T q (fun i => A.withZoom (z i)) Ω h
  change (p .double).Envelope X at e
  have w (k) : (p k).Mirrors j B (fun y => h y.1 y.2) := by
    refine ⟨fun i => monic_up _ _, ?_, ?_, ?_, ⟨L, hh.mono fun _ h => h.2⟩⟩
    · intro i
      change v.width i * c.unit i = _
      rw [one, one_mul]
      exact Terrain.cap_unit ..
    · intro i x
      change c.mass i / c.unit i = _
      exact congrArg₂ _ (Terrain.cap_mass ..) (Terrain.cap_unit ..)
    · filter_upwards [hh] with i hi x
      have e := (hi.2 x).trans hi.1
      change (j i).push (bid ..) = genTail _ (v.width i * _) _
      erw [one, one_mul, bid_tail _ _ _ _ e]
      exact genTail_up e (wide i) _
  have dom (k) : (p k).domain = k.domain r A U :=
    Set.iUnion_congr fun n => congrArg _ (Set.ext fun y => (mem_tier ..).symm)
  have lim' : ∀ x ∈ (p .double).domain, Tendsto (fun y => h y.1 y.2) x.f (nhds (g x)) := by
    rw [dom]; exact fun _ hx => lim _ (b.home r A U hx)
  have lim'' : ∀ x ∈ (p b).domain, Tendsto (fun y => h y.1 y.2) x.f (nhds (g x)) := by
    rw [dom]; exact lim
  obtain ⟨a,sh⟩ := (w .double).capture lim' e.approaches
  change (p b).Envelope X
  refine ⟨((w b).covers lim'' sh).mp ?_, ?_⟩
  · have cov := ((w .double).covers lim' sh).mpr e.covers
    rw [dom] at cov ⊢
    exact vary v one a cov
  · intro ε hε
    obtain ⟨s, ⟨n,k,f⟩,d⟩ := e.approaches ε hε
    exact ⟨s, ⟨n,k, f.mono fun i hi =>
      ⟨fun x hx => home_subset_bank _ _ _ _ (hi.1 x hx), hi.2⟩⟩, d⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
