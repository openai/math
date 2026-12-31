module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quote
public import OAI.Combinatorics.Langlands.GapSup
import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Valid
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Test pools

On a single era of badges (i.e. assignments of zooms), we look at
sets of candidate rectangles in the predicate system and judge bids via
estimated rank and gap on this pool of rectangles. This works also on
appropriate subsystems of a local generic fibre.

We specify conditions on the pool for recovery on all words from
success on single-slot words. Repairing a single-slot word uses the
same conditions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tender

open Supply Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {I : Type}

abbrev Pools (S : FieldSetup F) (X : I → WireSys B.N) (z : I → Badge → ℕ) :=
  ∀ A i, ℕ → Set (B.Cuts S (X i) (lot A z i))

variable {X : I → WireSys B.N}
  {z : I → Badge → ℕ}

namespace Pools

abbrev Plans (S : FieldSetup F) (X : I → WireSys B.N) :=
  ∀ i, (B.script S (X i)).Plan

abbrev price (A : Badges) (z : I → Badge → ℕ) (i : I) : ℝ :=
  (lot A z i).mass

abbrev pair (a b c : Badges) (i : I)
    (p : B.Cuts S (X i) (lot a z i))
    (q : B.Cuts S (X i) (lot b z i)) :
    B.Cuts S (X i) (lot c z i) :=
  (X i).map ((B.lib S).mul (lot a z i) (lot b z i) _) ((X i).ten.rect p q)

variable (R : Pools S X z) (U : UFrame I) (A : Badges)

abbrev Hits :=
  Ordinary.Hits U (price A z) (R A)

/-- Conditions at `A`. The first factor of the rectangle is tested
in its own right; the other factor is economical. -/
structure Relief : Prop where
  strong w : (B.lib S).Strong w
  independent : ∀ᶠ i in U.f, (X i).Independent
  split (a b : Badges) : a.slots.card = 1 → b.Nonempty → CatWords a b A →
    ∀ n, ∃ m, ∃ c : ℝ, ∀ᶠ i in U.f, ∀ r ∈ R A i n,
      ∃ p ∈ R a i m, ∃ q, rk q ≤ c * price b z i ∧ r = pair a b A i p q

variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

abbrev Fits (U : UFrame I) (T : I → Terrain l y) (t : Terrain l y)
    (A : Badges) (x : Bid S X (lot A z)) :=
  Ordinary.Fits U (fun i => (T i).unit B.gears (lot A z i)) (t.sched.harvest A) x

abbrev Valid (R : Pools S X z) (U : UFrame I)
    (T : I → Terrain l y) (t : Terrain l y)
    (A : Badges) (x : Bid S X (lot A z)) :=
  Ordinary.Valid U (price A z) (fun i => (T i).unit B.gears (lot A z i))
    (t.sched.harvest A) (R A) x

variable {R U A}

private lemma span_pair {K : Ac.{0}} [Tensor K] (d : Book K Sigil)
    (Y : WireSys K) [Y.Independent] {a b w : Sigils}
    (e : CatWords a b w) (hd : ∀ A, d.Strong A)
    (u v : Y.pred (d.v a)) (q : Y.pred (d.v b)) :
    gap (Y.map (d.mul a b w) (Y.ten.rect u q)) (d.spanCut Y w v) =
      gap u v * rk q := by
  have k (p : Y.pred (d.v a)) : rk (Y.map (d.mul a b w) (Y.ten.rect p q)) =
      rk p * rk q := by
    rw [← Y.rk_rect]
    let i := ((hd w).mul_iso e Finset.Subset.rfl).iso
    have h := Y.len.add i.hom (Y.ten.rect p q)
    rw [Y.pre_hom_bot, inf_bot_eq, Y.len.bot, zero_add] at h
    exact h.symm
  rw [gap,k,← Book.spanCut_inf_eq Y hd e, inf_assoc, inf_comm _ (d.spanCut _ _ v),
    ← inf_assoc, ← Book.spanCut_inf Y hd e.left, Book.spanCut_inf_eq Y hd e, k, gap, sub_mul]

lemma aligned (i : I) {a b : Badges} (e : CatWords a b A) :
    CatWords (lot a z i) (lot b z i) (lot A z i) where
  eq := by rw [← e.eq]; exact (Finset.image_union ..).symm
  disj := Finset.disjoint_left.mpr (by
    rintro ⟨_,_⟩ ha hb
    exact Finset.disjoint_left.mp e.disj (Badges.mem_withZoom.mp ha).1 (Badges.mem_withZoom.mp hb).1)

lemma price_pair (i : I) {a b : Badges} (e : CatWords a b A) :
    price A z i = price a z i * price b z i := by
  simp only [price, lot, Sigils.mass_withZoom, Badges.mass]
  rw [← e.eq, Finset.prod_union e.disj]

lemma pricey (A : Badges) (z : I → Badge → ℕ) (i : I) : 0 < price A z i :=
  Sigils.mass_pos _

abbrev span (A : Badges) {a : Badges} (x : Bid S X (lot a z)) : Bid S X (lot A z) :=
  fun i => (B.lib S).spanCut (X i) _ (x i)

lemma Relief.lift {a : Badges} (h : R.Relief U A) (e : a ⊆ A) (s : a.slots.card = 1)
    {x} (hx : R.Hits U a x) : R.Hits U A (span A x) := by
  rcases eq_or_ne a A with rfl|ne
  · rwa [show span a x = x from funext fun i => Book.spanCut_refl _ h.strong _]
  let b := A \ a
  have hb : b.Nonempty := Finset.sdiff_nonempty.mpr fun k => ne (Finset.Subset.antisymm e k)
  have cat : CatWords a b A :=
    ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset e⟩
  intro n ε he
  obtain ⟨m,c,hc⟩ := h.split _ _ s hb cat n
  have cp : 0 < max c 1 := zero_lt_one.trans_le (le_max_right ..)
  filter_upwards [hc,h.independent,hx m _ (div_pos he cp)] with i wi ii pi r hr
  obtain ⟨p,hp,q,hq,rfl⟩ := wi _ hr
  refine le_trans (le_of_eq (span_pair _ (X i) (aligned (z := z) i cat) h.strong p (x i) q)) ?_

  calc
    _ ≤ gap p (x i) * (max c 1 * price b z i) :=
      mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_right
        (le_max_left ..) (pricey ..).le)) (gap_nonneg ..)
    _ ≤ (ε / max c 1 * price a z i) * _ := mul_le_mul_of_nonneg_right
      (pi p hp) (mul_nonneg cp.le (pricey ..).le)
    _ = ε * price A z i := by rw [price_pair i cat]; field_simp

lemma meet {ι : Type} (g : ι → Bid S X (lot A z)) (s : Finset ι)
    (h : ∀ j ∈ s, R.Hits U A (g j)) :
    R.Hits U A (fun i => s.inf fun j => g j i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.inf_empty]
    intro _ ε he
    exact Eventually.of_forall fun i _ _ =>
      (gap_eq_zero.mpr le_top).le.trans (mul_pos he (pricey ..)).le
  | @insert j s _ ih =>
    simp only [Finset.inf_insert]
    exact Ordinary.Hits.inf (h j (Finset.mem_insert_self ..)) (ih fun i hi =>
      h i (Finset.mem_insert_of_mem hi))

abbrev pick (x : Plans S X) (z : I → Badge → ℕ) (A : Badges) :
    Bid S X (lot A z) :=
  fun i => x i _

lemma part {i : I} {w : Sigils} (h : w ⊆ lot A z i) :
    ∃ a, a ⊆ A ∧ w = lot a z i :=
  ⟨_, by simpa only [lot,Badges.forget_withZoom] using Sigils.forget_mono h,
    (Sigils.withZoom_forget h).symm⟩

lemma Relief.assemble_hits (h : R.Relief U A)
    {x : Plans S X} (good : ∀ᶠ i in U.f, (x i).On (lot A z i))
    (hx : ∀ a, a ⊆ A → a.slots.card = 1 → R.Hits U a (pick x z a)) :
    R.Hits U A (pick x z A) := by
  let s := A.powerset.filter fun (a : Badges) => a.slots.card = 1
  apply Ordinary.Hits.mono
    (meet (fun a => span A (pick x z a)) s
      (fun a ha => by
        have h' := Finset.mem_filter.mp ha
        have e := Finset.mem_powerset.mp h'.1
        exact h.lift e h'.2 (hx a e h'.2)))
  filter_upwards [good] with i hi
  apply ((Ordinary.role_iff _ _).mp hi).le_single h.strong Finset.Subset.rfl
  intro w hw hs
  obtain ⟨a,ha,rfl⟩ := part hw
  have hmem : a ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ha,
    by simpa only [Ordinary.Single,lot,Badges.forget_withZoom] using hs⟩
  exact Finset.inf_le (f := fun a => span A (pick x z a) i) hmem

abbrev repair (A : Badges) (x : Bid S X (lot A z)) (y : Plans S X) : Bid S X (lot A z) :=
  fun i => (B.script S (X i)).tie _ (x i) (y i)

lemma repair_eq (s : A.slots.card = 1) (x : Bid S X (lot A z)) (y : Plans S X)
    (i : I) :
    repair A x y i =
      x i ⊓ Ordinary.bound (B.lib S) (X i) (lot A z i) (Ordinary.plug _ _ (y i)) :=
  ite_eq_left (by simpa only [Ordinary.Single, lot, Badges.forget_withZoom] using s)

lemma repair_le (s : A.slots.card = 1) (x : Bid S X (lot A z)) (y : Plans S X)
    (i : I) :
    repair A x y i ≤ x i := by rw [repair_eq s]; exact inf_le_left

set_option backward.isDefEq.respectTransparency.types false in
lemma Relief.repair_hits (h : R.Relief U A) (s : A.slots.card = 1)
    {x} (hx : R.Hits U A x) (y : Plans S X)
    (hy : ∀ a, a ⊂ A → a.slots.card = 1 → R.Hits U a (pick y z a)) :
    R.Hits U A (repair A x y) := by
  let t := (A.powerset.erase A).filter fun (a : Badges) => a.slots.card = 1
  have mem (a) : a ∈ t ↔ a ⊂ A ∧ (Badges.slots a).card = 1 := by
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset, and_comm (a := a ≠ A)]
    exact and_congr lt_iff_le_and_ne.symm .rfl

  have ht := meet (fun a => span A (pick y z a)) t
    (fun a ha => by
      have h' := (mem a).mp ha
      exact h.lift h'.1.1 h'.2 (hy a h'.1 h'.2))
  refine Ordinary.Hits.mono (Ordinary.Hits.inf hx ht) (Eventually.of_forall fun i => ?_)
  rw [repair_eq s]
  refine inf_le_inf le_rfl ?_
  refine (Ordinary.le_bound (B.lib S) (X i)).mpr ?_
  intro w hw
  unfold Ordinary.plug
  split
  · rw [Book.spanCut_top _ h.strong hw.1]
    exact le_top
  · rename_i nw
    obtain ⟨a,ha,rfl⟩ := part hw.1
    have ata : a ∈ t := by
      refine (mem a).mpr ⟨lt_of_le_of_ne ha (by rintro rfl; exact lt_irrefl _ hw), ?_⟩
      have ne : a ≠ ∅ := by rintro rfl; simp [lot] at nw
      refine le_antisymm ((Finset.card_le_card (Finset.image_subset_image ha)).trans_eq s) ?_
      exact Finset.card_pos.mpr ((Finset.nonempty_of_ne_empty ne).image _)
    exact Finset.inf_le (f := fun a => span A (pick y z a) i) ata

lemma Relief.repair (h : R.Relief U A) (s : A.slots.card = 1)
    {T : I → Terrain l y} {t : Terrain l y}
    {x} (hx : R.Valid U T t A x) (q : Plans S X)
    (hq : ∀ a, a ⊂ A → a.slots.card = 1 → R.Hits U a (pick q z a)) :
    R.Valid U T t A (repair A x q) :=
  ⟨hx.fits.mono (Eventually.of_forall fun _ => repair_le s x q _),
    h.repair_hits s hx.hits q hq⟩

/-! ## Fitting -/

open _root_.Topology

private lemma square {v w ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, (v+δ)*(w+δ) ≤ v*w+ε := by
  have h : Continuous (fun δ => (v+δ)*(w+δ)) := by fun_prop
  have lim : Tendsto (fun δ => (v+δ)*(w+δ)) (𝓝[>] 0) (𝓝 (v*w)) := by
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  obtain ⟨δ,hδ,hb⟩ := ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin).and
    (lim.eventually (ge_mem_nhds (lt_add_of_pos_right _ he)))).exists
  exact ⟨_, hδ, hb⟩

variable {a b : Badges} {T : I → Terrain l y} {t : Terrain l y}

private lemma restrict (cat : CatWords a b A) (d : Disjoint a.slots b.slots)
    {j : ℕ} (hj : j ∈ a.slots) : A.atSlot j = a.atSlot j := by
  rw [← cat.eq]
  ext c
  simp only [Badges.mem_atSlot,Finset.mem_union]
  constructor
  · rintro ⟨h|h,rfl⟩
    · exact ⟨h,rfl⟩
    · exact (Finset.disjoint_left.mp d hj (Finset.mem_image_of_mem _ h)).elim
  · exact fun h => ⟨Or.inl h.1,h.2⟩

private lemma across (cat : CatWords a b A) (d : Disjoint a.slots b.slots)
    (f : ℕ → Badges → ℝ) :
    ∏ j ∈ A.slots, f j (A.atSlot j) =
      (∏ j ∈ a.slots, f j (a.atSlot j)) * (∏ j ∈ b.slots, f j (b.atSlot j)) := by
  have e : A.slots = a.slots ∪ b.slots := by rw [← cat.eq]; exact Finset.image_union ..
  rw [e, Finset.prod_union d]
  congr 1
  · exact Finset.prod_congr rfl (fun j hj => congrArg _ (restrict cat d hj))
  · exact Finset.prod_congr rfl (fun j hj => congrArg _ (restrict cat.symm d.symm hj))

lemma harvest_pair (cat : CatWords a b A) (d : Disjoint a.slots b.slots)
    (t : Terrain l y) :
    t.sched.harvest A = t.sched.harvest a * t.sched.harvest b :=
  across cat d (fun j => t.sched.yield j)

lemma unit_pair (cat : CatWords a b A) (d : Disjoint a.slots b.slots)
    (t : Terrain l y) (g : Gears) (i : I) :
    t.unit g (lot A z i) = t.unit g (lot a z i) * t.unit g (lot b z i) := by
  simp only [lot,Terrain.unit_withZoom]
  exact across cat d fun _ w =>
    g.unit S.clock.totalDim w t.sched.ratio Badge.chip (Terrain.lens (z i)).micro

lemma fits_pair (h : ∀ w, (B.lib S).Strong w)
    (ind : ∀ᶠ i in U.f, (X i).Independent)
    (x : Plans S X) (good : ∀ᶠ i in U.f, (x i).On (lot A z i))
    (cat : CatWords a b A) (d : Disjoint a.slots b.slots)
    (pa : Fits U T t a (pick x z a)) (pb : Fits U T t b (pick x z b)) :
    Fits U T t A (pick x z A) := by
  intro ε he
  obtain ⟨δ,hδ,hb⟩ := square (v := t.sched.harvest a) (w := t.sched.harvest b) he
  filter_upwards [good,ind,pa _ hδ,pb _ hδ] with i v ii ai bi
  have r : rk (pick x z A i) = rk (pick x z a i) * rk (pick x z b i) :=
    ((Ordinary.role_iff _ _).mp v).rk_assemble h (aligned i cat)
      (by simpa only [lot,Badges.forget_withZoom] using d) Finset.Subset.rfl
  rw [r, harvest_pair cat d]
  refine (mul_le_mul ai bi (?_) (?_)).trans ?_

  · exact (X i).rk_nonneg _
  · exact ((X i).rk_nonneg _).trans ai
  · rw [mul_mul_mul_comm, ← unit_pair cat d]
    exact mul_le_mul_of_nonneg_right hb (Terrain.unit_pos ..).le

lemma fits_empty (h : ∀ w, (B.lib S).Strong w) (x : Plans S X) :
    Fits U T t ∅ (pick x z ∅) := by
  intro ε he
  refine Eventually.of_forall fun i => ?_
  have u : (X i).mass ((B.lib S).v (lot ∅ z i)) = 1 := by
    simp only [lot, Badges.empty_withZoom]
    exact ((X i).mass_iso ((h ∅).unit_iso.iso.symm)).trans (X i).mass_unit
  refine ((X i).rk_le_mass _).trans (le_of_eq_of_le u ?_)
  simp only [lot,Terrain.unit_withZoom]
  simp [Badges.unit,Badges.slots,Schedule.harvest,he.le]

private lemma split (ne : A ≠ ∅) :
    ∃ a b : Badges, CatWords a b A ∧ Disjoint a.slots b.slots ∧ a.slots.card = 1 ∧ b ⊂ A := by
  obtain ⟨j,hj⟩ := Finset.nonempty_of_ne_empty ne
  let a := A.atSlot j.slot
  have ha : a ⊆ A := fun _ hx => (Badges.mem_atSlot.mp hx).1
  have h : j ∈ a := Badges.mem_atSlot.mpr ⟨hj,rfl⟩
  have sa : a.slots = {j.slot} := by
    ext k
    rw [Finset.mem_singleton]
    constructor
    · intro hk
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hk
      exact (Badges.mem_atSlot.mp hx).2
    · rintro rfl; exact Finset.mem_image_of_mem _ h
  refine ⟨a,A \ a,⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset ha⟩,
    ?_,Finset.card_eq_one.mpr ⟨_,sa⟩,
    ⟨Finset.sdiff_subset, fun k => (Finset.mem_sdiff.mp (k hj)).2 h⟩⟩
  rw [sa,Finset.disjoint_singleton_left]
  intro h'
  obtain ⟨x,hx,e⟩ := Finset.mem_image.mp h'
  obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hx
  exact h₂ (Badges.mem_atSlot.mpr ⟨h₁,e⟩)

lemma assemble_fits (h : ∀ w, (B.lib S).Strong w)
    (ind : ∀ᶠ i in U.f, (X i).Independent)
    (x : Plans S X) (good : ∀ᶠ i in U.f, (x i).On (lot A z i))
    (hx : ∀ a, a ⊆ A → a.slots.card = 1 → Fits U T t a (pick x z a)) :
    Fits U T t A (pick x z A) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases eq_or_ne A ∅ with rfl|ne
    · exact fits_empty h x
    obtain ⟨a,b,cat,d,c,hb⟩ := split ne
    exact fits_pair h ind x good cat d (hx a cat.left c)
      (ih _ hb (good.mono fun _ hi _ hs =>
        hi _ (hs.trans (Badges.withZoom_mono hb.1))) (fun _ hs => hx _ (hs.trans hb.1)))

lemma Relief.assemble (h : R.Relief U A)
    {x : Plans S X} (good : ∀ᶠ i in U.f, (x i).On (lot A z i))
    (hx : ∀ a, a ⊆ A → a.slots.card = 1 → R.Valid U T t a (pick x z a)) :
    R.Valid U T t A (pick x z A) :=
  ⟨assemble_fits h.strong h.independent x good (fun _ e s => (hx _ e s).fits),
    h.assemble_hits good (fun _ e s => (hx _ e s).hits)⟩

theorem supple {q : Purse S X} {f : Face}
    (pool : (z : I → Badge → ℕ) → Pools S X z)
    (relief : ∀ A z, Rate U f A z → (pool z).Relief U A)
    (reads : ∀ A z, Rate U f A z →
      ∀ x, Pass q U A z x ↔ (pool z).Valid U T t A x) :
    Supple q U f := by
  intro A z ha x hx y hy
  exact (reads _ _ ha _).mpr <| (relief _ _ ha).repair ha.single
    ((reads _ _ ha _).mp hx) y (fun a e s =>
      ((reads _ _ ⟨ha.toOn.sub e.1,s⟩ _).mp (hy a e s)).hits)

end Pools
end OAI.NumberTheory.Langlands.LatticeModifications.Tender
