module

public import OAI.NumberTheory.Langlands.LatticeModifications.Surface
public import OAI.NumberTheory.Langlands.UFrame.Sky

/-!
# Toll bridge — Site registries

Price requests ("stickers") on raw sites by incidence with a static domain
(strings and labels). Requesting at each occurrence means covering each
observed lower threshold. Equivalently, for a bounded sticker, it means
covering a soft request on the open support of all incidences.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

open Filter Topology Set

variable {I : Type*} {S : I → Type*} {U : UFrame I}
  {X D : Type} {A : Type*}


/-- Raw-site representations on each tier by a label in `D`, location in `X`. -/
structure Registry (S : I → Type*) (X D : Type) where
  repr : ℕ → ∀ i, S i → D → X → Prop

/-- Bounded above. This is all the bounds we require here on stickers. -/
def Capped (h : D → X → ℝ) : Prop :=
  ∃ M, ∀ z x, h z x ≤ M

namespace Capped

lemma const (c) : Capped (fun (_ : D) (_ : X) => c) :=
  ⟨c, fun _ _ => le_rfl⟩

variable {h g : D → X → ℝ}

lemma mono (hc : Capped h) (le : g ≤ h) : Capped g :=
  hc.imp fun _ m z x => (le z x).trans (m z x)

lemma add (hc : Capped h) (gc : Capped g) : Capped (h + g) := by
  obtain ⟨_,H⟩ := hc
  obtain ⟨_,G⟩ := gc
  exact ⟨_,fun z x => add_le_add (H z x) (G z x)⟩

lemma sup (hc : Capped h) (gc : Capped g) : Capped (h ⊔ g) := by
  obtain ⟨_,H⟩ := hc
  obtain ⟨_,G⟩ := gc
  exact ⟨_,fun z x => max_le_max (H z x) (G z x)⟩

lemma drop (hc : Capped h) (c : ℝ) : Capped (fun z x => h z x - c) := by
  obtain ⟨M,H⟩ := hc
  exact ⟨M - c,fun z x => sub_le_sub (H z x) le_rfl⟩

end Capped

namespace Registry

variable (G : Registry S X D) {h g : D → X → ℝ}

def field (n : ℕ) : Set (Σ i, S i) :=
  {s | ∃ z x, G.repr n s.1 s.2 z x}

/-- The support of the registry. -/
def country (U : UFrame I) : Set (U.Sky S) :=
  ⋃ n, U.sees (G.field n)

lemma country_open : IsOpen (G.country U) :=
  isOpen_iUnion fun _ => (U.isClopen_sees _).isOpen

/-- Offers requested at a threshold (inclusive). -/
def taken (n : ℕ) (h : D → X → ℝ) (c : ℝ) : Set (Σ i, S i) :=
  {s | ∃ z x, G.repr n s.1 s.2 z x ∧ c ≤ h z x}

lemma sees_taken {n : ℕ} {c : ℝ} :
    U.sees (G.taken n h c) ⊆ G.country U := by
  refine subset_trans (U.sees_mono ?_) (subset_iUnion (fun i => U.sees (G.field i)) n)
  rintro _ ⟨z,x,e,-⟩
  exact ⟨z,x,e⟩

lemma taken_mono {n : ℕ} {c d : ℝ} (hg : h ≤ g) (dc : d ≤ c) :
    G.taken n h c ⊆ G.taken n g d := by
  rintro _ ⟨z,x,e,f⟩
  exact ⟨z,x,e,dc.trans (f.trans (hg _ _))⟩

lemma threshold_le {n : ℕ} {c m : ℝ} {y : U.Sky S}
    (hm : ∀ z x, h z x ≤ m) (hc : y ∈ U.sees (G.taken n h c)) : c ≤ m := by
  obtain ⟨_,z,x,_,p⟩ := y.f.nonempty_of_mem hc
  exact p.trans (hm z x)

/-- Soft request on the registry. -/
def tag (h : D → X → ℝ) (y : U.Sky S) : ℝ :=
  sSup (insert 0 {c | ∃ n, y ∈ U.sees (G.taken n h c)})

variable {G}

lemma tag_le {b : ℝ} {y : U.Sky S} (hb : 0 ≤ b)
    (high : ∀ n c, y ∈ U.sees (G.taken n h c) → c ≤ b) :
    G.tag h y ≤ b := by
  apply csSup_le (insert_nonempty ..)
  rintro _ (rfl|⟨n,p⟩)
  exacts [hb,high n _ p]

private lemma tag_bd (hc : Capped h) (y : U.Sky S) :
    BddAbove (insert 0 {c | ∃ n, y ∈ U.sees (G.taken n h c)}) := by
  obtain ⟨M,H⟩ := hc
  use max 0 M
  rintro _ (rfl|⟨_,p⟩)
  exacts [le_max_left .., le_max_of_le_right (threshold_le G H p)]

lemma le_tag (hc : Capped h) {n : ℕ} {c : ℝ} {y : U.Sky S}
    (p : y ∈ U.sees (G.taken n h c)) : c ≤ G.tag h y :=
  le_csSup (tag_bd hc y) (.inr ⟨n,p⟩)

lemma exists_of_lt_tag {b : ℝ} {y : U.Sky S} (hb : 0 ≤ b)
    (high : b < G.tag h y) :
    ∃ n c, y ∈ U.sees (G.taken n h c) ∧ b < c := by
  by_contra! h'
  exact high.not_ge (tag_le hb h')

lemma soft (hc : Capped h) : Soft (G.country U) (G.tag h) := by
  constructor
  · obtain ⟨M,H⟩ := hc
    exact ⟨max 0 M, fun _ _ => tag_le (le_max_left ..) fun _ _ p =>
      le_max_of_le_right (G.threshold_le H p)⟩
  intro b hb
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨-,high⟩
  obtain ⟨n,c,p,e⟩ := exists_of_lt_tag hb high
  exact mem_of_superset ((U.isClopen_sees _).isOpen.mem_nhds p) fun _ hz =>
    ⟨sees_taken G hz,e.trans_le (le_tag hc hz)⟩

section pre
variable [Preorder A]

/-- Clearance through all tier sheets. -/
def Strikes (G : Registry S X D) (P : Surface (U.Sky S) A) (a : A)
    (h : D → X → ℝ) : Prop :=
  ∀ n c, P.Covers a (U.sees (G.taken n h c)) (fun _ => c)

variable {P : Surface (U.Sky S) A} {a b : A}

lemma Strikes.up (sa : G.Strikes P a h) (ab : a ≤ b) :
    G.Strikes P b h :=
  fun n c => (sa n c).up ab

lemma Strikes.down (sa : G.Strikes P a h) (gh : g ≤ h) :
    G.Strikes P a g :=
  fun n c => (sa n c).subdomain (U.sees_mono (G.taken_mono gh le_rfl))

lemma strikes_free (h0 : h ≤ 0) : G.Strikes P a h :=
  fun _ _ _ hy => P.bears_free (G.threshold_le h0 hy)

lemma strikes_sup :
    G.Strikes P a (h ⊔ g) ↔ G.Strikes P a h ∧ G.Strikes P a g := by
  refine ⟨fun s => ⟨s.down le_sup_left, s.down le_sup_right⟩, ?_⟩
  rintro ⟨h',g'⟩ n c
  apply (Surface.covers_union.mpr ⟨h' n c,g' n c⟩).subdomain
  rw [← U.sees_union]
  apply U.sees_mono
  rintro _ ⟨z,x,p,e⟩
  rcases le_max_iff.mp e with l|r
  exacts [.inl ⟨z,x,p,l⟩,.inr ⟨z,x,p,r⟩]

lemma strikes_const (k : ℝ) :
    G.Strikes P a (fun _ _ => k) ↔ P.Covers a (G.country U) (fun _ => k) := by
  refine ⟨fun s => Surface.covers_iUnion.mpr fun n => (s n k).subdomain (U.sees_mono ?_),
    fun s _ _ y hy => (s y (G.sees_taken hy)).down
      (G.threshold_le (fun _ _ => le_rfl) hy)⟩
  rintro _ ⟨z,x,p⟩
  exact ⟨z,x,p,le_rfl⟩

lemma strikes_drop_iff (hc : Capped h) {s : ℝ} (hs : 0 ≤ s) :
    G.Strikes P a (fun z x => h z x - s) ↔
    P.Covers a (G.country U) (fun y => G.tag h y - s) := by
  constructor
  · intro e y _
    apply P.close'
    intro d hd

    rcases le_total d 0 with h0|h0
    · exact P.bears_free h0
    obtain ⟨n,c,p,hc⟩ := exists_of_lt_tag (add_nonneg h0 hs) (lt_sub_iff_add_lt.mp hd)
    refine e n d y (U.sees_mono ?_ p)
    rintro _ ⟨z,x,r,h⟩
    exact ⟨z,x,r,le_sub_iff_add_le.mpr (hc.le.trans h)⟩
  · intro e n c y p
    refine (e y (G.sees_taken p)).down (le_sub_iff_add_le.mpr
      (le_tag hc (n := n) (U.sees_mono ?_ p)))
    rintro _ ⟨z,x,r,h⟩
    exact ⟨z,x,r,le_sub_iff_add_le.mp h⟩

lemma strikes_iff (hc : Capped h) :
    G.Strikes P a h ↔ P.Covers a (G.country U) (G.tag h) := by
  simpa using (strikes_drop_iff (P := P) (G := G) (a := a) hc le_rfl)
end pre

variable [Lattice A] [Ranked A] [Lowers A] [OrderBot A]

/-- Sticker investment. -/
def bid (G : Registry S X D) (P : Surface (U.Sky S) A)
    (h : D → X → ℝ) : A :=
  P.env (G.country U) (G.tag h)

variable {P : Surface (U.Sky S) A} (r : P.Rich (G.country U)) {a : A}
include r

lemma forms (hc : Capped h) :
    P.Forms (G.bid P h) (G.country U) (G.tag h) :=
  r.forms (soft hc)

lemma bid_le (hc : Capped h) :
    G.bid P h ≤ a ↔ G.Strikes P a h := by
  rw [(forms r hc).le_iff, strikes_iff hc]

lemma lower_bid_le (hc : Capped h) {s : ℝ} (hs : 0 ≤ s) :
    lower s (G.bid P h) ≤ a ↔ G.Strikes P a (fun z x => h z x - s) := by
  rw [forms r hc s hs, strikes_drop_iff hc hs]

lemma strikes_bid (hc : Capped h) : G.Strikes P (G.bid P h) h :=
  (bid_le r hc).mp le_rfl

lemma bid_mono (hc : Capped h) (gh : g ≤ h) :
    G.bid P g ≤ G.bid P h :=
  (bid_le r (hc.mono gh)).mpr ((strikes_bid r hc).down gh)

lemma bid_nonpos (h0 : h ≤ 0) : G.bid P h = ⊥ :=
  le_bot_iff.mp ((bid_le r ((Capped.const 0).mono h0)).mpr (strikes_free h0))

lemma lower_bid (hc : Capped h) {s : ℝ} (hs : 0 ≤ s) :
    lower s (G.bid P h) = G.bid P (fun z x => h z x - s) :=
  eq_of_forall_ge_iff fun _ => (lower_bid_le r hc hs).trans (bid_le r (hc.drop s)).symm

lemma bid_sup (hc : Capped h) (gc : Capped g) :
    G.bid P (h ⊔ g) = G.bid P h ⊔ G.bid P g :=
  eq_of_forall_ge_iff fun _ => by
    rw [sup_le_iff, bid_le r (hc.sup gc), bid_le r hc, bid_le r gc, strikes_sup]

lemma bid_const (k : ℝ) :
    G.bid P (fun _ _ => k) = P.env (G.country U) (fun _ => k) :=
  eq_of_forall_ge_iff fun _ => by
    rw [bid_le r (Capped.const _), strikes_const, (r.forms (.const G.country_open k)).le_iff]

end Registry
end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
