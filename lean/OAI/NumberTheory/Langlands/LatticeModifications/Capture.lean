module

public import OAI.NumberTheory.Langlands.LatticeModifications.WindowOutput
public import OAI.NumberTheory.Langlands.LatticeModifications.Statistic

/-!
# Countable capture for sky envelopes

A witness set of tabs Γ depends only on the physical program,
not on the choice of evaluation. Here we extract numeric consequences.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter
open scoped Ac Topology
universe u

variable {I : Type u} {U : UFrame I}
  {X : I → Type*} {t : ℕ → Set (Σ i, X i)}
  {f : (Σ i, X i) → ℝ}
  {h : U.Sky X → ℝ}

def Marks (U : UFrame I) (s : Set (Σ i, X i)) (a : ∀ i, Finset (X i)) :=
  ∀ᶠ x in U.sites X, x ∈ s → x.2 ∈ a x.1

def Registers (U : UFrame I) (Γ : Set (Set (Σ i, X i)))
    (R : Set (∀ i, Finset (X i))) :=
  ∀ s ∈ Γ, ∃ a ∈ R, Marks U s a

variable {Γ : Set (Set (Σ i, X i))}

open PressureStat

/-- Scalar pointwise test criterion. -/
structure Capture (U : UFrame I) (A : Set (∀ i, Finset (X i)))
    (Γ : Set (Set (Σ i, X i)))
    (L : (∀ i, Finset (X i)) → I → ℝ) (r : ℝ) : Prop where
  registers : Registers U Γ A
  converge : ∀ a ∈ A, ∃ c ∈ Set.Icc 0 r, Tendsto (L a) U.f (𝓝 c)
  mono : MonotoneOn (fun a => limUnder U.f (L a)) A
  sharp : ∀ R ⊆ A, R.Nonempty → DirectedOn (· ≤ ·) R → Registers U Γ R →
    ∀ b < r, ∃ a ∈ R, b < limUnder U.f (L a)

lemma Registers.exists_countable {A} (hne : A.Nonempty)
    (dir : DirectedOn (· ≤ ·) A) (hr : Registers U Γ A)
    (hg : Γ.Countable) :
    ∃ R ⊆ A, R.Countable ∧ R.Nonempty ∧ DirectedOn (· ≤ ·) R ∧ Registers U Γ R := by
  choose a ha hm using (show ∀ s : Γ, ∃ a ∈ A, Marks U s a from fun s => hr s s.prop)
  let := hg.to_subtype
  obtain ⟨x,hx⟩ := hne
  obtain ⟨g,hg⟩ := ((Set.countable_range a).insert x).exists_eq_range (Set.insert_nonempty ..)
  have hex : ∀ (n : ℕ) (b : A), ∃ c : A, b.val ≤ c.val ∧ g n ≤ c.val := by
    intro n b
    have h : g n ∈ A := by
      exact (Set.insert_subset_iff.mpr ⟨hx,Set.range_subset_iff.mpr ha⟩) (hg.symm ▸ Set.mem_range_self n)
    obtain ⟨c,hc,bc,gc⟩ := dir _ b.prop _ h
    exact ⟨⟨c,hc⟩,bc,gc⟩
  choose c bc gc using hex
  let z : ℕ → A := Nat.rec ⟨x,hx⟩ c
  let f n := (z n).val
  have mon : Monotone f := monotone_nat_of_le_succ fun _ => bc _ _
  refine ⟨Set.range f, Set.range_subset_iff.mpr (fun n => (z n).prop),
    Set.countable_range _, Set.range_nonempty _, ?_, ?_⟩
  · rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩
    exact ⟨_, Set.mem_range_self (max n m), mon (le_max_left ..), mon (le_max_right ..)⟩
  · intro s hs
    let k : Γ := ⟨s,hs⟩
    obtain ⟨n,hn⟩ : a k ∈ Set.range g := hg ▸ Set.mem_insert_of_mem _ (Set.mem_range_self _)
    refine ⟨_, Set.mem_range_self (n+1), ?_⟩
    have le : a k ≤ f (n+1) := hn ▸ gc n (z n)
    exact (hm k).mono fun x hx m => le x.1 (hx m)

lemma reports_of_capture {Y : I → Type*} [∀ i, Nonempty (Y i)]
    {L : (∀ i, Finset (X i)) → ∀ i, Y i → ℝ}
    {p : (∀ i, Y i) → ℝ}
    {A} (hne : A.Nonempty) (dir : DirectedOn (· ≤ ·) A)
    (hg : Γ.Countable)
    (hb : ∃ c, ∀ y, p y ≤ c)
    (cap : ∀ y, Capture U A Γ (fun a i => L a i (y i)) (p y)) :
    Reports U (fun a : A => L a) p where
  converge a y := (cap y).converge a a.prop
  bounded := hb
  combine a b := by
    obtain ⟨c,hc,ac,bc⟩ := dir _ a.prop _ b.prop
    exact ⟨⟨c,hc⟩, fun y => (cap y).mono a.prop hc ac, fun y => (cap y).mono b.prop hc bc⟩
  dense := by
    obtain ⟨R,hs,ch,nr,dr,reg⟩ :=
      Registers.exists_countable hne dir (cap (fun _ => Classical.ofNonempty)).registers hg
    refine ⟨Subtype.val ⁻¹' R, ch.preimage Subtype.val_injective, ?_⟩
    intro y b h
    obtain ⟨a,ha,gt⟩ := (cap y).sharp _ hs nr dr reg b h
    exact ⟨⟨a,hs ha⟩,ha,gt⟩

/-- Universal countable family of tab jobs `(s,d)`. Height can depend
on the evaluation in this formulation via the universal quantifier. -/
def Hears {α : Type*} [Lattice α] [Ranked α] [Lowers α] [OrderBot α]
    (B : OrderSheet U X α) (Γ : Set (Set (Σ i, X i)))
    (D : Set (U.Sky X)) (h : U.Sky X → ℝ) :=
  (∀ s ∈ Γ, B.writes s ∧ U.sees s ⊆ D) ∧
  ∀ z, (∀ s ∈ Γ, ∀ d : ℝ, (∀ x ∈ U.sees s, d ≤ h x) →
    B.take (s.indicator fun _ => d) ≤ z) → B.surface.Covers z D h

namespace Capsule

variable [GenericKit.{0}] [Serre.Available.{u}] [U.CI]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {c : Capsule C X} {hv : c.Valid U} {v : Viewport U}

local notation "B" => (c.book hv v)

lemma capture (hh : Shadows U t f h) (mon : Monotone t)
    (hear : Hears (B).book Γ (roof U t) h)
    (form : (B).book.surface.Forms ((B).book.surface.env (roof U t) h) (roof U t) h) :
    Capture U (rolls U c.mass c.unit t) Γ (c.cost v f)
      (rk ((B).book.surface.env (roof U t) h)) where
  registers s hs := Shadows.exists_mark mon (hear.1 s hs).2 (hear.1 s hs).1
  converge a ha := by
    have h := tendsto_roll hv v hh.top ha
    refine ⟨_,⟨?_, rk_mono (hh.take_le ha form.covers)⟩, h⟩
    exact Snapshot.rk_bot.ge.trans (rk_mono bot_le)
  mono a ha b hb le := by
    dsimp only
    rw [(tendsto_roll hv v hh.top ha).limUnder_eq, (tendsto_roll hv v hh.top hb).limUnder_eq]
    exact le_of_tendsto_of_tendsto' (tendsto_roll hv v hh.top ha)
      (tendsto_roll hv v hh.top hb) (c.cost_mono v f le)
  sharp R sub ne dir reg b lt := by
    obtain ⟨a,ha,gt⟩ := exists_roll_gt_of hv v hh.top sub ne dir (by
      intro z hz
      apply hear.2
      intro s hs d hd
      obtain ⟨a,ha,ae⟩ := reg s hs
      exact le_trans (hh.tab_le (fun _ hx => ⟨(hear.1 _ hs).2 hx, hd _ hx⟩)
        (hear.1 _ hs).1 (sub ha) ae) (hz a ha)) lt
    refine ⟨a, ha, ?_⟩
    rw [(tendsto_roll hv v hh.top (sub ha)).limUnder_eq]
    exact gt

end Capsule

namespace Hears

variable {α : Type*} [Lattice α] [Ranked α] [Lowers α] [OrderBot α]
    {B : OrderSheet U X α} {D : Set (U.Sky X)}

lemma max {g Δ} (hg : Hears B Γ D g) (hh : Hears B Δ D h) :
    Hears B (Γ ∪ Δ) D (fun x => max (g x) (h x)) := by
  refine ⟨fun s hs => hs.elim (hg.1 s) (hh.1 s), ?_⟩
  intro z hz
  exact Surface.covers_max.mpr ⟨hg.2 z fun s hs d hd =>
    hz s (Or.inl hs) d (fun x hx => le_max_of_le_left (hd x hx)),
    hh.2 z fun s hs d hd => hz s (Or.inr hs) d (fun x hx => le_max_of_le_right (hd x hx))⟩

lemma sub [RankCC α] {a} (hh : Hears B Γ D h) (ha : B.surface.Forms a D h)
    {d} (hd : 0 ≤ d) :
    Hears B Γ D (fun x => h x - d) := by
  refine ⟨hh.1, ?_⟩
  intro z hz
  let r := {x | x ≤ a ∧ lower d x ≤ z}
  have ne : r.Nonempty := ⟨⊥, bot_le, by rw [lower_bot]; exact bot_le⟩
  have dir : DirectedOn (· ≤ ·) r :=
    fun x hx y hy => ⟨x ⊔ y, ⟨sup_le hx.1 hy.1,
      by rw [lower_sup]; exact sup_le hx.2 hy.2⟩, le_sup_left, le_sup_right⟩
  obtain ⟨y,hy,approx⟩ := directed_rank_limit r ne dir (fun _ hx => rk_mono hx.1)
    (RankCC.complete ⊥ a) (fun _ hx => ⟨bot_le,hx.1⟩)
  have yz : lower d y ≤ z := by
    by_contra hn
    have pos : 0 < gap (lower d y) z :=
      lt_of_le_of_ne (gap_nonneg ..) (Ne.symm (mt gap_eq_zero.mp hn))
    obtain ⟨x,hx,gt⟩ := approx _ pos
    apply gt.not_ge
    have h := gap_triangle (lower d y) (lower d x) z
    rw [gap_eq_zero.mpr hx.2, add_zero] at h
    exact h.trans (gap_lower_le ..)
  apply (ha d hd z).mp
  refine (lower_mono d (ha.le (hh.2 y ?_))).trans yz
  intro s hs b hb
  obtain ⟨w,sub⟩ := hh.1 s hs
  have file := B.files_tab w b
  apply hy
  refine ⟨OrderSheet.covers_take ha.covers file
    (OrderSheet.within_tab fun x hx => ⟨sub hx,hb x hx⟩),?_⟩
  rw [← file.take_sub hd]
  refine le_trans (OrderSheet.Files.take_mono (file.sub hd) (B.files_tab w (b-d)) ?_)
    (hz s hs _ (fun x hx => sub_le_sub (hb x hx) le_rfl))
  refine .of_forall fun x _ => ?_
  by_cases hx : x ∈ s
  · simp [hx]
  · simp [hx,hd]

end Hears
end OAI.NumberTheory.Langlands.LatticeModifications
