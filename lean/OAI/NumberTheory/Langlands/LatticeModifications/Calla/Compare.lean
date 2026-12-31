module

public import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Hot

/-!
# Comparing requested badges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Calla

open Supply

open Filter
open scoped Topology

-- As Tray.exp_injective in Supply.Race, apart from tray admissibility:
-- it's true already for the pool of raw badge requests.
private lemma req_unique (r s : Request) (e : r.badge.exp = s.badge.exp) : r = s := by
  have p := expEmbedding.injective (show r.expo = s.expo from Subtype.ext e)
  have d := congrArg (fun t : Priority =>
    (ofLex (ofLex (ofLex (ofLex (ofLex (ofLex t).2).2).2).2).2).2) p
  exact Request.enc.injective (by cases r <;> cases s <;> exact d)

variable {I : Type} {U : UFrame I} {z : I → Badge → ℕ}

abbrev Faster (U : UFrame I) (z : I → Badge → ℕ) (a b : Badge) : Prop :=
  FasterChip U a.chip (micro z a) b.chip (micro z b)

lemma faster_of_exponent {a b : Badge}
    (same : ∀ i, z i a = z i b) (h : a.exp < b.exp) :
    Faster U z a b :=
  Or.inl ⟨funext fun i => congrArg zoomMicro (same i), by
    change (a.exp : ℝ) < (b.exp : ℝ)
    exact_mod_cast h⟩

private lemma diagonal (F : ℕ → ℕ → ℝ)
    (p : ∀ s, Tendsto (F s) atTop (𝓝 0)) {a b : Badge}
    (h : ∀ f : ℕ → ℕ, ∀ᶠ i in U.f, f (z i b) ≤ z i a) :
    Tendsto (fun i => F (z i b) (z i a)) U.f (𝓝 0) := by
  intro S hS
  choose f hf using fun s => eventually_atTop.1 ((p s).eventually (eventually_mem_set.mpr hS))
  change ∀ᶠ i in U.f, F (z i b) (z i a) ∈ S
  filter_upwards [h f] with i hi
  exact hf _ _ hi

lemma faster_of_zoom {a b : Badge}
    (h : ∀ f : ℕ → ℕ, ∀ᶠ i in U.f, f (z i b) ≤ z i a) :
    Faster U z a b := by
  right
  have high : Tendsto (fun k => (zoomMicro k).lg) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left _ _
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  exact diagonal (fun s t => (zoomMicro s).lg ^ 2 / (zoomMicro t).lg)
    (fun _ => tendsto_const_nhds.div_atTop high) h

lemma same_zoom_compares {a b : Badge}
    (ha : ∃ r : Request, a = r.badge)
    (hb : ∃ r : Request, b = r.badge)
    (hne : a ≠ b) (same : ∀ i, z i a = z i b) :
    Faster U z a b ∨ Faster U z b a := by
  have dif : a.exp ≠ b.exp := by
    rintro e
    obtain ⟨r,rfl⟩ := ha
    obtain ⟨s,rfl⟩ := hb
    exact hne (congrArg Request.badge (req_unique r s e))
  exact (lt_or_gt_of_ne dif).imp (faster_of_exponent same)
    (faster_of_exponent (fun i => (same i).symm))


open Finset

def CoreBadge (a : Badge) : Prop :=
  ∃ t m n c q, a = (Request.core t m n c q).badge

private lemma escapes (B : Badges) (f : ℕ → Badge) (h : Function.Injective f) :
    ∃ n, f n ∉ B := by
  by_contra! all
  let g : ℕ → B := fun n => ⟨f n, all n⟩
  have : Finite ℕ := Finite.of_injective g (fun _ _ e => h (congrArg Subtype.val e))
  exact not_finite ℕ

/-- Any positive width can be added as a slower badge on a core badge's lane. -/
lemma fresh {a : Badge} (ha : CoreBadge a) (B : Badges) (c : Col) {q : ℚ} (hq : 0 < q) :
    ∃ r : Request, r.badge ∉ B ∧ r.badge.lane = a.lane ∧
      a.exp < r.badge.exp ∧ r.badge.col = c ∧ r.badge.q = q := by
  let r k := Request.aux a.lane c q k
  have inj : Function.Injective fun k => (r k).badge := by
    intro i j h
    have eq : r i = r j := Request.enc.injective (congrArg Badge.id h)
    exact (Request.aux.inj eq).2.2.2
  obtain ⟨k,hk⟩ := escapes B _ inj
  refine ⟨r k,hk,rfl,?_,rfl,ite_eq_left hq⟩
  obtain ⟨t,m,n,c',q',rfl⟩ := ha
  have h : (r k).priority < (Request.core t m n c' q').priority :=
    Prod.Lex.lt_iff.mpr (.inl (Nat.zero_lt_succ _))
  exact expEmbedding.strictMono h

end OAI.NumberTheory.Langlands.LatticeModifications.Calla
