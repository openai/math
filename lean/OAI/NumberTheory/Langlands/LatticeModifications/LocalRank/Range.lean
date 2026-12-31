module

public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Separation
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid

/-!
# Uniformity of the small-order range

The theorem isn't just `∃ J > 0` for each bouquet. To specify
dependence, make a slotwise template:
* clocks for the leading chip in a compact interior set
* directions bounded above, and positive margin in all drop inequalities
  (including positivity)
* tier and list of masks
* shape, side.
Each template will get a uniform positive factor to multiply
by the leading chip width giving a threshold. Using any one
template per slot, we may take the minimum as a valid threshold.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank

open Filter FieldSetup

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I} {r : Station I l y} {A : Badges}

abbrev Masks (S : FieldSetup F) :=
  (n : ℕ) × (Fin n → Patch (Offset.Haar S.n F S.b))

structure Template (S : FieldSetup F) (p : Nat.Primes) where
  shape : S.QuakeShape
  side : Bool
  clocks : Set S.clock.Color
  compact : IsCompact clocks
  ordered (t) : t ∈ clocks → Ordered p shape side t
  margin : ℝ
  margin_pos : 0 < margin
  top : ℝ
  tier : ℕ
  masks : Masks S

namespace Bunch

variable {k : ℕ} (b : Bunch r k)

def masks : Masks S := ⟨_, b.mask⟩

def InTier (U : UFrame I) (n : ℕ) : Prop :=
  ∀ᶠ i in U.f, ∀ a, ∃ x ∈ b.root i a, x.center.Tier n

structure Fits (U : UFrame I) (w : Template S p) : Prop where
  shape : y k = w.shape
  side : b.side = w.side
  clocks : r.s0.color b.lead.col ∈ w.clocks
  margin : S.clock.Drop p (ClockData.Earlier ((y k).order b.side)) w.margin b.z
  top (i) : b.z i ≤ w.top
  tier : b.InTier U w.tier
  masks : b.masks = w.masks

lemma exists_fits (rv : r.Valid U A) (hb : b.Ready U A) (hz : b.Strict) :
    ∃ w, b.Fits U w := by
  obtain ⟨mem,slot⟩ := Badges.mem_atSlot.mp hb.fast.1
  have ord := rv.strict b.lead mem
  rw [slot] at ord
  obtain ⟨d,hd,h⟩ := ClockData.Drop.exists_gt hz
  obtain ⟨top,top'⟩ := (Set.finite_range b.z).bddAbove
  obtain ⟨n,_,_,hn⟩ := hb.centered
  refine ⟨⟨_,_,{_},isCompact_singleton,?_,_,hd,top,n,_⟩,
    rfl,rfl,rfl,h,fun i => top' (Set.mem_range_self i),?_,rfl⟩
  · rintro _ rfl
    exact ord
  filter_upwards [hn] with i hi a
  obtain ⟨x,hx,t,_⟩ := hi a
  exact ⟨x,hx,t⟩

end Bunch

structure Thresholds (S : FieldSetup F) (p : Nat.Primes) where
  val : Template S p → ℝ
  pos (w) : 0 < val w

namespace Bouquet
variable {b : Bouquet r}

def Small (b : Bouquet r) (U : UFrame I) (A : Badges) (J : Thresholds S p) (j : ℝ) : Prop :=
  ∀ k ∈ A.slots, ∃ w, (b.slot k).Fits U w ∧ j ≤ J.val w * (r.x (b.slot k).lead).width

open scoped _root_.Topology

lemma exists_small (rv : r.Valid U A) (hb : b.Ready U A) (hz : b.Strict A)
    (J : Thresholds S p) : ∃ j > 0, b.Small U A J j := by
  have hi : ∀ᶠ j : ℝ in 𝓝[>] 0, 0 < j := self_mem_nhdsWithin
  refine (hi.and ((eventually_all_finset _).mpr ?_)).exists
  intro k hk
  obtain ⟨w,fit⟩ := Bunch.exists_fits _ rv (hb k hk) (hz k hk)
  have pos := mul_pos (J.pos w) (r.x (b.slot k).lead).width_pos
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds pos)] with j hj
  exact ⟨w,fit,hj⟩

end Bouquet
end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
