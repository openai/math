module

public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Setback
public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.JetRank
import OAI.NumberTheory.Langlands.LatticeModifications.SimplexBasic

/-!
# Cofinality step

The covering property below is stated uniformly before choosing
the valuation in the Book. Thus it can be combined with a countable
set of tests from Broadcast.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Bouquet

open FieldSetup Filter

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I} {r : Station I l y}
    {A : Badges} {b : Bouquet r}

abbrev Price (r : Station I l y) (A : Badges) := PressureRoots.Price (r.poses A)

def ray (b : Bouquet r) (A : Badges) : Ray (r.poses A) where
  domain := b.domain A
  unpin := b.domain_unpin A
  Start := b.Start A
  nonneg h := h.1
  simplex := b.simplex A
  continuous := by
    unfold simplex
    refine continuousOn_const.mul (ContinuousOn.congr ?_
      (fun x hx => simplexVol_of_pos _ hx))
    fun_prop

universe u

lemma eventually_cover (hb : b.Ready U A) {start : ℝ} (hs : b.Start A start)
    {j j' : ℝ} (hj : j' < j) {times : Finset ℝ} (ht : ∀ t ∈ times, 0 < t) (w : ℝ)
    {v : Viewport U} (hv : v.width = 1) :
    ∀ᶠ T in atTop, ∃ (s : b.Indices A → Stand r.v A.slots) (z : _) (h : ℝ),
      h ≤ T*j - w ∧
      (∀ i, (s i).Good U r.v0.tariff ∧ (s i).Staffed r A U ∧ z ∈ Crystal.wing (s i).cone) ∧
      (∀ i, (s i).area ≠ 0 → ∀ x ∈ (s i).jobs r A v.width z, x.2 ∈ b.domain A (start+T) false x.1) ∧
      ∀ {X : Type u} [Lattice X] [Ranked X] [Lowers X] [OrderBot X]
        (D : OrderSheet U (r.poses A) X), (∀ i, (s i).Upper r A v D.surface) →
        ∀ price, D.Files price → (b.ray A).Bid U start j' times price →
        D.take price ≤ Finset.univ.sup (fun i => (s i).ask r A v D.surface z h) := by
  obtain ⟨base,h,hbnd⟩ := exists_base hb hs
  obtain ⟨c,hc⟩ : ∃ c, ∀ k, (-base k) ≤ (c - start) • (b.slot k).z := by
    apply Eventually.exists (f := atTop)
    refine eventually_all.mpr fun k => eventually_all.mpr fun i => ?_
    filter_upwards [eventually_ge_atTop (-base k i / (b.slot k).z i + start)] with t h
    exact (div_le_iff₀ ((hb _ k.2).depths.pos i)).mp (le_sub_iff_add_le.mpr h)
  have hlarge : Tendsto (· + c) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [hlarge.eventually (eventually_gt_atTop 0),
    hlarge.eventually ((eventually_all_finset times).mpr fun t _ => eventually_ge_atTop t),
    eventually_ge_atTop ((c*j' + w)/(j-j'))] with T hT htT hw
  refine ⟨b.outer A base,(T+c) • b.z A,(T+c)*j',?_,fun i => ⟨h i,staffed_outer hb i,
    (b.outer ..).goodCone.wing_smul hT (wing_outer hb i)⟩,?_,?_⟩
  · linarith [(div_le_iff₀ (sub_pos.mpr hj)).mp hw]
  · rw [hv]
    intro i nz x hx
    refine ⟨hx.1, fun k => ⟨?_,by simp⟩⟩
    obtain ⟨y,hy,hsh,hl⟩ := hx.2 k k.2
    refine ⟨(i k).1,y,hy,y.antitone_shell ?_ hsh,
      Set.image_mono (piece_interior nz k) hl⟩
    rw [Pi.one_apply, one_smul]
    intro j
    have : -base k j ≤ _ := hc k j
    change (start+T)*(b.slot k).z j ≤ base k j + (T+c)*(b.slot k).z j
    simp only [Pi.smul_apply, smul_eq_mul] at this
    linarith
  · intro _ _ _ _ _ D hu price ok hp
    refine endpoint_covers D v _ hu (wing_outer hb) times ht _ ok ?_ hT htT
    rw [hv]
    filter_upwards [hp] with x hx
    intro p
    obtain ⟨t,ht,hx,h⟩ := hx p
    obtain ⟨i,hi⟩ := exists_outer hbnd hx
    exact ⟨t,ht,i,hi,h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Bouquet
