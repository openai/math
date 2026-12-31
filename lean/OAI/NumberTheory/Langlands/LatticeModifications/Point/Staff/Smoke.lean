module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Picnic
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Local
import Mathlib.Topology.Algebra.Ring.Real

/-! Limit of through-touch quotes gives the needed accurate pricing. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

open Filter Topology Wall AG Insertion

variable {I : Type} {U : UFrame I} {Z : I → Type}
    {R : Roster} {S : Shape R} {O : Layer S} {M : Farm O}
    {J : Type}

structure Smoke (p : Potluck M J) (D : Set (U.Sky Z))
    (fee : Queue M (U.Sky Z)) (raw : Queue M (Σ i, Z i))
    (t e : ℝ) (claim : J → (Σ i, Z i) → ℝ → ℝ → Prop) (cold : Set (Σ i, Z i)) : Prop where
  tends (x) (n) : Tendsto (raw n) x.f (𝓝 (fee n x))
  reaches (x) : x ∈ D → ∀ᶠ z in x.f,
    ∃ y : M.param.Touch, (∀ n, raw n z = t * y.eval n) ∧
      (p.occurs y none → z ∈ cold) ∧
      ∀ d, p.occurs y d → ∀ j,
        ∃ hi, claim j z (t * p.share y (some j)-e) hi ∧
          (d = some j → max hi 0 ≤ t * p.share y (some j) + e)

namespace Smoke

variable {p : Potluck M J} {D : Set (U.Sky Z)}
    {fee : Queue M (U.Sky Z)} {raw : Queue M (Σ i, Z i)}
    {t e claim cold} (s : Smoke p D fee raw t e claim cold)
    {x : U.Sky Z} {d : Option J}
include s

private lemma occurs (hx : x ∈ (p.roast D fee).region d) :
    ∀ᶠ z in x.f, ∀ y : M.param.Touch, (∀ n, raw n z = t * y.eval n) → p.occurs y d := by
  obtain ⟨n, ne, either⟩ : ∃ n, fee (p.tip d).apex x ≠ fee n x ∧
      (n = (p.tip d).shallow ∨ n = (p.tip d).deep) := by
    by_contra! all
    apply hx.2
    exact ⟨not_ne_iff.mp (fun h => (all _ h).1 rfl),
      not_ne_iff.mp (fun h => (all _ h).2 rfl)⟩
  filter_upwards [((s.tends x (p.tip d).apex).sub (s.tends x n)).eventually
    (eventually_ne_nhds (sub_ne_zero.mpr ne))] with z hz y hy flat
  have eq : y.eval (p.tip d).apex = y.eval n :=
    either.elim (fun h => h ▸ flat.1) (fun h => h ▸ flat.2)
  exact sub_ne_zero.mp hz ((hy _).trans ((congrArg _ eq).trans (hy _).symm))

lemma cold_region : (p.roast D fee).region none ⊆ U.sees cold := by
  intro x hx
  show ∀ᶠ z in x.f, z ∈ cold
  filter_upwards [s.occurs hx, s.reaches x hx.1] with z occ reach
  obtain ⟨y,hy,c,_⟩ := reach
  exact c (occ _ hy)

open Classical in
private lemma local_prices (j : J) (H : ℝ) :
    let r := p.roast D fee
    LocalPrices (claim j) r.hall H (fun x => r.share (some j) x - e)
      (fun x => if x ∈ r.region (some j) then r.share (some j) x + e else H) := by
  intro r x hx ε pos
  obtain ⟨d,dx,same⟩ : ∃ d, x ∈ r.region d ∧ (x ∈ r.region (some j) → d = some j) := by
    by_cases h : x ∈ r.region (some j)
    · exact ⟨_,h,fun _ => rfl⟩
    · obtain ⟨d,hd⟩ := Set.mem_iUnion.mp hx
      exact ⟨d,hd,fun h' => (h h').elim⟩
  have limit : Tendsto (fun z => raw p.peak z - raw (p.tip (some j)).apex z) x.f
      (𝓝 (r.share (some j) x)) := (s.tends x _).sub (s.tends x _)
  filter_upwards [s.occurs dx, s.reaches x dx.1, limit.eventually
    (Metric.ball_mem_nhds _ pos)] with z occ reach approx
  obtain ⟨y,hy,_,q⟩ := reach
  obtain ⟨hi,hq,h⟩ := q d (occ _ hy) j
  rw [hy, hy, ← mul_sub, ← Potluck.share, Real.dist_eq,
    abs_lt] at approx
  refine ⟨_,_,hq, (min_le_left ..).trans (le_trans ?_ (add_le_add_left (le_max_left _ _) ε)),?_⟩
  · linarith only [approx.1]
  · split
    · rename_i h'
      apply (min_le_left ..).trans
      linarith only [approx.2,h (same h')]
    · exact (min_le_right ..).trans (le_add_of_nonneg_right pos.le)

lemma earns {A B : Type*}
    [Lattice A] [Ranked A] [Lowers A]
    [Lattice B] [Ranked B] [Lowers B]
    {F : Surface (U.Sky Z) A} {G : Surface (U.Sky Z) B}
    (j : J) {δ κ H} (nn : 0 ≤ e) (small : e+e ≤ δ^2 * κ)
    (pricing : ∀ l h, LocalPrices (claim j) (p.roast D fee).hall H l h →
      Pricing F G (p.roast D fee).hall H l h) :
    (p.roast D fee).Earns F G (some j) δ κ H := by
  refine ⟨_,_,(pricing _ _ (s.local_prices j H)).shift nn,
    fun _ _ => (sub_add_cancel ..).ge, ?_⟩
  intro x hx
  rw [ite_eq_left hx, add_assoc]
  gcongr

end Smoke
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
