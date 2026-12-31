module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tender.Hull
public import OAI.NumberTheory.Langlands.WireSys.Fan
import OAI.Combinatorics.Langlands.GapSup

/-!
# Stability of horizontal passage

If passage in the horizontal quote is equivalent to a live mission test,
then it is insensitive to changes to the bid of little-o size.

In particular, when pulling through the junction for a *static*
specialization along a branch, it suffices to compare eligibility on
the base frame.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Tender

open Combinatorics.Langlands

open Supply Filter WireSys

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {I J : Type} {X : I → WireSys B.N} {Y : J → WireSys B.N}
  {p : Purse S X} {q : Purse S Y}
  {U : UFrame I} {V : UFrame J} {f : Face} {A : Badges} {z : I → Badge → ℕ}

lemma Rate.reindex (h : Rate U f A z) (r : V.Reindex U) : Rate V f A (z ∘ r) :=
  ⟨⟨h.face,h.flight.reindex r⟩,h.single⟩

lemma pass_reindex (x : Bid S X (lot A z)) (r : V.Reindex U) :
    Pass (fun j => p (r j)) V A (z ∘ r) (fun j => x (r j)) ↔ Pass p U A z x :=
  forall_congr' fun n => r.eventually_iff (P := fun i => p i _ n (x i))

def Firm (p : Purse S X) (U : UFrame I) (f : Face) :=
  ∀ A z, Rate U f A z → ∀ x y : Bid S X (lot A z),
    Hails U x y → Hails U y x → Pass p U A z x → Pass p U A z y

lemma Firm.of_hike [GenericKit.{0}] [VelocityKit.{0}] {o : Outpost B} {l : S.Scope o.p}
    {y : ℕ → S.QuakeShape} {r : Mission.Run X o l y} {t : Terrain l y}
    (h : r.Works U) (lim : Terrain.Climate (r.during U) f r.site t)
    (e : ∀ A z, Rate U f A z → ∀ x, Pass p U A z x ↔ Pass (hike r) U A z x) :
    Firm p U f := by
  intro A z a x y xy yx
  have v := h.live lim a.toOn
  rw [(e _ _ a x).trans (v.pass_iff x), (e _ _ a y).trans (v.pass_iff y)]
  rw [h.hails_iff (h.takes _) (h.takes _)] at xy yx
  intro W
  refine ⟨?_,?_⟩
  · intro ε he
    obtain ⟨c,hc,m⟩ := Terrain.cap_mass_le o v.valid
    have hc' : 0 < c := zero_lt_one.trans_le hc
    filter_upwards [W.fits _ (half_pos he), m,
      yx _ (div_pos (half_pos he) hc')] with j w m g
    refine (sub_le_iff_le_add'.mp (sub_rk_le_gap (r.lifted y j) (r.lifted x j))).trans ?_
    refine (add_le_add w (g.trans (mul_le_mul_of_nonneg_left m (by positivity)))).trans_eq ?_
    field_simp
    ring
  · intro n ε he
    filter_upwards [W.hits n _ (half_pos he), xy _ (half_pos he)] with j w g k hk
    refine (gap_triangle k (r.lifted x j) _).trans ((add_le_add (w k hk) g).trans_eq ?_)
    rw [Terrain.prize_mass]
    ring

lemma Firm.feeds_iff (h : Firm q V f) (F : Fuze X Y) (b : U.Branch V)
    (e : ∀ A z, Rate U f A z → ∀ x, Pass p U A z x ↔
      Pass q V A (z ∘ b.base) (fun j => (F _ j).sp (x (b.base j)))) :
    FeedsIff (F.drop b) b f p q := by
  rintro A z a x y ⟨c,l,Y⟩
  refine (e _ _ a x).trans ?_
  let d i j := (F i j).sp (x i)
  let u j := d (b.base j) j
  have close (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ j in V.f, dist (u j) (y j) ≤ ε * (lot A z (b.base j)).mass := by
    suffices H : ∀ᶠ i in U.f, ∀ᶠ j in (b.over i).f,
        dist (d i j) (c i j) ≤ ε * (lot A z i).mass by
      filter_upwards [b.assemble.mpr H,Y] with _ h' e
      exact e ▸ h'
    filter_upwards [l] with i hi
    change Tendsto _ _ _ at hi
    exact hi.eventually (ge_mem_nhds (mul_pos he (Sigils.mass_pos _)))
  have uy : Hails V (w := lot A z ∘ b.base) u y := by
    intro ε he
    filter_upwards [close _ he] with j hj
    rw [RankMetric.dist_eq_rdist] at hj
    exact (gap_le_rdist ..).trans hj
  have yu : Hails V y u := by
    intro ε he
    filter_upwards [close _ he] with j hj
    rw [dist_comm,RankMetric.dist_eq_rdist] at hj
    exact (gap_le_rdist ..).trans hj
  exact ⟨h _ _ (a.reindex b.reindex) _ _ uy yu,h _ _ (a.reindex b.reindex) _ _ yu uy⟩

variable {M : WireSys B.N} {q : Purse S (fun _ : I => M)}

lemma Firm.static {b : U.Branch V} (h : Firm (fun j => q (b.base j)) V f)
    (μ : ∀ i, (X i).Spec M)
    (e : ∀ A z, Rate U f A z → ∀ x,
      Pass p U A z x ↔ Pass q U A z (fun i => (μ i).sp (x i))) :
    FeedsIff (Fuze.drop (fun i _ => μ i) b) b f p (fun j => q (b.base j)) :=
  h.feeds_iff _ _ fun A z a x => (e A z a x).trans (pass_reindex _ b.reindex).symm

lemma Firm.diagonal {b : U.Branch V} (h : Firm (fun j => q (b.base j)) V f) :
    FeedsIff (Fuze.drop (fun _ _ => Spec.id M) b) b f q (fun j => q (b.base j)) :=
  h.static _ fun _ _ _ _ => Iff.rfl


variable [GenericKit.{0}] {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}

abbrev outing (V : UFrame J) (T : I → J → Terrain l y) (k : ∀ i, J → (X i).Spec o.sys) :
    Mission.Run X o l y := fun i =>
  ⟨_, V, T i, facet V (k i)⟩

/-- Comparing two campaigns over the same outings: e.g., over an
extension of allowed motion domains (or contraction of lock group). -/
lemma pass_swap [VelocityKit.{0}]
    (V : UFrame J) (T : I → J → Terrain l y)
    (k : ∀ i, J → (X i).Spec o.sys) (m : I → J → M.Spec o.sys)
    (μ : ∀ i, (X i).Spec M)
    (e : ∀ i j {R} (p : (X i).pred R), (m i j).sp ((μ i).sp p) = (k i j).sp p)
    {t : Terrain l y} (h : (outing V T k).Live U t z A) (g : (outing V T m).Works U)
    (x : Bid S X (lot A z)) :
    Pass (hike (outing V T k)) U A z x ↔
      Pass (hike (outing V T m)) U A z (fun i => (μ i).sp (x i)) := by
  have v : (outing V T m).Live U t z A := ⟨g,h.valid⟩
  refine (h.pass_iff x).trans ?_
  refine (v.wins (r := outing V T m) (q := (outing V T k).lifted x) ?_).symm.trans (v.pass_iff _).symm
  filter_upwards [h.works.takes x] with i w
  exact Tendsto.congr (fun j => congrArg (fun z => dist z _) (e i j (x i)).symm) w

end OAI.NumberTheory.Langlands.LatticeModifications.Tender
