module

public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Diary
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Clasp

/-!
# Ties

Using clasps at two diaries to keep common remote representatives.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Almanac

open Anchor Filter _root_.Topology

private lemma shed
    {M X Y Z : Type*} [GeneralizedBooleanAlgebra M]
    [Lattice X] [Ranked X] [OrderBot X] [MetricSpace X] [RankMetric X] [CompleteSpace X]
    [Lattice Y] [Ranked Y] [OrderBot Y] [MetricSpace Y] [RankMetric Y]
    [Lattice Z] [Ranked Z] [OrderBot Z] [MetricSpace Z] [RankMetric Z]
    {i : X → Y} {j : X → Z} {a b : ℝ} (hi : Rail i a) (hj : Rail j b)
    {y : M → Y} {z : M → Z} {r s}
    (hy : CompletePay y r) (hz : CompletePay z s)
    {P : Set X} (hP : IsClosed P) (bot : ⊥ ∈ P)
    (sup : ∀ u ∈ P, ∀ v ∈ P, u ⊔ v ∈ P)
    (h : ∀ m, ∃ u ∈ P, y m ≤ i u ∧ z m ≤ j u ∧ rk (i u) ≤ r m ∧ rk (j u) ≤ s m)
    (m : M) :
    ∃ u ∈ P, i u = y m ∧ j u = z m := by
  choose u p iy jz iB jB using h
  have yi : Tendsto (fun q : Finpartition m => i (q.parts.sup u)) atBot (𝓝 (y m)) :=
    (hy.converges (y:=i ∘ u) iy iB m).congr fun q => (hi.finset_sup ..).symm
  have zj : Tendsto (fun q : Finpartition m => j (q.parts.sup u)) atBot (𝓝 (z m)) :=
    (hz.converges (y:=j ∘ u) jz jB m).congr fun q => (hj.finset_sup ..).symm
  have : y m ∈ i '' P := by
    apply (hi.closedMap _ hP).mem_of_tendsto yi
    refine Eventually.of_forall fun q => Set.mem_image_of_mem _ ?_
    exact Finset.sup_induction (p := (· ∈ P)) bot sup (fun x _ => p x)
  obtain ⟨v,vP,hv⟩ := this
  have t : Tendsto (fun q : Finpartition m => q.parts.sup u) atBot (𝓝 v) := by
    refine Metric.tendsto_nhds.mpr fun ε e => ?_
    filter_upwards [Metric.tendsto_nhds.mp yi (ε*a) (mul_pos e hi.pos)] with q hq
    rw [← hv,hi.dist_eq] at hq
    exact (mul_lt_mul_iff_left₀ hi.pos).mp hq
  exact ⟨v,vP,hv,tendsto_nhds_unique ((hj.continuous.tendsto _).comp t) zj⟩

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
variable {I : Type}
variable {X : I → WireSys B.N} {s : I → Shipment}

/-- Eventually a sup-subsemilattice in the policy. -/
def Stable (U : UFrame I) (P : Policy S X s) :=
  ∀ᶠ i in U.f, P i ⊥ ∧ ∀ x y, P i x → P i y → P i (x ⊔ y)

variable {U : UFrame I} {g : I → ℝ} {P : Policy S X s}

lemma Stable.bot (h : Stable U P) : ⊥ ∈ (meter S X s U g).In P :=
  ⟨_,Tariff.tracks_bot _,Eventually.mono h fun _ hi => hi.1⟩

lemma Stable.sup (h : Stable U P) {k l} (hx : k ∈ (meter S X s U g).In P)
    (hy : l ∈ (meter S X s U g).In P) :
    k ⊔ l ∈ (meter S X s U g).In P := by
  obtain ⟨x,t,p⟩ := hx
  obtain ⟨y,t',p'⟩ := hy
  refine ⟨_,t.sup t',?_⟩
  filter_upwards [h,p,p'] with i hi h1 h2
  exact hi.2 _ _ h1 h2

lemma stable_swatch (S : FieldSetup F) (X : I → WireSys B.N)
    (h : ∀ᶠ i in U.f, (s i).Sound) : Stable U (swatch S X s) :=
  h.mono fun _ hi => ⟨Shipment.swatch_bot _ _ hi,fun _ _ => Shipment.Swatch.sup _ _ hi⟩

variable [GenericKit.{0}] {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a}
variable {J : Type} {Y : J → WireSys B.N} {s' : J → Shipment}

namespace Diary

/-- Through the diaries there are representatives of the actual cuts satisfying the clasp. -/
def Tied (D : Diary o b X s) (U : UFrame I) (x : Dispatch S X s)
    (E : Diary o b Y s') (V : UFrame J) (y : Dispatch S Y s') :=
  ∃ u v, D.r.Takes U (w:=word s) x u ∧ E.r.Takes V (w:=word s') y v ∧
    Clasp D.P (D.during U) u E.P (E.during V) v

namespace Good

variable {D : Diary o b X s} {c μ : ℝ}

lemma rank (h : D.Good U g c μ) {Ω x} (hx : D.Reads U Ω x) :
    ∃ z, Tendsto (fun i => rk (x i) / g i) U.f (𝓝 z) ∧ z * c ≤ budget μ Ω := by
  obtain ⟨k,t,e⟩ := (h.reads_iff _).mp hx
  refine ⟨rk k, t.tendsto_rk.congr' ?_, ?_⟩
  · filter_upwards [h.calib.charge] with i hi
    rw [max_eq_left hi.le]
  · rw [← h.calib.rail.rank]
    exact (congrArg rk e).trans_le (h.redeemed.fg.bound Ω)

variable {E : Diary o b Y s'} {V : UFrame J}
  {g' : J → ℝ} {c' μ' : ℝ}

lemma tied [U.CI] [V.CI]
    (h : D.Good U g c μ) (he : E.Good V g' c' μ')
    {Ω x y k} (t : D.Tied U x E V y) (tx : (meter S X s U g).Tracks x k)
    (hy : E.Reads V Ω y) :
    D.gift U Ω ≤ D.cash U g k := by
  obtain ⟨_,_,dx,ey,cl⟩ := t
  exact cl.cover h.redeemed.invests he.redeemed.invests (h.calib.tracks dx tx)
    ((he.reads_take ey).mp hy) le_rfl

end Good
end Diary


variable {o' : Outpost B} {l' : S.Scope o'.p} {a' : S.QuakeShape} {b' : Banner l' a'}

theorem share_of_tied [U.CI] (hp : Stable U P)
    {V : UFrame J} [V.CI] {g' : J → ℝ} {Q : Policy S Y s'}
    {D : Diary o b X s} {E : Diary o' b' X s}
    {D' : Diary o b Y s'} {E' : Diary o' b' Y s'}
    {c d c' d' μ ν μ' ν' : ℝ}
    (hd : D.Good U g c μ) (he : E.Good U g d ν)
    (hd' : D'.Good V g' c' μ') (he' : E'.Good V g' d' ν')
    (far : Share V Q D' E')
    (cross : ∀ Ω (y : Dispatch S Y s'), (∀ᶠ i in V.f, Q i (y i)) →
      D'.Reads V Ω y → E'.Reads V Ω y →
      ∃ x : Dispatch S X s, (∀ᶠ i in U.f, P i (x i)) ∧
        D.Tied U x D' V y ∧ E.Tied U x E' V y ∧
        ∃ z, Tendsto (fun i => rk (x i) / g i) U.f (𝓝 z) ∧
          z * c ≤ budget μ Ω ∧ z * d ≤ budget ν Ω) :
    Share U P D E := by
  rw [Share.iff_cash hd he]
  let A := meter S X s U g
  refine shed hd.calib.rail he.calib.rail hd.redeemed.fg he.redeemed.fg
    (A.closed_in P) hp.bot (fun _ hx _ => hp.sup hx) ?_
  intro Ω
  obtain ⟨y,q,dy,ey⟩ := far Ω
  obtain ⟨x,p,td,te,z,t,r1,r2⟩ := cross Ω y q dy ey
  have t' : Tendsto (fun i => rk (x i) / A.fee i) U.f (𝓝 z) := by
    refine t.congr' ?_
    filter_upwards [hd.calib.charge] with i hi
    rw [show A.fee i = g i from max_eq_left hi.le]
  have tx := ((A.paid_iff _).mpr ⟨_,t'⟩).tracks
  have rz := tendsto_nhds_unique t' tx.tendsto_rk
  subst z
  exact ⟨_,⟨_,tx,p⟩,hd.tied hd' td tx dy,he.tied he' te tx ey,
    (hd.calib.rail.rank _).trans_le r1,
    (he.calib.rail.rank _).trans_le r2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Almanac
