module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RiseAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Bill
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal.Slip
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PlotFinite
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Value

/-!
# Plot proof

Common listenings and common refinements. Use the `Can` device again
to also track a finite set of mesh convergence requirements, so that
we can construct our common data modularly.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal

open Filter Topology
open scoped Ac

universe u v w

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {x : Hall.{u} S} {y : Hall.{v} S} {M : Type} [GeneralizedBooleanAlgebra M]
  {bank : Bank S} {d : Deal x y M} {b : Booth y} {Ω : M}
  {ψ : y.cat → ℝ} {K : ℝ}

section

-- Feasibility calculus.

abbrev Goal (b : Booth y) (Ω : M) := (ℕ → Finpartition Ω) → Chord b.station → Prop

def Feasible (hy : Quotes bank b.station ψ K) (R : Goal b Ω) : Prop :=
  ∃ s : Set {f : Finpartition Ω → ℝ // Tendsto f atBot (𝓝 0)}, s.Finite ∧
    ∀ π : ℕ → Finpartition Ω, Antitone π →
      (∀ f ∈ s, Tendsto (f.1 ∘ π) atTop (𝓝 0)) → Can hy (R π)

namespace Feasible

variable {hy : Quotes bank b.station ψ K} {R T : Goal b Ω}

theorem imp (h : Feasible hy R) (k : ∀ π q, R π q → T π q) : Feasible hy T :=
  let ⟨s, a, c⟩ := h
  ⟨s, a, fun π m v => (c π m v).imp (k π)⟩

theorem and (h : Feasible hy R) (k : Feasible hy T) :
    Feasible hy (fun π q => R π q ∧ T π q) :=
  let ⟨_, a, c⟩ := h
  let ⟨_, b, d⟩ := k
  ⟨_, a.union b, fun π m v =>
    (c π m (fun _ i => v _ (Or.inl i))).and (d π m (fun _ i => v _ (Or.inr i)))⟩

theorem all {I : Type*} [Finite I] {R : I → Goal b Ω} (h : ∀ i, Feasible hy (R i)) :
    Feasible hy (fun π q => ∀ i, R i π q) := by
  choose s a c using h
  exact ⟨_, Set.finite_iUnion a, fun π m v =>
    Can.all (fun i => c i π m (fun _ hf => v _ (Set.mem_iUnion.mpr ⟨i, hf⟩)))⟩

theorem of_tendsto {f : Finpartition Ω → ℝ} (hf : Tendsto f atBot (𝓝 0))
    (h : ∀ π, Antitone π → Tendsto (f ∘ π) atTop (𝓝 0) → Can hy (R π)) :
    Feasible hy R :=
  ⟨_, Set.finite_singleton ⟨f, hf⟩, fun π m v => h π m (v _ rfl)⟩

theorem realize (h : Feasible hy R) : ∃ π q, R π q := by
  obtain ⟨s, a, c⟩ := h
  have := a.fintype
  obtain ⟨π, m, v, _⟩ := choose_seq (fun i : s => i.1.2) (fun _ => eventually_true _)
  exact ⟨π, (c π m (fun f hf => v ⟨f, hf⟩)).choose⟩

end Feasible
end

namespace Slip

/-- Listening as linear sketches. -/
def sketch (l : Slip d b Ω) (K : ℝ) (q : Chord b.station) (p : Finpartition Ω) :
    (x.cat → ℝ) →ₗ[ℝ] ℝ :=
  let proj (t : x.cat) : (x.cat → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj t
  K • (proj (l.note q.plus p) - proj (l.note q.minus p))

def Both (l : Slip d b Ω) (π : ℕ → Finpartition Ω) (q : Chord b.station) (i : x.ix) : Prop :=
  l.Reads q.plus π i ∧ l.Reads q.minus π i

variable [TensorMeasured S] [QuantAPI]
    (l : Slip d b Ω) (hd : d.Good bank) (hb : b.Good) (hy : Quotes bank b.station ψ K)
include hd hb

theorem near_booth {g : Booth x} (hg : g.Good) (e : l.price = g.price) :
    Feasible hy fun π q =>
      (∀ k, l.Both π q (g.idx k)) ∧
      ∀ χ, Quoted bank g χ →
        Tendsto (fun n => l.sketch K q (π n) χ) atTop (𝓝 (d.pair g b χ ψ Ω)) := by
  refine Feasible.of_tendsto (hd.tendsto_error hg hb) fun π m t => ?_
  have fine : d.Fine g b π := ⟨m, t⟩
  have good := hd.session_good hg hb fine
  refine (good.swap.can hy).imp fun q hq => ⟨fun k => ⟨l.booth hd hg hb e fine hq.plus k,
    l.booth hd hg hb e fine hq.minus k⟩, ?_⟩
  rcases l with ⟨P, u, hu⟩
  change P = _ at e
  subst P
  intro χ hx
  rw [← hd.value hg hb fine hx ⟨K, hy⟩]
  obtain ⟨_, hx⟩ := hx
  exact good.sample hx hq _ (fun n => hu.pad_partial hg hb hd (π n))

theorem spanned {i} (s : Spans l.price i) :
    Feasible hy fun π q => l.Both π q i := by
  refine (Feasible.all (fun j => l.near_booth hd hb hy (s.good j)
    (s.cost j).symm)).imp fun π q h => ?_
  exact ⟨l.span hd s (fun j => ((h j).1 _).1), l.span hd s (fun j => ((h j).1 _).2)⟩

theorem atom (i) :
    Feasible hy fun π q => l.Both π q i →
      ∀ a : d.swap.OfferAt i, d.swap.Offered Ω a →
        Tendsto (fun n => l.sketch K q (π n) (x.atom i).euler) atTop
          (𝓝 (ψ (y.cat.unpack a.tgt))) := by
  refine Feasible.of_tendsto (tendsto_buzz hd hb i) fun π _ t => ?_
  let f (n : ℕ) : Ask bank b.station.box := ⟨_, _, _, hd.swap.mask_bank b.box i (π n)⟩
  refine ⟨Set.range f, Set.countable_range f, fun q hp hm eq both a ha => ?_⟩
  rw [eq]
  have get (v : Voice b.station) (r : l.Reads v π i) (hv : v.run.Ready bank (Set.range f)) :=
    Slip.ear hd hb r t (fun n => (hv (f n) ⟨_, rfl⟩).trans (mul_le_mul_of_nonneg_left
      (buzz_nonneg hd _ _) (by norm_num))) ha
  exact ((get _ both.1 hp).sub (get _ both.2 hm)).const_mul K

omit hb in
theorem relay {z : Hall S} {d' : Deal z y M} (r : Slip d' b Ω)
    (good : d'.Good bank) {e : Booth z} {h : Landing S} {p : Port x h} {s : Port z h}
    (meet : Overlap d d' e p s) {χ} (bound : h.Bounded χ)
    {π : ℕ → Finpartition Ω} {q}
    (left : ∀ i, l.Both π q (p.idx i)) (right : ∀ i, r.Both π q (s.idx i))
    {c} (t : Tendsto (fun n => r.sketch K q (π n) (χ ∘ s.obj)) atTop (𝓝 c)) :
    Tendsto (fun n => l.sketch K q (π n) (χ ∘ p.obj)) atTop (𝓝 c) := by
  let X := χ ∘ p.obj
  let Z := χ ∘ s.obj
  let f v n := X (l.note v (π n)) - Z (r.note v (π n))
  have err (v) (x : ∀ i, l.Reads v π (p.idx i)) (z : ∀ i, r.Reads v π (s.idx i)) :
      Tendsto (f v) atTop (𝓝 0) :=
    l.compare r hd.left good.left meet bound x z
  have eq (n) : l.sketch K q (π n) X = r.sketch K q (π n) Z + K * (f q.plus n - f q.minus n) := by
    change K * (X (l.note _ _) - X (l.note _ _)) = K * (Z (r.note _ _) - Z (r.note _ _)) + _
    unfold f
    ring
  unfold X at eq
  simp only [eq]
  have a := err _ (fun i => (left i).1) (fun i => (right i).1)
  have b := err _ (fun i => (left i).2) (fun i => (right i).2)
  simpa using t.add ((a.sub b).const_mul K)

theorem paid {g : Booth x} (hg : g.Good) {χ L} (pay : Quotes bank g.station χ L) :
    Feasible hy fun π q => (∀ i, l.Both π q (g.idx i)) →
      Tendsto (fun n => l.sketch K q (π n) χ) atTop (𝓝 (d.pair g b χ ψ Ω)) := by
  obtain ⟨u, hu⟩ := hd.lifts b.box Ω
  let r : Slip d b Ω := ⟨g.price,u,hu⟩
  have meet : Overlap d d g g.localPort g.localPort :=
    ⟨hg.projects,g.localPort_good,g.localPort_good,fun i => ⟨i,rfl⟩,by intros; rfl⟩
  have bound : g.here.Bounded χ := ⟨pay.range.1,_,pay.range.2⟩
  exact (r.near_booth hd hb hy hg rfl).imp fun _ _ h left =>
    l.relay hd r hd meet bound left h.1 (h.2 _ ⟨_,pay⟩)

/-- To hear a finite atom set at a hall which covers, choose
a slip at a price spanning all the atoms. -/
theorem tune (hx : x.Covers) {s : Set x.ix} (hs : s.Finite) :
    ∃ r : Slip d b Ω, Feasible hy (fun π q => ∀ i ∈ s, r.Both π q i) := by
  obtain ⟨P,hp⟩ := hx hs.toFinset
  obtain ⟨u, hu⟩ := hd.lifts b.box Ω
  let r : Slip d b Ω := ⟨P,u,hu⟩
  exact ⟨r,(Feasible.all fun i : hs.toFinset => r.spanned hd hb hy (hp _ i.prop).some).imp
    fun _ _ b i hi => b ⟨i,hs.mem_toFinset.mpr hi⟩⟩

/-- To hear a fixed paid value and some atoms: just hear both
those and the paid atoms. -/
theorem target {g : Booth x} (hg : g.Good) {χ L} (pay : Quotes bank g.station χ L)
    {I : Type*} [Finite I] (a : I → x.ix)
    (enter : (∀ i, ∃ k, a i = g.idx k) ∨ x.Covers) :
    ∃ r : Slip d b Ω, Feasible hy fun π q =>
      (∀ i, r.Both π q (a i)) ∧
      Tendsto (fun n => r.sketch K q (π n) χ) atTop (𝓝 (d.pair g b χ ψ Ω)) := by
  rcases enter with come|hx
  · obtain ⟨u, hu⟩ := hd.lifts b.box Ω
    let r : Slip d b Ω := ⟨g.price,u,hu⟩
    refine ⟨r,(r.near_booth hd hb hy hg rfl).imp fun _ _ h => ⟨fun i => ?_,h.2 _ ⟨_,pay⟩⟩⟩
    obtain ⟨k,e⟩ := come i
    rw [e]
    exact h.1 _
  · have := hg.projects.ok.finite
    obtain ⟨r,both⟩ := tune hd hb hy (Ω := Ω) hx ((Set.finite_range a).union (Set.finite_range g.idx))
    exact ⟨r,(both.and (r.paid hd hb hy hg pay)).imp fun _ _ h =>
      ⟨fun i => h.1 _ (Or.inl ⟨_,rfl⟩), h.2 fun k => h.1 _ (Or.inr ⟨_,rfl⟩)⟩⟩

theorem route (p : Endpoint.{u,v,w} d bank) :
    Feasible hy fun π q => (∀ i, l.Both π q (p.p.idx i)) →
      Tendsto (fun n => l.sketch K q (π n) (p.χ ∘ p.p.obj)) atTop
        (𝓝 (p.d'.pair p.e b (p.χ ∘ p.q.obj) ψ Ω)) := by
  have cond : (∀ i, ∃ k, p.q.idx i = p.e.idx k) ∨ p.z.Covers := by
    rcases p.clearance with e|c
    · rw [← e]; exact Or.inl p.overlap.within
    · exact Or.inr c
  have := p.overlap.projects.ok.finite
  obtain ⟨r,h⟩ := target (Ω := Ω) p.good hb hy p.booth p.quote p.q.idx cond
  exact h.imp fun _ _ b left =>
    l.relay hd r p.good p.overlap p.bounded left b.1 b.2

end Slip

theorem test [TensorMeasured S] [QuantAPI]
    (hd : d.Good bank) (hx : x.Covers) (hb : b.Good) (hy : Quotes bank b.station ψ K) :
    PlotTest.{u,v,w} d bank b ψ Ω := by
  intro s t ht
  obtain ⟨l,both⟩ := Slip.tune hd hb hy (Ω := Ω) hx s.finite_toSet
  have atoms := Feasible.all fun i : s => l.atom hd hb hy i
  have routes := Feasible.all fun p : t => l.route hd hb hy p
  obtain ⟨π, q, ha, hread, hr⟩ := (atoms.and (both.and routes)).realize
  exact ⟨fun n => l.sketch K q (π n),
    fun _ hi => ha ⟨_, hi⟩ (hread _ hi),
    fun p hp => hr ⟨p, hp⟩ (fun i => hread _ (ht p hp i))⟩

public theorem plotAPI [QuantAPI] : PlotAPI where
  exists_plot _ hd hx hb hy :=
    let ⟨f,h⟩ := (test hd hx hb hy).build
    ⟨f,h.toPlot⟩

public theorem riseAPI [QuantAPI] : RiseAPI where
  exists_plot _ hd hx hb hy := (test hd hx hb hy).build

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal
