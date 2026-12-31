module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Delay
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.PodiumGrid
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.FareUtil

/-!
# The deferred podium

A podium by deferring a venue to an aperture face. Panels determined
by the requirement of collecting limits of receipts. To certify
existence we ask for slots paying such limits (leased slots); once
these exist, they become sound.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open Podium DG Lab _root_.CategoryTheory _root_.Filter Topology

structure Chevron {ι : Type} (L : Lab ι) where
  W : Venue L
  path : Route Bool ι
  panel : Side → W.C.Obj → Bivar
  K : Key

namespace Chevron

def point (K : Key) (a b : ℚ) (z : ℂ) := pos (K.source a b z) (-↑a)

lemma point_mem (K : Key) (a b : ℚ) {z : ℂ} (h : 0 < z.im) :
    point K a b z ∈ (orthant Bool).ctube :=
  orthant_ctube.mpr (by rintro (_|_) <;> simp [point,pos,Key.source,h.le])

variable {ι : Type} {L : Lab ι} (P : Chevron L)

abbrev cat := P.W.deferCat (orthant Bool) P.path
abbrev late := P.W.defer (orthant Bool) P.path
abbrev delay := P.W.delay (orthant Bool) P.path

/-- Raw validity. -/
structure Right (η : ℝ) : Prop where
  ok : P.K.OK
  rat : ∃ r : ℚ, (r:ℝ) = P.K.C
  nonneg : 0 ≤ η
  safe : P.path.Safe (orthant Bool) L
  finite : Finite ι
  bench : P.W.P.Bench P.K.D
  degree (s X) : (P.panel s X).totalDegree ≤ P.K.D
  balance (X) (a b : ℚ) : 0 < a → a ≤ 1 →
    ‖ev (P.panel .X X) a b - ev (P.panel .Y X) a b‖ ≤
      η * (P.W.P.fare (P.path (point P.K a b Complex.I)) X).m

def Claimed (s : Side) (X : P.late.C.Obj) (a b : ℚ) (u : ℂ) :=
  ∀ (x : P.cat.bup.pre.Obj), (P.cat.bup.ob x ≅ X) →
    Tendsto (fun i => ev (P.panel s (x.1 i)) a b) UFrame.omega.f (𝓝 u)

def Recovered (s : Side) (X : P.late.C.Obj) (p : Bivar) :=
  p.totalDegree ≤ P.K.D ∧ ∀ a b : ℚ, 0 < a → P.Claimed s X a b (ev p a b)

@[instance_reducible] def podium : Podium where
  toVenue := P.late
  panel s X := Classical.epsilon (P.Recovered s X)

structure Leased (k : ℝ) (q : P.podium.Slot) : Prop where
  pos : 0 < q.a
  complete (z : ℂ) : 0 < z.im → (q.price z).Complete
  close (z : ℂ) : 0 < z.im → ∃ c, (q.price Complex.I).Close (q.price z) c
  capped : (q.price Complex.I).Capped q.bill k
  claim (X) : P.Claimed q.side X q.a q.b (q.bill (q.eval.ob X))
  fare (X) (z : ℂ) : 0 < z.im →
    (q.price z).fare (q.eval.ob X) = P.late.P.fare (point P.K q.a q.b z) X

def Abundant :=
  ∀ s, ∃ k, ∀ (a b : ℚ), 0 < a → ∃ q : P.podium.Slot,
    q.side = s ∧ q.a = a ∧ q.b = b ∧ P.Leased k q

namespace Right

open Langlands

variable {P} {η : ℝ} (g : P.Right η)
include g

lemma stock : P.cat.Stock P.K.D :=
  have := g.finite
  Venue.stock_deferCat g.bench g.safe

variable [BookLaw] (o : P.Abundant)
include o

lemma recovered (s X) : P.Recovered s X (P.podium.panel s X) := by
  have sample (a b : ℚ) (ha : 0 < a) : ∃ u, P.Claimed s X a b u := by
    obtain ⟨_,r⟩ := o s
    obtain ⟨_, rfl,rfl,rfl,h⟩ := r a b ha
    exact ⟨_,h.claim X⟩
  obtain ⟨x,⟨e⟩⟩ := g.stock.inPrint.valid.exists_rep X
  obtain ⟨p,d,t⟩ := podium_interpolate (l := UFrame.omega.f)
    (fun i => g.degree s (x.1 i)) 0 (by
      intro a b ha
      obtain ⟨u,h⟩ := sample a b ha
      simp only [sub_zero]
      exact ⟨_,h x e⟩)
  apply Classical.epsilon_spec (p := P.Recovered s X)
  refine ⟨p,d,fun a b ha => ?_⟩
  obtain ⟨u,h⟩ := sample a b ha
  rwa [tendsto_nhds_unique (t _ _) (h x e)]

lemma sound {k q} (l : P.Leased k q) : q.Sound P.K :=
  ⟨l.pos,l.complete,l.close,⟨k,l.capped⟩,fun X =>
    let ⟨x,⟨e⟩⟩ := g.stock.inPrint.valid.exists_rep X
    tendsto_nhds_unique (l.claim X x e) ((g.recovered o _ _).2 _ _ l.pos x e),
    fun X z hz => by
      simp only [Podium.due, Podium.fare, Complex.ofReal_ratCast]
      exact l.fare X z hz⟩

lemma valid : P.podium.Valid P.K η := by
  refine ⟨g.ok, g.rat, g.nonneg, g.stock.inPrint.bench, fun s X => (g.recovered o s X).1, ?_⟩
  intro X a b ha ha'
  obtain ⟨x,⟨e⟩⟩ := g.stock.inPrint.valid.exists_rep X
  have t : Tendsto (fun i => P.W.P.fare (P.path (point P.K a b Complex.I)) (x.1 i))
      UFrame.omega.f (𝓝 (P.podium.due P.K a b Complex.I X)) := by
    simp only [Podium.due,Podium.fare,Complex.ofReal_ratCast]
    rw [← P.podium.P.fare_iso _ e]
    exact (g.stock.inPrint.fare (point_mem P.K a b (by simp : 0 < Complex.I.im)) x).congr
      fun _ => one_smul ℝ _
  have c (s) := (g.recovered o s X).2 a b ha x e
  exact le_of_tendsto_of_tendsto' ((c _).sub (c _)).norm (t.fare_m.const_mul η)
    (fun _ => g.balance _ _ _ ha ha')

lemma isOpen : P.podium.Open P.K := by
  intro s
  obtain ⟨k,r⟩ := o s
  refine ⟨k,fun a b ha => ?_⟩
  obtain ⟨q,rfl,rfl,rfl,l⟩ := r a b ha
  exact ⟨_,rfl,rfl,rfl,g.sound o l,l.capped⟩

end Right
end Chevron
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
