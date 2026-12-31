module

public import OAI.NumberTheory.Langlands.LatticeModifications.March
public import OAI.NumberTheory.Langlands.LatticeModifications.PointBand
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Both
import OAI.NumberTheory.Langlands.LatticeModifications.SaleBook.Listen

/-! # Coupon criterion for rates in a masked vault -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Topology
open scoped Ac

variable {I : Type} [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [Serre.Available.{0}] {U : UFrame I}
  {sites : I → Type} {c : Capsule C sites}
  {hc : c.Valid U} {v : Viewport U}

namespace Capsule

lemma Supplied.relabel [U.CI] {s t : Set (Σ i, sites i)} {h x}
    (a : c.Supplied hc v s h x)
    (g : ∀ᶠ i in U.f, ∀ p, (⟨i,p⟩ : Σ i, sites i) ∈ t →
      ∃ q, (⟨i,q⟩ : Σ i, sites i) ∈ s ∧ c.cut i q = c.cut i p) :
    c.Supplied hc v t h x := by
  obtain ⟨y,e,f⟩ := (SaleBook.covers_sees.mp a).tight (H := max h 0)
    (.of_forall fun p => by by_cases hp : p ∈ s <;> simp [hp])
  apply SaleBook.Fits.covers _ e
  intro ε he
  filter_upwards [g,SaleBook.fits_iff.mpr f ε he] with i gi fi p hp
  obtain ⟨q,hq,cuts⟩ := gi p hp

  have item : c.item v i q h = c.item v i p h := by unfold item; rw [cuts]
  change gap (c.item v i p h) _ / _ ≤ _
  rw [← item]
  exact fi q hq

variable {Y : ∀ i, C i}

/-- Post-mask annual coupons. -/
def Pulse (c : Capsule C sites) (v : Viewport U)
    (f : ∀ i, Mor (c.bus v i) (Y i))
    (s : Set (Σ i, sites i)) (μ σ : I → ℝ) (h t r : ℝ) : Prop :=
  ∃ k, ∀ᶠ i in U.f, ∃ l : Finset (sites i),
    (∀ p ∈ l, (⟨i,p⟩ : Σ i, sites i) ∈ s) ∧
    l.card * c.mass i ≤ k * (c.unit i * μ i) ∧
    let lot := (f i).push (l.sup fun p => c.item v i p h)
    r * v.width i * (c.unit i * σ i) ≤ gap lot ((tau (v.width i * t) _).push lot)

lemma Pulse.le {f : ∀ i, Mor (c.bus v i) (Y i)}
    {s μ σ h t r} (p : c.Pulse v f s μ σ h t r)
    {σ₀} (lim : Tendsto σ U.f (𝓝 σ₀))
    {μ₀} (lim₂ : Tendsto μ U.f (𝓝 μ₀))
    {x} (cov : c.Supplied hc v s h x) :
    r * σ₀ ≤ clip ((c.sound v).printPic f x) ⊥ t := by
  classical
  obtain ⟨k,p⟩ := p
  obtain ⟨a,ha,ok⟩ := eventually_iff_exists_mem.mp p
  choose! l sub card val using ok
  have ok : c.ListOK U s l := by
    refine ⟨⟨k*μ₀+1,?_⟩,eventually_of_mem ha sub⟩

    filter_upwards [ha,(lim₂.const_mul k).eventually (ge_mem_nhds (lt_add_one _))] with i hi b
    refine (card i hi).trans ?_
    rw [mul_comm (c.unit i),← mul_assoc]
    exact mul_le_mul_of_nonneg_right b (c.unit_pos i).le
  obtain ⟨q,e⟩ := ok.has_quote hc v h
  refine le_trans ?_ (clip_mono_left ((c.sound v).printPic_mono f (e.le cov)) _ _)
  rw [clip_eq_gap, sup_bot_eq]
  have z := e.shows.push f
  refine le_of_tendsto_of_tendsto (lim.const_mul r) (z.gap (z.lower t)) ?_
  filter_upwards [ha] with i hi
  rw [le_div_iff₀ ((c.sound v).scale_pos i)]
  refine le_trans ?_ (val i hi)
  exact le_of_eq (show r * σ i * (v.width i * c.unit i) = _ by ring)

end Capsule



namespace Point.Cool

variable {ι : Type} [Fintype ι]

def lot (L : ι → Lease c) (v : Viewport U) (d : ℝ) :=
  ⋃ j ∈ Set.univ, (L j).field v d

lemma vault_covers {L : ι → Lease c} (roof : ∀ i, (L i).Roof hc v)
    {d} (hd : 0 < d) (a : ℝ) :
    c.Supplied hc v (lot L v d) (a*d) (vault L hc v d a) := by
  intro x hx
  obtain ⟨i,-,hi⟩ := (Ultrafilter.finite_biUnion_mem_iff (Set.finite_univ (α := ι))).mp hx
  exact (Surface.Forms.covers ((roof i).has hd a) x hi).up
    (Finset.le_sup (f := fun i => (L i).box hc v d a) (Finset.mem_univ _))

end Point.Cool

section clip

variable {X Y : ∀ i, C i} (S : Sound U) (f : ∀ i, Mor (X i) (Y i))
omit [GenericKit] [∀ i, LengthComplete (C i)]

lemma Sound.clip_printPic_le (x : S.Pic X) (t) :
    clip (S.printPic f x) ⊥ t ≤ clip x ⊥ t := by
  have e : lower t (S.printPic f x) = S.printPic f (lower t x) := by
    obtain ⟨y,z⟩ := S.exists_shows x
    exact ((z.push f).lower t).eq ((z.lower t).push f) (.of_forall fun i => by
        rw [← Mor.seq_push,← Mor.seq_push,tau_nat])
  rw [clip_eq_gap,clip_eq_gap,sup_bot_eq,sup_bot_eq,e]
  exact Snapshot.gap_push_le ..

end clip
end OAI.NumberTheory.Langlands.LatticeModifications
