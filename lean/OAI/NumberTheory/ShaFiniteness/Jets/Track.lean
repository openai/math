module
public import OAI.NumberTheory.ShaFiniteness.Jets.Newton
public import OAI.NumberTheory.ShaFiniteness.Jets.Arc
public import OAI.NumberTheory.ShaFiniteness.Jets.Clearance

/-!
## Recording along a track

The movement in a coordinate follows a polynomial in a local
variable, using expansions at a tuple of nodes of that variable.
Transfers along such a track can themselves be recorded by polynomials.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Polynomial

variable {K : Amb} {E : Geo} {p : Nat.Primes} {e : ℂ ≃+* Cp p}
    {P : Pt} {I : Type*} {z : I → Pt} {Y : I → ℂ[X]}
    {a : I → Option (Arc E K)} {k : ℕ}

/-- Up to truncation, a common polynomial in `Y`, with coefficients
in the field and integral. -/
def Record (K : Amb) (e : ℂ ≃+* Cp p) (Y : I → ℂ[X]) (x : I → Jet k ℂ) : Prop :=
  ∃ g ∈ polys (slice K e), ∀ i, x i = Jet.trunc k (g.comp (Y i))

lemma Record.eval {x : I → Jet k ℂ} (h : Record K e Y x)
    {i : I} (hy : Y i ∈ polys (slice K e)) : (x i).Based (slice K e) := by
  obtain ⟨g,hg,h⟩ := h
  intro n; rw [h, Jet.cf_trunc]
  exact polys.cf (polys.comp hg hy) _

namespace Dial

variable (L : Dial E K e)

/-- Tuple of paths admitting a common record of the coordinate
on one disk. -/
structure Track (z : I → Pt) (Y : I → ℂ[X]) (a : I → Option (Arc E K)) : Prop where
  mem (i) : z i ∈ L.disk
  defined (i) : z i ∈ Defined E K
  node (i) : Y i ∈ polys (slice K e)
  run (k : ℕ) : Record K e Y (fun i => (along (z i) (a i) k).get L.coord)

lemma Track.record [Finite I] {L : Dial E K e} (t : L.Track z Y a)
    {f} (hf : L.disk.Clean K f) (k : ℕ) :
    Record K e Y (fun i => (along (z i) (a i) k).get f) := by
  obtain ⟨g,hg,h⟩ := t.run k
  obtain ⟨r,hr,he⟩ := L.through_read t.mem t.defined hf k
  refine ⟨r.comp g, polys.comp hr hg, fun i => ?_⟩
  dsimp only at h ⊢
  rw [he i, h, comp_assoc]
  exact (aeval_comp ..).symm

lemma still (he : ∀ i, z i = P) (hp : P ∈ L.disk) (hP : P ∈ Defined E K)
    (hy : ∀ i, Y i ∈ polys (slice K e)) :
    L.Track z Y (fun _ => none) where
  mem i := he i ▸ hp
  defined i := he i ▸ hP
  node := hy
  run k := ⟨_,polys.c (L.clean.eval hp hP), fun i => by simp [along, he, Jet.algebraMap_eq]⟩

lemma prescribe (hp : P ∈ L.disk) (hP : P ∈ Defined E K)
    {g : ℂ[X]} (hg : g ∈ polys (slice K e))
    (h0 : g.eval 0 = L.coord.eval P)
    (h1 : (derivative g).eval 0 ≠ 0) :
    ∃ a : Option (Arc E K), ∀ k, (along P a k).get L.coord = Jet.trunc k g := by
  have hr := sub_mem hg (polys.c (L.clean.eval hp hP))
  obtain ⟨a,h⟩ := exists_along (L.chart hp) (L.based hp hP) _
    (by simp [coeff_zero_eq_eval_zero,h0])
    (by simpa [← coeff_zero_eq_eval_zero, coeff_derivative] using h1)
    (fun i => (polys.cf hr i).1)
  refine ⟨some a, fun k => ?_⟩
  simpa [chart, Read.sub _ (L.clean.reg hp) (FF.reg_constant ..),
    Read.const, Jet.algebraMap_eq] using h k

theorem track [Finite I] (hz : ∀ i, z i ∈ L.disk) (hd : ∀ i, z i ∈ Defined E K)
    (hy : ∀ i, Y i ∈ polys (slice K e))
    (h1 : ∀ i, (derivative (Y i)).eval 0 ≠ 0)
    {f} (hf : f ∈ polys (ball e))
    (he : ∀ i, f.eval ((Y i).eval 0) = L.coord.eval (z i)) :
    ∃ a, L.Track z Y a := by
  let s := (Set.finite_range fun i => (Y i).eval 0).toFinset
  have hs : ∀ x ∈ s, x ∈ slice K e := by
    simpa only [s, Set.Finite.mem_toFinset, Set.forall_mem_range] using
      fun i => polys.eval (hy i) (zero_mem _)
  have mem (i) : (Y i).eval 0 ∈ s := by unfold s; rw [Set.Finite.mem_toFinset]; exact ⟨i,rfl⟩
  obtain ⟨r,hr,hr'⟩ := interpolate hs hf (by
    simp only [s, Set.Finite.mem_toFinset, Set.forall_mem_range, he]
    exact fun i => L.clean.based.eval (hd i))
  obtain ⟨g,hg,h⟩ := perturb_derivative hs hr
  choose a ha using fun i => L.prescribe (hz i) (hd i) (polys.comp hg (hy i))
    (by rw [eval_comp, (h _ (mem i)).1, hr' _ (mem i), he])
    (by rw [derivative_comp, eval_mul, eval_comp]
        exact mul_ne_zero (h1 i) (h _ (mem i)).2)
  exact ⟨a,hz,hd,hy,fun k => ⟨g,hg,fun i => ha i k⟩⟩

end Dial

def dial {u : Param} [NumberField K] [IsGalois ℚ K] (A : Arena E u K)
    (e : ℂ ≃+* Cp p) (need : A.Need p) (hP : P ∈ Defined E K) : Dial E K e :=
  ⟨need.good,P,A.b15-P,sub_mem A.b15_mem hP,by
    rw [add_sub_cancel, ← two_smul ℕ]
    exact (A.avoid_fifteen.dyad (Dyad.two 1)).rho need e⟩

end OAI.NumberTheory.ShaFiniteness.Jets
