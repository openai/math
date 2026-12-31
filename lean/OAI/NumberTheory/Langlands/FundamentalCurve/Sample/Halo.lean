module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sample.Join
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Reduction of an edge to compact range-group by halo labels
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sample
open PrimeSpectrum

variable {R S : Type} [CommRing R] [CommRing S]
variable {G : Type} [TopologicalSpace G]

/-- Record of the outgoing edges to a sequence of auxiliaries:
the event "some edge hits U", interpreted modulo rank completion. -/
structure Halo (R : Type) [CommRing R] (G : Type) [TopologicalSpace G] where
  val {U : Set G} : IsOpen U → R
  idem {U} (h : IsOpen U) : IsIdempotentElem (val h)

namespace Halo
variable (A : Halo R G)

def scope (p : Face R) : Set G :=
  {x | ∀ {U} (h : IsOpen U), x ∈ U → p ∈ lit (A.val h)}

theorem closed_scope (p : Face R) : IsClosed (A.scope p) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  change ¬(∀ {U} (h : IsOpen U), x ∈ U → p ∈ lit (A.val h)) at hx
  push Not at hx
  obtain ⟨U,h,xu,no⟩ := hx
  exact ⟨U,fun _ yu e => no (e h yu),h,xu⟩

variable [TopologicalSpace S] {ι : Type}

/-- Specification in a larger context S containing all the outgoing edges. -/
def Realizes (f : R →+* S) (x : ι → Dial S G) : Prop :=
  ∀ {U} (h : IsOpen U),
    Tendsto (someHit (fun i => (x i).ev (openEvent h))) atTop (𝓝 (f (A.val h)))

variable [T2Space S] [ContinuousMul S] {A} {f : R →+* S} {x : ι → Dial S G}

theorem Realizes.mem (r : A.Realizes f x) (i) (p) :
    (x i).read p ∈ A.scope (point (comap f p)) := by
  intro U h u
  have up := limit_up (fun j => (x j).idem _) (r h) i
  have m := up (((lit_spec ((x i).idem _)).2 p).mpr ((x i).read_hit h u))
  rw [(lit_spec ((A.idem h).map f)).2] at m
  exact ((lit_spec (A.idem h)).2 _).mpr m


/-- Readings witness every neighborhood, even together with any clopen test. -/
theorem Realizes.witness [RegularSpace G] (r : A.Realizes f x) {p : PrimeSpectrum S} {a}
    (ha : a ∈ A.scope (point (comap f p))) {U} (h : U ∈ 𝓝 a)
    {C : Set (PrimeSpectrum S)} (c : IsClopen C) (pc : p ∈ C) :
    ∃ i q, q ∈ C ∧ (x i).read q ∈ U := by
  obtain ⟨K,k,ck,ku⟩ := exists_mem_nhds_isClosed_subset h
  have o : IsOpen (interior K) := isOpen_interior
  obtain ⟨i,q,qc,m⟩ := limit_test (fun i => (x i).idem _) (r o)
    (show p ∈ basicOpen (f (A.val o)) from ((lit_spec (A.idem o)).2 _).mp
      (ha o (mem_interior_iff_mem_nhds.mpr k))) c pc
  exact ⟨i,q,qc,ku (closure_minimal interior_subset ck ((x i).reads q _ m))⟩

theorem Realizes.bounded [RegularSpace G] (r : A.Realizes f x) {K} (ck : IsClosed K)
    (b : ∀ i p, (x i).read p ∈ K) (p) :
    A.scope (point (comap f p)) ⊆ K := by
  intro a ha
  by_contra h
  obtain ⟨i,q,_,m⟩ := r.witness ha (ck.isOpen_compl.mem_nhds h) isClopen_univ trivial
  exact m (b i q)


end Halo

theorem Dial.clopen [TopologicalSpace R] [RegularSpace G]
    (d : Dial R G) {p} {U} (u : U ∈ 𝓝 (d.read p)) :
    ∃ C, IsClopen C ∧ p ∈ C ∧ ∀ q ∈ C, d.read q ∈ U := by
  obtain ⟨K,k,ck,ku⟩ := exists_mem_nhds_isClosed_subset u
  have m := d.read_hit isOpen_interior (mem_interior_iff_mem_nhds.mpr k)
  exact ⟨_,PrimeSpectrum.isClopen_iff.mpr ⟨_,d.idem _,rfl⟩,m,
    fun q h => ku (closure_minimal interior_subset ck (d.reads q _ h))⟩

namespace Halo

variable [TopologicalSpace S] [T2Space S] [ContinuousMul S]
variable {ι : Type} {A : Halo R G} {f g : R →+* S} {x y : ι → Dial S G}

/-- Covariance of scopes. -/
theorem transfer [RegularSpace G] (r : A.Realizes f x) (s : A.Realizes g y)
    (e : Dial S G) {m : G → G → G} (c : Continuous (Function.uncurry m))
    (eq : ∀ i p, m (e.read p) ((x i).read p) = (y i).read p) {p : PrimeSpectrum S} {a}
    (ha : a ∈ A.scope (point (comap f p))) :
    m (e.read p) a ∈ A.scope (point (comap g p)) := by
  intro U h u
  by_contra hn
  obtain ⟨V,W,ov,ow,hv,hw,sub⟩ := isOpen_prod_iff.mp (h.preimage c) (e.read p) a u
  obtain ⟨C,cl,pc,k⟩ := e.clopen (ov.mem_nhds hv)

  have d := (lit_spec (A.idem h)).1.compl.preimage (point_cont.comp (continuous_comap g))
  obtain ⟨i,q,⟨qc,n⟩,qw⟩ := r.witness ha (ow.mem_nhds hw) (cl.inter d) ⟨pc,hn⟩
  apply n
  apply s.mem i q h
  rw [← eq]
  exact sub (a := (_, _)) ⟨k q qc,qw⟩


open scoped Pointwise

variable [Group G] [IsTopologicalGroup G] [T2Space G]

omit [T2Space G] in
theorem move (r : A.Realizes f x) (s : A.Realizes g y)
    (e : Dial S G) (eq : ∀ i p, e.read p * (y i).read p = (x i).read p)
    (p : PrimeSpectrum S) :
    e.read p • A.scope (point (comap g p)) = A.scope (point (comap f p)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a,ha,rfl⟩
    exact transfer s r e (m := (· * ·)) continuous_mul eq ha
  · intro a ha
    exact ⟨(e.read p)⁻¹ * a, transfer r s e (m := fun u v => u⁻¹ * v)
      (continuous_fst.inv.mul continuous_snd)
      (fun i q => by rw [← eq,inv_mul_cancel_left]) ha, mul_inv_cancel_left ..⟩


variable [MetricSpace R] [IsTopologicalRing R] [Debit R] [CompleteSpace R]

/-- A halo labels the first vertex in its local context R; a second vertex has
the same halo by reindexing. Ambient context S also contains all auxiliary edges out
of these two vertices. The triangle and independence give a compact-group
reduction of the reference edge e by a vertex label in the reference context. -/
theorem reduction [Nonempty ι] [Nontrivial S] (r : A.Realizes f x) (s : A.Realizes g y)
    (e : Dial S G)
    (eq : ∀ i p, e.read p * (y i).read p = (x i).read p)
    (indep : ∀ a b, a ≠ 0 → b ≠ 0 → f a * g b ≠ 0)
    {K} (ck : IsCompact K) (b : ∀ i p, (x i).read p ∈ K) :
    ∃ (w : Dial R G) (H : Subgroup G), IsCompact (H : Set G) ∧
      ∀ p, (w.read (comap f p))⁻¹ * e.read p * w.read (comap g p) ∈ H := by
  obtain ⟨p₀⟩ : Nonempty (PrimeSpectrum S) := by infer_instance
  let z := point (comap f p₀)
  let T := A.scope z
  let L := MulAction.stabilizer G T
  have comp : IsCompact (L.topologicalClosure : Set G) := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    let a := (x i).read p₀
    have aT : a ∈ T := r.mem i p₀
    have sub : T ⊆ K := r.bounded ck.isClosed b p₀
    have c := ck.image (continuous_mul_const a⁻¹)

    change IsCompact (closure (L : Set G))
    refine c.of_isClosed_subset isClosed_closure (closure_minimal ?_ c.isClosed)
    intro h hh
    have fix : h • T = T := hh
    exact ⟨h * a, sub (by rw [← fix]; exact smul_mem_smul_set aT), mul_inv_cancel_right ..⟩
  have := face_ed (R := R)
  obtain ⟨c,hc,can⟩ := pair_choose f g indep e.continuous_read z
  obtain ⟨w,hw⟩ := tune_exists (hc.comp point_cont)
  have wT (q) : w.read q • T = A.scope (point q) := by
    obtain ⟨p,pf,pg,pe⟩ := can (point q)
    rw [hw, Function.comp_apply, ← pe, show T = _ from congrArg A.scope pg.symm,
        move r s e eq, pf]
  refine ⟨w,L.topologicalClosure,comp,fun p => L.le_topologicalClosure ?_⟩
  rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, wT, move r s e eq, ← wT, inv_smul_smul]

end Halo

end OAI.NumberTheory.Langlands.FundamentalCurve.Sample
