module

public import OAI.NumberTheory.Langlands.AG.DimensionBasic
public import Mathlib.Topology.NoetherianSpace

/-! # Avoidance in dimension drop -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open TopologicalSpace Order

variable {A : Type} [CommRing A]
variable {p : PrimeSpectrum A} {s : Set (PrimeSpectrum A)}

/-- Bound on dimension through the point. -/
def CapAt (p : PrimeSpectrum A) (s : Set (PrimeSpectrum A)) (d : ℕ) : Prop :=
  ∀ q ∈ s, q ≤ p → coheight q ≤ d

lemma CapAt.finite [NoetherianSpace (PrimeSpectrum A)] (hs : IsClosed s)
    {d} (h : CapAt p s d) :
    {q ∈ s | q ≤ p ∧ coheight q = d}.Finite := by
  obtain ⟨C,fin,c,i,rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  have := fin.to_subtype
  refine (Set.finite_range fun t : C => (i _ t.property).genericPoint).subset ?_
  rintro q ⟨⟨t,ht,qt⟩,qp,dq⟩
  refine ⟨⟨t,ht⟩,?_⟩
  have m := (i t ht).isGenericPoint_genericPoint (c t ht)
  have le := (PrimeSpectrum.le_iff_specializes _ _).mpr (m.specializes qt)
  refine le.eq_or_lt.resolve_right (fun lt => ?_)
  have g := (coheight_add_one_le lt).trans (h _ ⟨t,ht,m.mem⟩ (le.trans qp))
  rw [dq, ← Nat.cast_succ] at g
  exact (Nat.not_succ_le_self d) (Nat.cast_le.mp g)

lemma avoid_dim (hs : s.Finite) (d : ℕ) (hd : ∀ q ∈ s, coheight q = d)
    {V : A → Prop} (line : ∀ x y, V x → V y → ∀ r, V (x + r * (y - x)))
    (ne : ∃ x, V x) (off : ∀ q ∈ s, ∃ x, V x ∧ x ∉ q.asIdeal) :
    ∃ x, V x ∧ ∀ q ∈ s, x ∉ q.asIdeal := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa
  | @insert p s nop fin ih =>
    obtain ⟨x,hx,vx⟩ := ih (fun _ h => hd _ (.inr h)) (fun _ h => off _ (.inr h))
    by_cases e : x ∉ p.asIdeal
    · exact ⟨x,hx,Set.forall_mem_insert.mpr ⟨e,vx⟩⟩
    push Not at e
    obtain ⟨y,hy,vy⟩ := off p (.inl rfl)
    have z : p ∈ (⋃ q ∈ s, closure ({q} : Set (PrimeSpectrum A)))ᶜ := by
      intro h
      obtain ⟨q,qs,h⟩ := Set.mem_iUnion₂.mp h
      have le := (PrimeSpectrum.le_iff_specializes _ _).mpr (specializes_iff_mem_closure.mpr h)
      have g := coheight_add_one_le (le.lt_of_ne (by rintro rfl; contradiction))
      rw [hd q (.inr qs),hd p (.inl rfl),← Nat.cast_succ] at g
      exact Nat.not_succ_le_self _ (Nat.cast_le.mp g)
    obtain ⟨_,⟨r,rfl⟩,r0,rs⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      z (fin.isClosed_biUnion (fun _ _ => isClosed_closure)).isOpen_compl
    refine ⟨_,line x y hx hy r,Set.forall_mem_insert.mpr ⟨fun n => vy ?_,fun q qs n => vx q qs ?_⟩⟩
    · have t := p.asIdeal.sub_mem n e
      rw [add_sub_cancel_left] at t
      simpa using p.asIdeal.add_mem ((p.isPrime.mem_or_mem t).resolve_left r0) e
    · have m : r ∈ q.asIdeal := by
        by_contra h
        exact rs (a := q) h (Set.mem_biUnion qs (subset_closure (Set.mem_singleton _)))
      simpa using q.asIdeal.sub_mem n (q.asIdeal.mul_mem_right (y-x) m)

lemma CapAt.adjust [NoetherianSpace (PrimeSpectrum A)] (hs : IsClosed s)
    {d} (h : CapAt p s (d+1))
    {V : A → Prop} (line : ∀ x y, V x → V y → ∀ r, V (x + r * (y - x)))
    (ne : ∃ x, V x)
    (bound : ∀ q ∈ s, q ≤ p → (∀ x, V x → x ∈ q.asIdeal) → coheight q ≤ d) :
    ∃ x, V x ∧ CapAt p {q ∈ s | x ∈ q.asIdeal} d := by
  obtain ⟨x,hx,e⟩ := avoid_dim (h.finite hs) _ (fun _ h => h.2.2) line ne (by
    rintro q ⟨qs,qp,dq⟩
    by_contra! b
    exact Nat.not_succ_le_self d (Nat.cast_le.mp (dq.ge.trans (bound _ qs qp b))))
  refine ⟨x,hx,?_⟩
  rintro q ⟨qs,m⟩ qp
  have l := (h q qs qp).lt_of_ne fun eq => e q ⟨qs,qp,eq⟩ m
  rw [Nat.cast_succ] at l
  exact Order.le_of_lt_succ (by rwa [Order.succ_eq_add_one])

def cutBy {ι : Type*} (s : Set (PrimeSpectrum A)) (f : ι → A) : Set (PrimeSpectrum A) :=
  {q ∈ s | ∀ i, f i ∈ q.asIdeal}

lemma isClosed_cutBy {ι : Type*} (hs : IsClosed s) (f : ι → A) :
    IsClosed (cutBy s f) := by
  convert hs.inter (PrimeSpectrum.isClosed_zeroLocus (Set.range f)) using 1
  ext q
  exact and_congr Iff.rfl Set.range_subset_iff.symm

lemma CapAt.slice [NoetherianSpace (PrimeSpectrum A)] (hp : IsMax p)
    (hs : IsClosed s) {d} (h : CapAt p s d) :
    ∃ f : Fin d → A, (∀ i, f i ∈ p.asIdeal) ∧ CapAt p (cutBy s f) 0 := by
  induction d generalizing s with
  | zero => exact ⟨Fin.elim0,by simp,fun q qs => h q qs.1⟩
  | succ d ih =>
    obtain ⟨x,hx,k⟩ := h.adjust hs
      (fun _ _ a b r => p.asIdeal.add_mem a (p.asIdeal.mul_mem_left r (p.asIdeal.sub_mem b a)))
      ⟨_,p.asIdeal.zero_mem⟩ (by
        intro q _ qp pq
        obtain rfl := qp.antisymm (show p ≤ q from fun _ => pq _)
        rw [coheight_eq_zero.mpr hp]
        exact zero_le)
    obtain ⟨f,hf,c⟩ := ih (hs.inter (show IsClosed {q : PrimeSpectrum A | x ∈ q.asIdeal} by
      convert (PrimeSpectrum.basicOpen x).isOpen.isClosed_compl using 1
      ext q
      exact not_not.symm)) k
    refine ⟨Fin.cons x f,by simpa [Fin.forall_fin_succ,hx],?_⟩
    rintro q ⟨qs,m⟩
    simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ] at m
    exact c q ⟨⟨qs,m.1⟩,m.2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
