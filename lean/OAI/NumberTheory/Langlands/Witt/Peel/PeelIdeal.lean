module

public import OAI.NumberTheory.Langlands.Witt.Peel

/-!
# Change of generators for peeled ideals

The leading functions depend on the generators, but if a list has
principal leading ideal (including a fixed scalar), changing generators
mod the tag preserves it. The assertion includes the case of elements
that aren't regular.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Witt.Peel

open AG _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
variable [ZeroCast R p] [PerfectRing R p]
variable {ι κ : Type*}

local notation "W" => WittVector p R
local notation "T" => teichmuller p
local notation "C" => constantCoeff

variable (t : R)

def gap (p : ℕ) [Fact p.Prime] : WittVector p R := p - teichmuller p t

/-- The ideal before peeling. -/
def raw (x : ι → W) : Ideal W :=
  Ideal.span (insert (gap t p) (Set.range x))

/-- The ideal after peeling. `δ` is the admissible scalar. -/
def fine (n : ℕ) (δ : R) (x : ι → W) : Ideal R :=
  Ideal.span (insert δ (Set.range (lead t (p^n) ∘ x)))

omit [ZeroCast R p] [PerfectRing R p] in
lemma raw_mem (x : ι → W) (i : ι) : x i ∈ raw t x :=
  Ideal.subset_span (Or.inr ⟨i,rfl⟩)

omit [ZeroCast R p] [PerfectRing R p] in
lemma gap_mem (x : ι → W) : gap t p ∈ raw t x :=
  Ideal.subset_span (Or.inl rfl)


lemma fine_mem (n : ℕ) (δ : R) (x : ι → W) (i : ι) :
    lead t (p^n) (x i) ∈ fine t n δ x :=
  Ideal.subset_span (Or.inr ⟨i,rfl⟩)

lemma scalar_mem (n : ℕ) (δ : R) (x : ι → W) : δ ∈ fine t n δ x :=
  Ideal.subset_span (Or.inl rfl)

variable {t} {δ d : R} {n : ℕ} (depth : δ ∣ t^(p^n))
variable {x : ι → WittVector p R}

lemma split_fine (h : fine t n δ x ≤ Ideal.span {d})
    {u : W} (hu : u ∈ raw t x) (depth : δ ∣ t^(p^n)) :
    ∃ q w, u = gap t p * q + T d * w ∧ d * C w ∈ fine t n δ x := by
  have hd : d ∣ t^(p^n) :=
    (Ideal.mem_span_singleton.mp (h (scalar_mem t n δ x))).trans depth
  induction hu using Submodule.span_induction with
  | mem u hu =>
    rcases hu with rfl | ⟨i,rfl⟩
    · exact ⟨1,0, by simp, by simp⟩
    · have a := fine_mem t n δ x i
      obtain ⟨q,w,eq,e⟩ := split_of_dvd hd (Ideal.mem_span_singleton.mp (h a))
      exact ⟨q,w,eq,e ▸ a⟩
  | zero => exact ⟨0,0, by simp, by simp⟩

  | add u v _ _ hu hv =>
    obtain ⟨q,w,rfl,h⟩ := hu
    obtain ⟨q',w',rfl,h'⟩ := hv
    exact ⟨q+q',w+w', by rw [mul_add,mul_add,add_add_add_comm], by
      rw [map_add,mul_add]; exact Ideal.add_mem _ h h'⟩
  | smul a u _ hu =>
    obtain ⟨q,w,rfl,h⟩ := hu
    refine ⟨a*q,a*w,?_,?_⟩
    · rw [smul_eq_mul,mul_add,mul_left_comm a _ q,mul_left_comm a _ w]
    · rw [map_mul,mul_left_comm]; exact Ideal.mul_mem_left _ _ h

variable {y : κ → WittVector p R}

include depth

lemma fine_step (h : fine t n δ x ≤ Ideal.span {d})
    {I : Ideal R} (next : t*d ∈ I) (bound : fine t n δ x ≤ I)
    (e : raw t y ≤ raw t x) : fine t n δ y ≤ I := by
  have hd : d ∣ t^(p^n) :=
    (Ideal.mem_span_singleton.mp (h (scalar_mem t n δ x))).trans depth
  rw [fine,Ideal.span_le]
  rintro _ (rfl|⟨i,rfl⟩)
  · exact bound (scalar_mem t n _ x)
  obtain ⟨q,w,eq,hw⟩ := split_fine h (e (raw_mem t y i)) depth
  obtain ⟨r,hr⟩ := lead_of_split hd eq
  change lead t (p^n) (y i) ∈ I
  rw [hr,mul_add,← mul_assoc,mul_comm d t]
  exact Ideal.add_mem _ (bound hw) (Ideal.mul_mem_right _ _ next)


lemma fine_le (h : fine t n δ x ≤ Ideal.span {d})
    (e : raw t y ≤ raw t x) :
    fine t n δ y ≤ Ideal.span {d} :=
  fine_step depth h (Ideal.mem_span_singleton.mpr (dvd_mul_left ..)) h e

lemma fine_eq (h : fine t n δ x = Ideal.span {d})
    (e : raw t y = raw t x) :
    fine t n δ y = Ideal.span {d} := by
  have le := fine_le depth h.le e.le
  apply le_antisymm le
  rw [Ideal.span_singleton_le_iff_mem]
  suffices step : ∀ m : ℕ, t^m * d ∈ fine t n δ y → d ∈ fine t n δ y by
    apply step (p^n)
    exact Ideal.mul_mem_right _ _ ((fine t n δ y).mem_of_dvd depth (scalar_mem t n δ y))
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    let I : Ideal R := Submodule.comap ((t^m) • (LinearMap.id : R →ₗ[R] R)) (fine t n δ y)
    intro hm
    have hd : t*d ∈ I := show t^m*(t*d) ∈ fine t n δ y from
      by rwa [← mul_assoc, ← pow_succ]
    have hb : fine t n δ y ≤ I := fun _a ha => Ideal.mul_mem_left _ _ ha
    have bound := fine_step depth le hd hb e.ge
    rw [h, Ideal.span_singleton_le_iff_mem] at bound
    exact ih bound


omit depth in
/-- Detect divisibility after peeling on the original tagged ideal. -/
lemma fine_le_iff (depth : d ∣ t^(p^n)) (hs : d ∣ δ) :
    fine t n δ x ≤ Ideal.span {d} ↔ raw t x ≤ Ideal.span {gap t p, T d} := by
  rw [fine, Ideal.span_le, raw, Ideal.span_le]
  constructor
  · intro h
    rintro u (rfl|⟨i,rfl⟩)
    · exact Ideal.subset_span (Or.inl rfl)
    obtain ⟨q,w,eq,_⟩ := split_of_dvd (x := x i) depth
      (Ideal.mem_span_singleton.mp (h (Or.inr ⟨i,rfl⟩)))
    change x i ∈ Ideal.span {gap t p, T d}
    rw [Ideal.mem_span_pair]
    exact ⟨q,w,by rw [mul_comm q, mul_comm w]; exact eq.symm⟩
  · intro h
    rintro u (rfl|⟨i,rfl⟩)
    · exact Ideal.mem_span_singleton.mpr hs
    have hu : x i ∈ Ideal.span {gap t p, T d} := h (Or.inr ⟨i,rfl⟩)
    rw [Ideal.mem_span_pair] at hu
    obtain ⟨q,w,e⟩ := hu
    rw [mul_comm q, mul_comm w] at e
    obtain ⟨r,eq⟩ := lead_of_split depth e.symm
    exact Ideal.mem_span_singleton.mpr ⟨_,eq⟩

end OAI.NumberTheory.Langlands.Witt.Peel
