/- Changed for OAI.NumberTheory.EllipticRank: bounded-history NSA model. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.RTrop

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v
open Function
set_option synthInstance.maxSize 512

variable {I J : Obj}

/-- Jointly legal surjective parametrization on a fixed nonempty token. -/
def Covered (α : I → Type u) {S : Space} [∀ i, Law (α i) S] : Prop :=
  ∃ D : Probe, Nonempty D ∧ ∃ e : ∀ i, D → α i, Legal e ∧ ∀ i, Surjective (e i)

namespace Covered

variable {α : I → Type u} {β : I → Type v} {S T : Space}
variable [∀ i, Law (α i) S] [∀ i, Law (β i) T]

theorem nonempty (ha : Covered α) (i : I) : Nonempty (α i) :=
  let ⟨_,ne,e,_,_⟩ := ha
  ne.map (e i)

theorem section_exists (ha : Covered α) : ∃ x : ∀ i, α i, Legal x :=
  let ⟨_,ne,e,_,_⟩ := ha
  ⟨fun i => e i ne.some, by legal⟩

theorem legal_all (ha : Covered α) (i : I) (x : α i) : Legal x := by
  obtain ⟨D,_,e,_,s⟩ := ha
  obtain ⟨d,rfl⟩ := s i x
  legal

theorem reindex (ha : Covered α) (r : J → I) (lr : Legal r) :
    Covered (fun j => α (r j)) :=
  let ⟨D,ne,e,_,s⟩ := ha
  ⟨D,ne,fun j => e (r j),by legal,fun j => s (r j)⟩

theorem image (ha : Covered α) (f : ∀ i, α i → β i) (lf : Legal f)
    (sf : ∀ i, Surjective (f i)) : Covered β :=
  let ⟨D,ne,e,_,s⟩ := ha
  ⟨D,ne,fun i d => f i (e i d),by legal,fun i => (sf i).comp (s i)⟩

theorem prod (ha : Covered α) (hb : Covered β) :
    Covered (fun i => α i × β i) := by
  obtain ⟨D,⟨d⟩,e,_,s⟩ := ha
  obtain ⟨D',⟨d'⟩,e',_,s'⟩ := hb
  refine ⟨⟨D ×ᵢ D',inferInstance⟩,⟨ipair d d'⟩,fun i x => (e i (ifst x), e' i (isnd x)),by legal, ?_⟩
  rintro i ⟨a,b⟩
  obtain ⟨x,rfl⟩ := s i a
  obtain ⟨y,rfl⟩ := s' i b
  exact ⟨ipair x y, by simp⟩

theorem of_probe [Testable I] (h : ∀ (P : Probe) (r : P ⟶ᵢ I),
    Covered (fun i => α (r i))) : Covered α := by
  obtain ⟨P,r,s,e⟩ := Testable.exists_retract (A := I)
  exact Eq.mp (congrArg (fun g : I → I => Covered (fun i => α (g i))) (funext e))
    ((h P r).reindex (fun i => s i) (by legal))

theorem internal (I J : Obj) [Testable J] (ne : Nonempty J) :
    Covered (fun _ : I => Obj.El J) := by
  obtain ⟨P,r,s,e⟩ := Testable.exists_retract (A := J)
  exact ⟨P,⟨s ne.some⟩,fun _ d => r d,by legal,fun _ j => ⟨_,e j⟩⟩

theorem of_token (D : Obj) [Testable D] (ne : Nonempty D)
    (f : ∀ i, D → α i) (lf : Legal f) (sf : ∀ i, Surjective (f i)) :
    Covered α :=
  (internal I D ne).image f lf sf

/-! ## Optimization -/

open Growth

theorem exists_tiny_pos (G : Scale) : ∃ x, G.Tiny x ∧ 0 < x := by
  have p := G.two_le
  have hp : 0 < (G.v ^ idx)⁻¹ := by standardize with p; positivity
  refine ⟨_,Scale.tiny_iff.mpr fun n => ?_,hp⟩
  rw [abs_of_pos hp]
  have h := (atIndex_idx (n < ·)).mpr (ShelfModel.idx_ge (fun _ => n+1))
  standardize with p h
  exact inv_strictAnti₀ (by positivity)
    (pow_lt_pow_right₀ (lt_of_lt_of_le (by norm_num) p) h)

variable {G : Scale}

private theorem internal_min {I D : Probe} (ne : Nonempty D)
    (f : I → D → G.R) (hf : Legal f) :
    ∃ t : I ⟶ᵢ D, ∀ i d, f i (t i) ≤ f i d := by
  obtain ⟨x,hx⟩ := (show Legal (fun p : I ×ᵢ D => f (ifst p) (isnd p)) by legal).approxRes
  have h i d : x (ipair i d) =ₐ[G.v] (f i d).val := by simpa using hx (ipair i d)
  obtain ⟨ε,e,p⟩ := exists_tiny_pos G
  have b i d : -ε⁻¹ ≤ x (ipair i d) := by trop [h i d]
  have sel i : ∃ d, ∀ z, x (ipair i d) ≤ x (ipair i z) + ε := by
    standardize with ne p b
    obtain ⟨d,hd⟩ := exists_lt_of_ciInf_lt
      (show (⨅ d, x (i,d)) < _ from lt_add_of_pos_right _ p)
    exact ⟨d,fun z => hd.le.trans (by
      gcongr
      apply ciInf_le _ z
      exact ⟨_, by rintro _ ⟨d,rfl⟩; exact b i d⟩)⟩
  obtain ⟨t,ht⟩ : ∃ t : I ⟶ᵢ D, ∀ i z, x (ipair i (t i)) ≤ x (ipair i z) + ε := by
    standardize with sel
    exact Classical.axiomOfChoice sel
  exact ⟨t,fun i d => Scale.R.le_iff.mpr (by trop [ht i d,h i (t i),h i d])⟩

variable [Testable I]

theorem min (ha : Covered α)
    (f : ∀ i, α i → G.R) (hf : Legal f) :
    ∃ x : ∀ i, α i, Legal x ∧ ∀ i y, f i (x i) ≤ f i y := by
  obtain ⟨D,ne,e,_,surj⟩ := ha
  obtain ⟨P,r,s,eq⟩ := Testable.exists_retract (A := I)
  obtain ⟨t,ht⟩ := internal_min ne (fun i d => f (r i) (e (r i) d)) (by legal)
  refine ⟨fun i => e i (t (s i)),by legal,fun i y => ?_⟩
  obtain ⟨d,rfl⟩ := surj i y
  have h : f (r (s i)) (e _ (t (s i))) ≤ f (r (s i)) (e _ d) := ht _ d
  rwa [eq] at h

theorem max (ha : Covered α)
    (f : ∀ i, α i → G.R) (hf : Legal f) :
    ∃ x : ∀ i, α i, Legal x ∧ ∀ i y, f i y ≤ f i (x i) :=
  let ⟨x,lx,h⟩ := ha.min (fun i y => -f i y) (by legal)
  ⟨x,lx,fun i y => neg_le_neg_iff.mp (h i y)⟩

theorem zeros (ha : Covered α) (f : ∀ i, α i → G.R) (hf : Legal f)
    (ex : ∀ i, ∃ y, f i y = 0) :
    ∃ x : ∀ i, α i, Legal x ∧ ∀ i, f i (x i) = 0 := by
  obtain ⟨x,lx,h⟩ := ha.min (fun i y => |f i y|) (by legal)
  refine ⟨x,lx,fun i => ?_⟩
  obtain ⟨y,hy⟩ := ex i
  simpa [hy] using h i y

end Covered

/-- Legal scalar defect detecting equality, no metric axioms needed. -/
def Detectable (G : Scale) (α : I → Type u) {S : Space} [∀ i, Law (α i) S] : Prop :=
  ∃ d : ∀ i, α i → α i → G.R, Legal d ∧ ∀ i x y, d i x y = 0 ↔ x = y

namespace Covered
variable {G : Scale}

theorem lift [Testable I] {α : I → Type u} {β : I → Type v} {S T : Space}
    [∀ i, Law (α i) S] [∀ i, Law (β i) T]
    (ha : Covered α) (db : Detectable G β)
    (f : ∀ i, α i → β i) (lf : Legal f) (z : ∀ i, β i) (lz : Legal z)
    (ex : ∀ i, ∃ y, f i y = z i) :
    ∃ x : ∀ i, α i, Legal x ∧ ∀ i, f i (x i) = z i := by
  obtain ⟨d,_,det⟩ := db
  simpa only [det] using ha.zeros (fun i y => d i (f i y) (z i)) (by legal)
    (by simpa only [det] using ex)


end Covered
end OAI.NumberTheory.RankCircuits.NSA
