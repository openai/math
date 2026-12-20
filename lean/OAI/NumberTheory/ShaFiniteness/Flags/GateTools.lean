module

public import OAI.NumberTheory.ShaFiniteness.Flags.Reg

/-!
# Support on addresses
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open Set

variable {α β : Type*} {r : TapeBits → α} {s : TapeBits → β}
variable {I J : Set ℕ}

theorem _root_.DependsOn.map (h : DependsOn r I) (f : α → β) :
    DependsOn (fun x => f (r x)) I := fun _ _ e => congrArg f (h e)

theorem _root_.DependsOn.prod (h : DependsOn r I) (k : DependsOn s I) :
    DependsOn (fun x => (r x, s x)) I := fun _ _ e => Prod.ext (h e) (k e)

theorem _root_.DependsOn.rename (h : DependsOn r I) (f : ℕ → ℕ) :
    DependsOn (fun x => r (x ∘ f)) (f '' I) :=
  fun _ _ e => h (fun i hi => e _ ⟨i, hi, rfl⟩)

theorem _root_.DependsOn.inter (h : DependsOn r I) (k : DependsOn r J) :
    DependsOn r (I ∩ J) := by
  classical
  intro x y e
  let z : TapeBits := fun i => if i ∈ I then x i else y i
  have zx : r z = r x := h fun _ hi => ite_eq_left hi
  refine zx.symm.trans (k fun i hi => ?_)
  by_cases hi' : i ∈ I
  · exact (ite_eq_left hi').trans (e i ⟨hi',hi⟩)
  · exact ite_eq_right hi'

lemma Based.inter {f : TapeBits → TapeBits} (h : Based f I) (k : Based f J) :
    Based f (I ∩ J) where
  out w i hi := by
    by_cases hi' : i ∈ I
    · exact k.out w (fun hj => hi ⟨hi',hj⟩)
    · exact h.out w hi'
  agree _ _ e i hi := DependsOn.inter (r := fun x => f x i)
    (fun _ _ e' => h.agree e' i hi.1) (fun _ _ e' => k.agree e' i hi.2) e

theorem exists_min_bits {P : Set ℕ → Prop} (h : ∃ B : Finset ℕ, P B)
    (inter : ∀ ⦃I J⦄, P I → P J → P (I ∩ J)) :
    ∃ B : Finset ℕ, P B ∧ ∀ I, P I → ↑B ⊆ I := by
  classical
  obtain ⟨B, hB, hmin⟩ := WellFounded.has_min wellFounded_lt
    {B : Finset ℕ | P B} h
  refine ⟨B, hB, fun I hI => ?_⟩
  let J := ((B : Set ℕ) ∩ I)
  have fin : J.Finite := B.finite_toSet.inter_of_left I
  have hj : P fin.toFinset := by rw [fin.coe_toFinset]; exact inter hB hI
  have eq : fin.toFinset = B := by
    have sub : fin.toFinset ≤ B := fun _ hi => (fin.mem_toFinset.mp hi).1
    exact sub.eq_or_lt.resolve_right (hmin _ hj)
  exact fun i hi => (fin.mem_toFinset.mp (by rwa [eq])).2

namespace Local

theorem minimal (h : Local r) :
    ∃ B : Finset ℕ, DependsOn r B ∧ ∀ I, DependsOn r I → ↑B ⊆ I :=
  exists_min_bits h fun _ _ => DependsOn.inter

theorem shrink (h : Local r) (k : DependsOn r I) :
    ∃ B : Finset ℕ, DependsOn r B ∧ ↑B ⊆ I := by
  obtain ⟨B, hB, hmin⟩ := h.minimal
  exact ⟨B,hB,hmin I k⟩

theorem const (a : α) : Local (fun _ => a) := ⟨∅, fun _ _ _ => rfl⟩

theorem map (h : Local r) (f : α → β) : Local (fun x => f (r x)) := by
  obtain ⟨_, h⟩ := h
  exact ⟨_, h.map f⟩

theorem prod (h : Local r) (k : Local s) : Local (fun x => (r x, s x)) := by
  obtain ⟨I,h⟩ := h
  obtain ⟨J,k⟩ := k
  refine ⟨I ∪ J, ?_⟩
  rw [Finset.coe_union]
  exact (h.mono subset_union_left).prod (k.mono subset_union_right)

theorem rename (h : Local r) (f : ℕ → ℕ) : Local (fun x => r (x ∘ f)) := by
  obtain ⟨I,h⟩ := h
  exact ⟨I.image f, by rw [Finset.coe_image]; exact h.rename _⟩

theorem pi [Finite α] {γ : α → Type*} {f : ∀ i, TapeBits → γ i} (h : ∀ i, Local (f i)) :
    Local (fun x i => f i x) := by
  have := Fintype.ofFinite α
  choose I hI using h
  exact ⟨Finset.univ.biUnion I, fun _ _ e => funext fun i =>
    hI i fun j hj => e j (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,hj⟩)⟩

theorem gate (h : Local r) (g : Gate) : Local (fun x => r (g x)) := by
  obtain ⟨I,h⟩ := h
  obtain ⟨J,k⟩ := g.finite
  refine ⟨I ∪ J, ?_⟩
  rw [Finset.coe_union]
  exact fun _ _ e => h.mono subset_union_left ((k.mono subset_union_right).agree e)

end Local

theorem _root_.DependsOn.gate {g : Gate} (h : DependsOn r I) (k : g.On I) :
    DependsOn (fun x => r (g x)) I :=
  fun _ _ e => h (k.agree e)

lemma Based.disjoint {f : TapeBits → TapeBits} (h : Based f I) (k : Disjoint I J)
    (x : TapeBits) : Agree J (f x) x :=
  fun _ hi => h.out x (fun e => disjoint_left.mp k e hi)

theorem _root_.DependsOn.gate_eq {g : Gate} (h : DependsOn r I) (k : g.On J)
    (d : Disjoint I J) (x : TapeBits) : r (g x) = r x :=
  h (k.disjoint d.symm x)

namespace Gate

theorem minimal (g : Gate) :
    ∃ B : Finset ℕ, g.On B ∧ ∀ I, g.On I → ↑B ⊆ I :=
  exists_min_bits g.finite fun _ _ => Based.inter

/-- Smallest support. -/
def bits (g : Gate) := g.minimal.choose

lemma on_bits (g : Gate) : g.On g.bits := g.minimal.choose_spec.1

lemma on_iff (g : Gate) : g.On I ↔ (g.bits : Set ℕ) ⊆ I :=
  ⟨g.minimal.choose_spec.2 I, g.on_bits.mono⟩

lemma On.mono {g : Gate} (h : g.On I) (k : I ⊆ J) : g.On J := Based.mono h k

lemma On.commute {g h : Gate} (a : g.On I) (b : h.On J) (d : Disjoint I J) :
    Commute g h := by
  refine ext fun x => ?_
  funext i
  rw [mul_apply, mul_apply]
  by_cases hi : i ∈ I
  · exact (a.agree (b.disjoint d.symm x) i hi).trans (b.disjoint d.symm _ i hi).symm
  · rw [a.out _ hi]
    by_cases hj : i ∈ J
    · exact (b.agree (a.disjoint d x) i hj).symm
    · rw [b.out _ hj, b.out _ hj, a.out _ hi]

end Gate

namespace Reg

variable (q : Reg α) {g : Gate}

lemma factor {f : TapeBits → β} (h : DependsOn f q.bits) : ∃ F : α → β, f = F ∘ q :=
  ⟨fun a => f (q.put default a), funext fun _ => h (q.eq_iff.mp (q.put_apply ..).symm)⟩

theorem gate_injective : Function.Injective q.gate := by
  intro p p' e
  refine Equiv.ext fun a => ?_
  obtain ⟨x,rfl⟩ := q.surjective a
  rw [← gate_apply, ← gate_apply, e]

lemma exists_gate (h : g.On q.bits) : ∃ p, q.gate p = g := by
  obtain ⟨f,e⟩ := q.factor (q.dep.gate h)
  have onto := q.surjective.comp g.perm.surjective
  change Function.Surjective (fun x => q (g x)) at onto
  rw [e] at onto
  have := q.finite
  let p := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp onto.of_comp)
  refine ⟨p, Gate.ext fun x => q.eq_of_eq_and_out ?_ ?_⟩
  · rw [gate_apply]; exact (congrFun e x).symm
  · intro i hi; rw [(q.gate_on p).out _ hi, h.out _ hi]

/-- Permutation of the register induced by a gate based there. -/
def lower (h : g.On q.bits) : Equiv.Perm α := (q.exists_gate h).choose

@[simp] lemma gate_lower (h : g.On q.bits) : q.gate (q.lower h) = g :=
  (q.exists_gate h).choose_spec

lemma lower_apply (h : g.On q.bits) (x : TapeBits) : q.lower h (q x) = q (g x) := by
  rw [← gate_apply, gate_lower]

end Reg

instance gate_finite (B : Finset ℕ) : Finite {g : Gate // g.On B} := by
  refine Finite.of_injective (fun g => (Reg.raw B).lower g.prop) fun x y e => ?_
  apply Subtype.ext
  exact ((Reg.raw B).gate_lower x.prop).symm.trans
    ((congrArg (Reg.raw B).gate e).trans ((Reg.raw B).gate_lower y.prop))

instance : Countable Gate := by
  refine Function.Surjective.countable (f := fun p : (B : Finset ℕ) × {g : Gate // g.On B} =>
    (p.2 : Gate)) ?_
  intro g
  obtain ⟨B,h⟩ := g.finite
  exact ⟨⟨B, g, h⟩, rfl⟩

end OAI.NumberTheory.ShaFiniteness
