module

public import OAI.NumberTheory.Langlands.Mark.Place

/-!
# Transporting wires in circuits

Between blocks of wires `s,t`, a circuit carries readings if it carries
the partition of configurations by the `s` coordinates onto that by the
`t` coordinates. Since these partitions join and meet by union and
intersection (in reverse-inclusion order), the relation respects union
and intersection simultaneously. It need not respect complement
(triangular circuits). The stronger predicate `Place.Sends` on finite
placements requires also carrying the complementary block readings, and
an identity in the chosen coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Mark

open ArithmeticIntersections.Packet

def Carries (s t : Set Wire) (c : Circuit) : Prop :=
  ∀ ⦃x y⦄, Agree t (c x) (c y) ↔ Agree s x y

variable {s s' t t' u : Set Wire} {b c : Circuit} {x y : Config}

theorem Carries.one (s) : Carries s s 1 := fun _ _ => Iff.rfl

theorem Carries.trans (hb : Carries s t b) (hc : Carries t u c) : Carries s u (c * b) :=
  fun _ _ => Iff.trans (@hc _ _) (@hb _ _)

theorem Carries.symm (h : Carries s t c) : Carries t s c⁻¹ := by
  intro x y
  rw [← h, Circuit.apply_inv, Circuit.apply_inv]

theorem agree_union : Agree (s ∪ t) x y ↔ Agree s x y ∧ Agree t x y :=
  ⟨fun h => ⟨h.mono Set.subset_union_left, h.mono Set.subset_union_right⟩,
    fun h w hw => hw.elim (h.1 w) (h.2 w)⟩

theorem agree_inter : Agree (s ∩ t) x y ↔ ∃ z, Agree s x z ∧ Agree t z y := by
  constructor
  · intro h
    obtain ⟨z, hx, hy⟩ := exists_agree s x y
    refine ⟨z, hx.symm, fun w hw => ?_⟩
    by_cases hs : w ∈ s
    · exact (hx w hs).trans (h w ⟨hs, hw⟩)
    · exact hy w hs
  · rintro ⟨z, hx, hy⟩
    exact (hx.mono Set.inter_subset_left).trans (hy.mono Set.inter_subset_right)

theorem Circuit.surjective (c : Circuit) : Function.Surjective c := c.perm.surjective

theorem Carries.union (h : Carries s t c) (h' : Carries s' t' c) :
    Carries (s ∪ s') (t ∪ t') c := by
  intro x y
  rw [agree_union, h, h', agree_union]

theorem Carries.inter (h : Carries s t c) (h' : Carries s' t' c) :
    Carries (s ∩ s') (t ∩ t') c := by
  intro x y
  rw [agree_inter, agree_inter, c.surjective.exists]
  exact exists_congr fun _ => and_congr (@h _ _) (@h' _ _)

theorem carries_of_fixed (h : ∀ x, Agree s (c x) x) : Carries s s c :=
  fun _ _ => ⟨fun a => (h _).symm.trans (a.trans (h _)),
    fun a => (h _).trans (a.trans (h _).symm)⟩

namespace Moves

theorem carries (h : Moves s c) : Carries s s c :=
  fun _ _ => ⟨h.within_of_injective c.perm.injective, fun a => h.within a⟩

theorem carries_compl (h : Moves s c) : Carries sᶜ sᶜ c :=
  carries_of_fixed h.off

theorem one (s) : Moves s (1 : Circuit) := .id _

theorem mul (hb : Moves s b) (hc : Moves s c) : Moves s (b * c) :=
  hb.comp hc

theorem invCircuit (h : Moves s c) : Moves s (c⁻¹ : Circuit) :=
  Moves.inv (p := c.perm) h

theorem inter (hs : Moves s c) (ht : Moves t c) : Moves (s ∩ t) c := by
  refine ⟨fun x => ?_, fun _ _ h => ?_⟩
  · rw [Set.compl_inter, agree_union]
    exact ⟨hs.off x, ht.off x⟩
  · rwa [hs.carries.inter ht.carries]

theorem conjugate (hb : Moves s b) (hc : Carries s t c) (hc' : Carries sᶜ tᶜ c) :
    Moves t (c * b * c⁻¹) := by
  refine ⟨?_, fun _ _ h => ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := c.surjective x
    rw [Circuit.mul_apply, Circuit.inv_apply, Circuit.mul_apply, hc']
    exact hb.off y
  · rwa [hc.symm.trans (hb.carries.trans hc)]

/-- Circuits on disjoint blocks commute. -/
theorem commute (hb : Moves s b) (hc : Moves t c) (hst : Disjoint s t) : Commute b c := by
  have hc : Moves sᶜ c := hc.mono (Set.subset_compl_iff_disjoint_left.mpr hst)
  refine Circuit.ext fun x => ?_
  rw [Circuit.mul_apply, Circuit.mul_apply]
  have fix (x) : Agree s (c x) x := by simpa only [compl_compl] using hc.off x
  exact ((hb.within (fix x)).trans (fix _).symm).eq
    ((hb.off _).trans (hc.within (hb.off x).symm))

end Moves

variable {A B : Type} {p q : Place A} {r t' : Place B}

theorem Carries.exists_equiv (p : Place A) (q : Place B) (h : Carries p.wires q.wires c) :
    ∃ e : A ≃ B, ∀ x, q (c x) = e (p x) := by
  let f (a) := q (c (p.surj a).choose)
  have hf x : q (c x) = f (p x) := by
    unfold f
    rw [q.eq_iff, h, ← p.eq_iff, (p.surj _).choose_spec]
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, hf⟩
  · intro a b
    obtain ⟨x, rfl⟩ := p.surj a
    obtain ⟨y, rfl⟩ := p.surj b
    rw [← hf, ← hf, q.eq_iff, h, ← p.eq_iff]
    exact id
  · intro b
    obtain ⟨x, rfl⟩ := q.surj b
    obtain ⟨y, rfl⟩ := c.surjective x
    exact ⟨_, (hf y).symm⟩

namespace Place

theorem exists_trans (p : Place A) (q : Place B) (h : p.wires = q.wires) :
    ∃ e : A ≃ B, p.trans e = q := by
  obtain ⟨e, he⟩ := Carries.exists_equiv (c := 1) p q (h ▸ .one p.wires)
  exact ⟨e, Place.ext h (funext fun x => (he x).symm)⟩

theorem eq_gate (p : Place A) (e) (h : Moves p.wires c) (he : ∀ x, p (c x) = e (p x)) :
    c = p.gate e :=
  Circuit.ext fun x => Agree.eq (p.eq_iff.mp ((he x).trans (p.read_gate e x).symm))
    ((h.off x).trans ((p.moves_gate e).off x).symm)

theorem exists_gate (p : Place A) (h : Moves p.wires c) : ∃ e, p.gate e = c := by
  obtain ⟨e, he⟩ := h.carries.exists_equiv p p
  exact ⟨e, (p.eq_gate e h he).symm⟩

namespace Sends

theorem carries (h : p.Sends q c) : Carries p.wires q.wires c := by
  intro x y
  rw [← q.eq_iff, h.read, h.read, p.eq_iff]

theorem carries_compl (h : p.Sends q c) : Carries p.wiresᶜ q.wiresᶜ c :=
  fun _ _ => h.compl

theorem refl (p : Place A) : p.Sends p 1 := ⟨fun _ => rfl, Iff.rfl⟩

theorem trans {r} (h : p.Sends q b) (k : q.Sends r c) : p.Sends r (c * b) :=
  ⟨fun _ => (k.read _).trans (h.read _), k.compl.trans h.compl⟩

theorem symm (h : p.Sends q c) : q.Sends p c⁻¹ := by
  refine ⟨fun x => ?_, ?_⟩
  · rw [← h.read, Circuit.apply_inv]
  · exact fun {_ _} => @Carries.symm _ _ _ h.carries_compl _ _

theorem transEquiv (h : p.Sends q c) (e : A ≃ B) : (p.trans e).Sends (q.trans e) c :=
  ⟨fun x => congrArg e (h.read x), h.compl⟩

theorem prod (h : p.Sends q c) (k : r.Sends t' c) (h₁ h₂) :
    (p.prod r h₁).Sends (q.prod t' h₂) c := by
  refine ⟨fun x => Prod.ext (h.read x) (k.read x), ?_⟩
  intro x y
  rw [wires_prod, wires_prod, Set.compl_union, Set.compl_union,
    h.carries_compl.inter k.carries_compl]

theorem exists_complement {C : Type} (h : p.Sends q c) (hc : Moves s c)
    (r : Place B) (t : Place C)
    (hr : r.wires = s \ p.wires) (ht : t.wires = s \ q.wires) :
    ∃ e : B ≃ C, ∀ x, t (c x) = e (r x) :=
  Carries.exists_equiv _ _ (by rw [hr, ht]; exact hc.carries.inter h.carries_compl)

end Sends

theorem sends_self_iff (p : Place A) : p.Sends p c ↔ Moves p.wiresᶜ c := by
  constructor
  · intro h
    refine ⟨?_, fun _ _ => h.compl.mpr⟩
    rw [compl_compl]
    exact fun x => p.eq_iff.mp (h.read x)
  · intro h
    exact ⟨fun x => p.eq_iff.mpr (by simpa only [compl_compl] using h.off x),
      fun {x y} => @Moves.carries _ _ h x y⟩

theorem sends_gate (p : Place A) (e : Equiv.Perm A) : (p.trans e).Sends p (p.gate e) :=
  ⟨p.read_gate e, fun {x y} => @Moves.carries_compl _ _ (p.moves_gate e) x y⟩

end Place
end OAI.NumberTheory.Langlands.Mark
