module

public import OAI.NumberTheory.Langlands.SurfacePort
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Port factorization

Re-read a port with adjusted write operation, away from another port.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Port

variable {A B C D E : Alphabet}

/-- The reading skips the write operations of another port. -/
def Off (p : Port A C) (q : Port B C) : Prop :=
  ∀ x b, p.get (q.put x b) = p.get x

theorem Apart.off {p : Port A C} {q : Port B C} (h : p.Apart q) :
    p.Off q := h.get

theorem Off.post {p : Port A C} {q : Port B C} (h : p.Off q) (r : Port C D) :
    (p.trans r).Off (q.trans r) := fun _ _ => by simp only [get_trans, put_trans, get_put]; exact h ..

/-- A function on a finite set can serve as a port reading iff it has equal fibers. -/
theorem exists_port_iff_card (f : B → A) :
    (∃ p : Port A B, p.get = f) ↔
      ∀ a a', Nat.card {b // f b = a} = Nat.card {b // f b = a'} := by
  constructor
  · rintro ⟨p, rfl⟩ a a'
    apply Nat.card_congr
    exact
      { toFun := fun b => ⟨p.put b a', get_put ..⟩
        invFun := fun b => ⟨p.put b a, get_put ..⟩
        left_inv := fun b => Subtype.ext (show p.put (p.put b a') a = b by
          rw [put_put]; convert put_get p _; exact b.2.symm)
        right_inv := fun b => Subtype.ext (show p.put (p.put b a) a' = b by
          rw [put_put]; convert put_get p _; exact b.2.symm) }
  · intro h
    obtain ⟨a₀⟩ := (inferInstance : Nonempty A)

    let e (a) : {b // f b = a} ≃ {b // f b = a₀} := by
      classical
      letI := Fintype.ofFinite B
      apply Fintype.equivOfCardEq
      simpa only [Nat.card_eq_fintype_card] using h a a₀
    let g := (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans
      (Equiv.sigmaEquivProd ..))
    refine ⟨{
      get := fun x => (g x).1
      put := fun x a => g.symm (a, (g x).2)
      get_put := fun _ _ => by simp
      put_get := fun _ => by simp
      put_put := fun _ _ _ => by simp
    }, rfl⟩

/-- Inner reading along a port. -/
theorem factor_get (p : Port A C) (q : Port B C)
    (h : ∀ x y, q.get x = q.get y → p.get x = p.get y) :
    ∃ r : Port A B, (r.trans q).get = p.get := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty C)
  let f (b) := p.get (q.put x₀ b)
  have fac (x) : f (q.get x) = p.get x := h _ _ (get_put ..)
  suffices ∃ r : Port A B, r.get = f by
    obtain ⟨r, hr⟩ := this
    exact ⟨r, funext fun x => by rw [get_trans, hr, fac]⟩
  obtain ⟨D, g, hg⟩ := q.exists_gate
  have card (a) : Nat.card {x // p.get x = a} = Nat.card {b // f b = a} * Nat.card D := by
    rw [← Nat.card_prod]
    apply Nat.card_congr
    have eq (x) : f (g.symm x).1 = p.get x :=
      (congrArg f (congrArg (fun q => q.get x) hg)).trans (fac x)
    exact {
      toFun := fun x => (⟨_, (eq _).trans x.2⟩, (g.symm x).2)
      invFun := fun s => ⟨g (s.1, s.2), by rw [← eq, g.symm_apply_apply]; exact s.1.2⟩
      left_inv := fun x => Subtype.ext (g.apply_symm_apply _)
      right_inv := fun s => by
        apply Prod.ext
        · exact Subtype.ext (congrArg Prod.fst (g.symm_apply_apply _))
        · exact congrArg (fun x : B.prod D => x.2) (g.symm_apply_apply _) }

  rw [exists_port_iff_card]
  intro a b
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos
    ((card a).symm.trans ((((exists_port_iff_card _).mp ⟨p, rfl⟩) a b).trans (card b)))

theorem Off.remake {p : Port A C} {q : Port B C} (h : p.Off q) :
    ∃ r : Port A C, r.get = p.get ∧ r.Apart q := by
  obtain ⟨D, g, rfl⟩ := q.exists_gate
  obtain ⟨r, hr⟩ := p.factor_get ((right B D).trans g.port) (by
    intro x y hxy
    simp only [get_trans, get_right, get_port] at hxy
    rw [← h x (g.symm y).1, put_trans, put_port, put_left, get_port, hxy]
    exact congrArg _ (g.apply_symm_apply y))
  exact ⟨_, hr, (((apart B D).post g.port).symm.pre_left r)⟩

/-- Criterion for factoring one port inside another. -/
theorem factor_put (p : Port A C) (q : Port B C)
    (h : ∀ x y b a, p.put (q.put x b) a = q.put x (q.get (p.put (q.put y b) a))) :
    ∃ r : Port A B, r.trans q = p := by
  obtain ⟨x⟩ := (inferInstance : Nonempty C)
  let r : Port A B := {
    get b := p.get (q.put x b)
    put b a := q.get (p.put (q.put x b) a)
    get_put b a := by rw [← h, get_put]
    put_get b := by rw [put_get, get_put]
    put_put b a a' := by rw [← h, put_put] }
  refine ⟨r, ext (fun y a => ?_)⟩
  exact ((h y x (q.get y) a).symm.trans (by rw [put_get]))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Port
