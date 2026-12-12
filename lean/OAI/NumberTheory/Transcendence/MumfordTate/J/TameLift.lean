module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameSpec

/-!
# Lifting the tame tuple through a central cover

Assuming a lift of the initial cocharacter, we lift conjugation and use
Frobenius to move around the tuple. Commutation and cycling lift by uniqueness.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Tame

open Matrix

variable {n : Type} [DecidableEq n] [Fintype n]
variable {G : Model n} {c : Cover G}

section
variable {k : Type} [Field k] [IsAlgClosed k]
variable (iso : c.Isogeny k)

include iso

private lemma unique_lift {α β : kˣ →* GL (Fin c.m) k}
    (ha : ∀ s, α s ∈ c.H.pts k) (hb : ∀ s, β s ∈ c.H.pts k)
    (h : ∀ s, c.q (α s) = c.q (β s)) (s : kˣ) :
    α s = β s := by
  let Z : Subgroup (GL (Fin c.m) k) := {
    carrier := c.Z k
    one_mem' := ⟨iso.source.one_mem, iso.q_one⟩
    mul_mem' := fun {x y} hx hy => ⟨iso.source.mul_mem hx.1 hy.1, by
      rw [iso.q_mul hx.1 hy.1, hx.2, hy.2, mul_one]⟩
    inv_mem' := fun {x} hx => ⟨iso.source.inv_mem hx.1, by rw [iso.q_inv hx.1, hx.2, inv_one]⟩
  }
  have : Finite Z := iso.finite.to_subtype
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq s.val (Nat.card_pos (α := Z))
  have hx' : x ≠ 0 := by
    rintro rfl
    rw [zero_pow Nat.card_pos.ne'] at hx
    exact s.ne_zero hx.symm
  let t := Units.mk0 x hx'
  let z := α t * (β t)⁻¹
  have hz : z ∈ Z := ⟨iso.source.mul_mem (ha _) (iso.source.inv_mem (hb _)), by
    rw [iso.q_mul (ha _) (iso.source.inv_mem (hb _)), iso.q_inv (hb _), h, mul_inv_cancel]⟩
  have he : z ^ Nat.card Z = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := (⟨z, hz⟩ : Z)))
  rw [← show t ^ Nat.card Z = s from Units.ext hx, map_pow, map_pow,
    show α t = z * β t by simp [z], (iso.central hz (hb _)).mul_pow, he, one_mul]

private lemma commute_lift (α : Cochar (Fin c.m) k) (ha : ∀ s, α.hom s ∈ c.H.pts k)
    (y) (hy : y ∈ c.H.pts k) (h : ∀ s, Commute (c.q y) (c.q (α.hom s))) (s) :
    Commute y (α.hom s) := by
  suffices (α.conj y).hom s = α.hom s by
    rwa [Cochar.conj_hom, mul_inv_eq_iff_eq_mul] at this
  apply unique_lift iso _ ha
  · intro t
    rw [Cochar.conj_hom, iso.q_mul (iso.source.mul_mem hy (ha _)) (iso.source.inv_mem hy),
      iso.q_mul hy (ha _), iso.q_inv hy, (h _).eq, mul_inv_cancel_right]
  · intro t
    rw [Cochar.conj_hom]
    exact iso.source.mul_mem (iso.source.mul_mem hy (ha _)) (iso.source.inv_mem hy)

end

variable (p : Nat.Primes)

/-- A tuple downstairs, specified up to conjugation as in the tame statement. -/
structure Below (G : Model n) (p : Nat.Primes) (b : ℕ) (I : Subgroup (GL n (kbar p)))
    (μ ν : Cochar n (kbar p)) : Prop where
  conj : ∃ y ∈ G.pts (kbar p), (μ.conj y).hom = ν.hom
  commute : ν.FrCommute p.val
  period : (ν.fr p.val b).hom = ν.hom
  prod_inertia (x) : x ^ p.val ^ b = x → ν.frProd p.val b x ∈ I
  generate (s) : s ∈ I → ∃ x, x ^ p.val ^ b = x ∧
    ∃ t ∈ I, s = ν.frProd p.val b x * t ∧ ∃ k : ℕ, t ^ p.val ^ k = 1

variable {p} [IsAlgClosed (kbar p)] {b : ℕ} {I : Subgroup (GL n (kbar p))}
variable {μ ν : Cochar n (kbar p)}

theorem Below.lift (h : Below G p b I μ ν)
    (iso : c.Isogeny (kbar p))
    (μ' : Cochar (Fin c.m) (kbar p))
    (hm : ∀ x, μ'.hom x ∈ c.H.pts (kbar p))
    (hl : ∀ x, c.q (μ'.hom x) = μ.hom x) :
    ∃ y ∈ c.H.pts (kbar p), TameTuple c p b I (μ'.conj y) := by
  obtain ⟨z, hz, e⟩ := h.conj
  obtain ⟨y, hy, rfl⟩ := iso.surj hz
  let ν' := μ'.conj y
  have hm0 (x) : ν'.hom x ∈ c.H.pts (kbar p) := by
    rw [Cochar.conj_hom]
    exact iso.source.mul_mem (iso.source.mul_mem hy (hm _)) (iso.source.inv_mem hy)
  have hl0 (x) : c.q (ν'.hom x) = ν.hom x := by
    rw [Cochar.conj_hom, ← e, Cochar.conj_hom,
      iso.q_mul (iso.source.mul_mem hy (hm _)) (iso.source.inv_mem hy),
      iso.q_mul hy (hm _), iso.q_inv hy, hl]
  have hm' (i x) : (ν'.fr p.val i).hom x ∈ c.H.pts (kbar p) := by
    obtain ⟨x, rfl⟩ := Cochar.pow_surj p.val i x
    rw [Cochar.fr_hom_pow]
    exact c.H.map_mem _ (hm0 x)

  have hl' (i x) : c.q ((ν'.fr p.val i).hom x) = (ν.fr p.val i).hom x := by
    obtain ⟨x, rfl⟩ := Cochar.pow_surj p.val i x
    rw [Cochar.fr_hom_pow, Cochar.fr_hom_pow, iso.q_map _ (hm0 x), hl0]
  have hp (i x) : ν'.frProd p.val i x ∈ c.H.pts (kbar p) := by
    induction i with
    | zero => exact iso.source.one_mem
    | succ i ih =>
      rw [Cochar.frProd_succ]
      exact iso.source.mul_mem ih (hm' _ _)
  have he (i x) : c.q (ν'.frProd p.val i x) = ν.frProd p.val i x := by
    induction i with
    | zero => exact iso.q_one
    | succ i ih =>
      rw [Cochar.frProd_succ, Cochar.frProd_succ, iso.q_mul (hp _ _) (hm' _ _), ih, hl']
  refine ⟨y, hy, ?_⟩
  change TameTuple c p b I ν'
  exact {
    commute := by
      intro i j s t
      exact commute_lift iso _ (hm' j) _ (hm' i s)
        (by intro u; rw [hl', hl']; exact h.commute ..) t
    period := MonoidHom.ext (unique_lift iso (hm' b) hm0 (by
      intro s; rw [hl', hl0, h.period]))
    mem := hm'
    prod_mem := hp b
    prod_inertia := fun x hx => by rw [he]; exact h.prod_inertia x hx
    generate := fun s hs => by simpa only [he] using h.generate s hs
  }

end OAI.NumberTheory.Transcendence.MumfordTate.J.Tame
