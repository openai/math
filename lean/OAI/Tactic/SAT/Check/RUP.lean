module

public import OAI.Tactic.SAT.Check.DB

/-! # Proof system for monadic RUP -/

@[expose] public section
namespace OAI.Tactic.SAT.Check

open SIMD

variable {c : Config}

/-- Complement of a non-bottom atom (bottom stays bottom). -/
def negateAtom (a : Atom c) : Atom c :=
  (a.1, a.2 ^^^ 1#(c.bits))

/-- Clause `v` is available while deriving `u`. -/
structure Available (d : DB c) (t u v : Nat) : Prop where
  lt : v < d.size
  earlier : t ≤ v ∨ v < u
  active {k} : active c (d.desc.read u) k → active c (d.desc.read v) k

/--
Single-target RUP derivation. We are trying to prove clause `u`,
and are allowed to use earlier clauses and the external clauses
(indices at least `t`).

The conclusion is relative to denying the target clause. It is
either a contradiction (`none`), or that an atom is false.

Normally the conclusion is just at the slot of the denial. When
`free` holds, the conclusion applies to every slot; then only global
(or bottom) seeds are allowed, and one can use a goal clause for the
final contradiction.
-/
inductive RUP (d : DB c) (t u : Nat) (free : Prop) : Option (Atom c) → Prop
  | bottom {a : Atom c} (ha : a.1) : RUP d t u free (some a)
  | seed (i : Nat) (hi : i < d.rows) (hu : d.starts.group i = u)
      (hglobal : free → (d.atoms.read i).1 ∨ ¬ (d.atoms.read i).2.getLsbD 1) :
      RUP d t u free (some (d.atoms.read i))
  /-- Use an available clause. Provide premises (proof of falsity)
  for each atom unless its complement is what we are concluding false. -/
  | fire {out : Option (Atom c)} {v : Nat}
      (hv : Available d t u v)
      (goal : (d.desc.read v).2 → out = none ∧ free)
      (premises : ∀ i, i < d.rows → d.starts.group i = v →
        out ≠ some (negateAtom (d.atoms.read i)) →
        RUP d t u free (some (d.atoms.read i))) :
      RUP d t u free out

variable {d : DB c} {t u : Nat} {k : W} {M : Model}

private theorem rup_sound {free : Prop} (hc : c.WF)
    (ha : active c (d.desc.read u) k)
    (valid : ∀ v, Available d t u v → d.ValidAt k M v)
    (s₀ : M.Slot)
    (deny : ∀ i, i < d.rows → d.starts.group i = u → ¬ eval c M s₀ (d.atoms.read i))
    {out} (h : RUP d t u free out) :
    ∀ s : M.Slot, free ∨ s = s₀ → ∃ a, out = some a ∧ ¬ eval c M s a := by
  induction h with
  | bottom hb =>
    exact fun _ _ => ⟨_, rfl, fun h => Bool.eq_false_iff.mp h.1 hb⟩
  | seed i hi hu hglobal =>
    intro s hs
    refine ⟨_, rfl, fun h => deny i hi hu ?_⟩
    rcases hs with hf | rfl
    · have hn := (hglobal hf).resolve_left (Bool.eq_false_iff.mp h.1)
      refine ⟨h.1, M.constancy _ _ _ ?_ h.2⟩
      rw [Config.local_setWidth]
      exact Bool.eq_false_iff.mpr hn
    · exact h
  | @fire out v hv goal _ ih =>
    have hit (s : M.Slot) (hs : free ∨ s = s₀)
        (h : ∃ i, i < d.rows ∧ d.starts.group i = v ∧ eval c M s (d.atoms.read i)) :
        ∃ a, out = some a ∧ ¬ eval c M s a := by
      obtain ⟨i, hi, hg, he⟩ := h
      by_cases hout : out = some (negateAtom (d.atoms.read i))
      · refine ⟨_, hout, ?_⟩
        simp only [eval, negateAtom, Config.flip_setWidth hc, M.neg]
        exact fun hn => hn.2 he.2
      · obtain ⟨_, heq, hn⟩ := ih i hi hg hout s hs
        exact (hn (Option.some.inj heq ▸ he)).elim
    have h := valid v hv (hv.active ha)
    unfold quant at h
    split at h
    next hg =>
      obtain ⟨rfl, hf⟩ := goal hg
      obtain ⟨s, hs⟩ := h
      obtain ⟨_, heq, _⟩ := hit s (.inl hf) hs
      contradiction
    next => exact fun s hs => hit s hs (h s)

/-- Derive all targets by RUP. -/
theorem valid_of_rup (hc : c.WF)
    (ordinary : ∀ u, u < t → ¬ (d.desc.read u).2)
    (rup : ∀ u, u < t → ∃ free, RUP d t u free none)
    (valid : d.ValidFrom k M t) : d.Valid k M := by
  intro u hu
  induction u using Nat.strongRecOn with
  | ind u ih =>
    rcases Nat.lt_or_ge u t with hut | hut
    · intro ha
      rw [quant, ite_eq_right (ordinary _ hut)]
      intro s
      have earlier (v : Nat) (hv : Available d t u v) : d.ValidAt k M v :=
        hv.earlier.elim (fun h => valid _ h hv.lt) (fun h => ih _ h hv.lt)
      obtain ⟨_, hr⟩ := rup _ hut
      apply Classical.byContradiction
      intro hn
      obtain ⟨_, heq, _⟩ := rup_sound hc ha earlier s
        (fun i hi hg he => hn ⟨i, hi, hg, he⟩) hr s (.inr rfl)
      contradiction
    · exact valid u hut hu

end OAI.Tactic.SAT.Check
