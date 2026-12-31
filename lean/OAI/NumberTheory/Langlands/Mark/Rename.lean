module

public import OAI.NumberTheory.Langlands.Mark.Exists
public import OAI.NumberTheory.Langlands.Mark.Action
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Support

/-!
# Renaming markers

Circuits carry the conjugation action of wire permutations.
Finite permutations act themselves by circuits.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Mark

open ArithmeticIntersections.Packet
open scoped Pointwise

/-! ## Finitary approximation -/

theorem exists_swap {x y : Wire} (h : x.tag = y.tag) :
    ∃ g : Sym, g • x = y ∧ ∀ z, z ≠ x → z ≠ y → g • z = z := by
  classical
  refine ⟨fun t => if t = x.tag then Equiv.swap x.copy y.copy else 1,
    Wire.ext h ?_, fun z hx hy => Wire.ext rfl ?_⟩
  · simp [smul_wire_copy]
  · rw [smul_wire_copy]
    split
    next e =>
      exact Equiv.swap_apply_of_ne_of_ne
        (fun c => hx (Wire.ext e c)) (fun c => hy (Wire.ext (e.trans h) c))
    next => rfl

theorem exists_finitary {s : Set Wire} (hs : s.Finite) (g : Sym) :
    ∃ k : Sym, (∀ w ∈ s, k • w = g • w) ∧ (∀ w, w ∉ s ∪ g • s → k • w = w) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, fun _ h => h.elim, fun _ _ => rfl⟩
  | @insert x s hx _ ih =>
    obtain ⟨k, hk, hk'⟩ := ih
    obtain ⟨l, hl, hl'⟩ := exists_swap (x := k • x) (y := g • x) rfl
    refine ⟨l * k, ?_, fun w hw => ?_⟩
    · rintro w (rfl | hw)
      · exact hl
      · have h : w ≠ x := by rintro rfl; exact hx hw
        rw [mul_smul, hl' _ ((MulAction.injective k).ne h), hk w hw]
        rw [hk w hw]
        exact (MulAction.injective g).ne h
    · have e : k • w = w := hk' w fun h => hw
        (Set.union_subset_union (Set.subset_insert ..)
          (Set.image_mono (Set.subset_insert ..)) h)
      rw [mul_smul, e]
      apply hl'
      · rw [← e]
        exact (MulAction.injective k).ne (fun h => hw (Or.inl (Or.inl h)))
      · exact fun h => hw (Or.inr ⟨x, Set.mem_insert .., h.symm⟩)

/-! ## Action of Sym -/

variable {s : Set Wire} {g : Sym} {c : Circuit}

theorem agree_of_fix (hg : ∀ w ∈ s, g • w = w) (x : Config) : Agree s (g • x) x := by
  intro w hw
  rw [smul_config_apply]
  exact Fin.ext (congrArg (fun w => (x w).val) (inv_smul_eq_iff.mpr (hg w hw).symm))

theorem moves_smul (hg : ∀ w, w ∉ s → g • w = w) : Moves s (fun x => g • x) := by
  have e := supports_self sᶜ g hg
  rw [Set.smul_set_compl, compl_inj_iff] at e
  refine ⟨agree_of_fix hg, fun _ _ h => ?_⟩
  rw [← e, agree_smul_iff, inv_smul_smul, inv_smul_smul]
  exact h

/-- Finitary permutation as a circuit. -/
def renameCircuit (hs : s.Finite) (hg : ∀ w, w ∉ s → g • w = w) : Circuit :=
  .mk (MulAction.toPerm g) hs (moves_smul hg)

theorem renameCircuit_apply (hs : s.Finite) (hg : ∀ w, w ∉ s → g • w = w) (x) :
    renameCircuit hs hg x = g • x := rfl

theorem moves_renameCircuit (hs : s.Finite) (hg : ∀ w, w ∉ s → g • w = w) :
    Moves s (renameCircuit hs hg) := moves_smul hg

theorem Place.sends_rename {A} (p : Place A) (hs : s.Finite) (hg : ∀ w, w ∉ s → g • w = w) :
    p.Sends (g • p) (renameCircuit hs hg) := by
  constructor
  · intro x; rw [smul_apply, renameCircuit_apply, inv_smul_smul]
  · intro x y
    rw [wires_smul, ← Set.smul_set_compl, agree_smul_iff,
      renameCircuit_apply, renameCircuit_apply, inv_smul_smul, inv_smul_smul]

theorem moves_conj (hc : Moves s c) (g : Sym) :
    Moves (g • s) (fun x => g • c (g⁻¹ • x)) := by
  constructor
  · intro x
    rw [← Set.smul_set_compl, agree_smul_iff, inv_smul_smul]
    exact hc.off _
  · intro x y
    rw [agree_smul_iff, agree_smul_iff, inv_smul_smul, inv_smul_smul]
    exact fun h => hc.within h

/-- Conjugation. -/
instance circuitSMul : SMul Sym Circuit where
  smul g c := ⟨MulAction.toPerm g * c.perm * (MulAction.toPerm g)⁻¹, by
    obtain ⟨s, hs, hc⟩ := c.exists_moves
    exact ⟨g • s, hs.image _, moves_conj hc g⟩⟩

theorem Circuit.smul_apply (g : Sym) (c : Circuit) (x) :
    (g • c) x = g • c (g⁻¹ • x) := rfl

instance : MulAction Sym Circuit where
  one_smul c := Circuit.ext fun _ => by rw [Circuit.smul_apply, inv_one, one_smul, one_smul]
  mul_smul g k c := Circuit.ext fun _ => by
    simp only [Circuit.smul_apply, mul_inv_rev, mul_smul]

theorem Moves.smul (hc : Moves s c) (g : Sym) : Moves (g • s) (g • c : Circuit) :=
  moves_conj hc g

theorem Moves.supports (hc : Moves s c) : Supports s c := by
  intro g hg
  have k := hc.smul g
  rw [supports_self s g hg] at k
  refine Circuit.ext fun x => Agree.eq ?_ ((k.off x).trans (hc.off x).symm)
  rw [Circuit.smul_apply]
  exact (agree_of_fix hg _).trans (hc.within (agree_of_fix
    (fun w hw => inv_smul_eq_iff.mpr (hg w hw).symm) x))

theorem smul_circuit_smul {X : Type*} [MulAction Sym X] [MulAction Circuit X] [Compatible X]
    (g : Sym) (c : Circuit) (x : X) : g • c • x = (g • c) • g • x :=
  Compatible.conj _ _ _ (fun q => by rw [Circuit.smul_apply, inv_smul_smul]) x

namespace Place

variable {A : Type}

theorem Sends.smul {p q : Place A} (h : p.Sends q c) (g : Sym) :
    (g • p).Sends (g • q) (g • c) := by
  constructor
  · intro x
    rw [smul_apply, smul_apply, Circuit.smul_apply, inv_smul_smul, h.read]
  · intro x y
    simp only [wires_smul, ← Set.smul_set_compl, agree_smul_iff, Circuit.smul_apply,
      inv_smul_smul, h.compl]

theorem smul_gate (g : Sym) (p : Place A) (e) : g • p.gate e = (g • p).gate e := by
  refine eq_gate _ _ ((p.moves_gate e).smul g) (fun x => ?_)
  rw [smul_apply, Circuit.smul_apply, inv_smul_smul, read_gate, smul_apply]

theorem supports (p : Place A) : Supports p.wires p := by
  intro g hg
  exact Place.ext (supports_self p.wires g hg) (funext fun x =>
    p.eq_iff.mpr (agree_of_fix (fun w hw => inv_smul_eq_iff.mpr (hg w hw).symm) x))

end Place
end OAI.NumberTheory.Langlands.Mark
