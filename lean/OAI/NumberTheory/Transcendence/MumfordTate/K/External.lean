module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Expr

public import OAI.NumberTheory.Transcendence.MumfordTate.K.Written
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.CodecDefs
public import OAI.NumberTheory.Transcendence.Eff.StandardCode
public import OAI.NumberTheory.Transcendence.Eff.External

/-!
# External format for the level algorithms

Compile to computable functions. Poly printing follows the pattern of
`One/KZ/Coverage`'s BaseIO.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.K

open Groups Groups.RSys
open KZ.Relations Effective
open scoped KZScope

attribute [local instance] fieldRep

set_option synthInstance.maxSize 1000

variable [KZCodec]

@[local effect] lemma decoding : Eff decodePF := by
  eff_intro c
  eff_obtain z hz := KZCodec.readPF c
  · eff
  rw [← hz]
  eff

def Valid (K : IntermediateField qbar ℂ) (c : PFCode) : Prop :=
  decodePF c = some (coeff K c : ℂ)

variable [KZAPI]

lemma printCoeff :
    Can (ALL K : IntermediateField qbar ℂ,
      INPUT z : K, FIND c, coeff K c = z ∧ Valid K c) := by
  eff_intro K (z,e)
  have hz : (z : ℂ) ∈ KZ.periodField := (KZAPI.frac _).mp e.can
  eff_obtain c hc := KZCodec.writePF ⟨_, hz⟩
  · eff_apply e
  change decodePF c = some (z : ℂ) at hc
  eff_use c
  · eff
  · simp [Valid, coeff, hc]

lemma printPoly : Can (ALL (K : IntermediateField qbar ℂ) (n : ℕ),
    INPUT ps : List (MvPolynomial (Fin n) K),
    FIND l : List (PolyCode PFCode),
      (∀ a ∈ l, ∀ t ∈ a, Valid K t.2) ∧ l.map (decodePoly (coeff K) n) = ps) := by
  eff_intro K n
  eff_list_induction p ps ih
  · eff_use []
    · eff
    · simp
  eff_obtain l hl := ih
  eff_obtain a ha := can_encodePoly_good _ _ (coeff K) (Valid K) n p
  · eff_apply printCoeff
  · eff
  eff_use a :: l
  · eff
  · rw [List.map_cons, ha.1, hl.2, and_iff_left rfl, List.forall_mem_cons]
    exact ⟨fun t ht => (ha.2 t ht).1, hl.1⟩

def RelOutput (p : Pred qbar HT) (c : ℕ) (xo yo : Option (List ℂ))
    (out : Option (List (PolyCode PFCode))) : Prop :=
  match xo, yo with
  | some x, some y => ∃ l, out = some l ∧ GeneratesRelations (ground p c y) x l
  | _, _ => out = none

def LevelOutput (p : Pred qbar HT) (xo : Option ℂ) (out : Option (ℕ × Bool)) : Prop :=
  match xo with
  | none => out = none
  | some x => ∃ cb, out = some cb ∧ LevelSpec p x cb

theorem Internal.algorithms {p : Pred qbar HT} (h : Internal p)
    (he : p.periodField = KZ.periodField) (hc : PFCoverage) :
    Algorithms p where
  field_eq := he
  coverage := hc
  relations := by
    have e : Can (INPUT c xo yo, FIND out, RelOutput p c xo yo out) := by
      eff_intro c xo yo
      eff_destruct! xo with [] [x]
      · eff_use none
        · eff
        · cases yo <;> rfl
      eff_destruct! yo with [] [y]
      · eff_use none
        · eff
        · rfl
      eff_obtain ps hp := (h.rel) c x y
      · eff
      · eff
      · eff
      eff_obtain l hl := printPoly _ _ ps
      · eff
      eff_use some l
      · eff
      · exact ⟨_, rfl, hl.1, hl.2.symm ▸ hp⟩
    have a : Can (INPUT i : ℕ × List PFCode × List PFCode, FIND out,
        RelOutput p i.1 (i.2.1.mapM decodePF) (i.2.2.mapM decodePF) out) := by
      eff_intro i
      eff_apply e <;> eff
    obtain ⟨f,hf,hs⟩ := can_iff_computable.mp a
    exact ⟨f, hf, fun c xs ys => hs (c,xs,ys)⟩
  level := by
    have e : Can (INPUT xo, FIND out, LevelOutput p xo out) := by
      eff_intro xo
      eff_destruct! xo with [] [x]
      · eff_use none
        · eff
        · rfl
      eff_obtain cb hc := (h.level) x
      · eff
      eff_use some cb
      · eff
      · exact ⟨_, rfl, hc⟩
    have a : Can (INPUT z, FIND out, LevelOutput p (decodePF z) out) := by
      eff_intro z
      eff_apply e
      eff
    exact can_iff_computable.mp a

end OAI.NumberTheory.Transcendence.MumfordTate.K
