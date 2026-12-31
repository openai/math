module

public import OAI.NumberTheory.Langlands.ULPlan.Fun

/-! # Double raw arrows in an iterated measured ultralimit -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open Filter
open scoped Ac ENNReal Topology

/-- Two arrows admit a common raw right roof. -/
theorem pair_roof {ι : Type*} {W : UFrame ι} {D : ι → Ac} [∀ i, Abel (D i)]
    (R : ULPlan W D) [Serre.Available] {A B C : R.cat} (f : Mor A B) (g : Mor A C) :
    ∃ (A' : R.cat) (s : Mor A' A) (f' : ∀ i, Mor (A'.rep i) (B.rep i))
      (g' : ∀ i, Mor (A'.rep i) (C.rep i)),
      s.IsIso ∧ s ≫ₐ f = R.map A' B f' ∧ s ≫ₐ g = R.map A' C g' := by
  obtain ⟨A', s, h, hs, e⟩ := R.roof (bip.lift f g)
  refine ⟨A', _, fun i => h i ≫ₐ bip.fst, fun i => h i ≫ₐ bip.snd, hs, ?_, ?_⟩
  · rw [map_seq _ _ (bip B C), ← e, Mor.seq_assoc, map_fst, bip.lift_fst]
  · rw [map_seq _ _ (bip B C), ← e, Mor.seq_assoc, map_snd, bip.lift_snd]


universe u v w

variable {I : Type u} {J : I → Type v} {U : UFrame I} {V : ∀ i, UFrame (J i)}
variable {C : ∀ i, J i → Ac.{w}} [∀ i j, Abel (C i j)]
variable (P : ∀ i, ULPlan (V i) (C i))
variable [Serre.Available.{max v w}]
variable (Q : ULPlan U (fun i => (P i).cat))
variable [Serre.Available.{max u v w}]

variable (X Y : Q.cat)

/-- An arrow from a doubly indexed raw family of arrows. -/
def double (f : ∀ i j, Mor ((X.rep i).rep j) ((Y.rep i).rep j)) : Mor X Y :=
  Q.map X Y fun i => (P i).map (X.rep i) (Y.rep i) (f i)

/-- A subobject from a doubly indexed raw family of subobjects. -/
def doubleSub (s : ∀ i j, Sb ((X.rep i).rep j)) : Sb X :=
  Q.sub X fun i => (P i).sub (X.rep i) (s i)

theorem doubleSub_surjective : Function.Surjective (Q.doubleSub P X) := by
  intro S
  obtain ⟨s, rfl⟩ := Q.sub_surjective X S
  choose t ht using fun i => (P i).sub_surjective _ (s i)
  exact ⟨t, Q.sub_congr X ht⟩

variable {X Y}

theorem double_roof (g : Mor X Y) :
    ∃ (Z : Q.cat) (s : ∀ i j, Mor ((Z.rep i).rep j) ((X.rep i).rep j))
      (f : ∀ i j, Mor ((Z.rep i).rep j) ((Y.rep i).rep j)),
      (Q.double P Z X s).IsIso ∧ Q.double P Z X s ≫ₐ g = Q.double P Z Y f := by
  obtain ⟨A, a, b, ha, e⟩ := Q.roof g
  choose z t s f ht e₁ e₂ using fun i => (P i).pair_roof (a i) (b i)
  let Z := Q.obj z (Q.ok_monic t (fun i => (ht i).monic) (Q.ok_rep A))
  have eZ : Q.map Z A t ≫ₐ Q.map A X a = Q.double P Z X s := by
    rw [← map_seq]
    exact Q.map_congr Z X e₁
  refine ⟨Z, s, f, ?_, ?_⟩
  · rw [← eZ]
    exact (Q.map_isIso Z A (Eventually.of_forall ht)).seq ha
  · rw [← eZ, Mor.seq_assoc, e, ← map_seq]
    exact Q.map_congr Z Y e₂

/-- To test naturality, test on double raw arrows. -/
theorem double_natural {D : Ac} (F G : AF Q.cat D) (α : ∀ X, Mor (F X) (G X))
    (h : ∀ X Y f, F.map (Q.double P X Y f) ≫ₐ α Y = α X ≫ₐ G.map (Q.double P X Y f))
    (g : Mor X Y) : F.map g ≫ₐ α Y = α X ≫ₐ G.map g := by
  obtain ⟨W, s, f, hs, he⟩ := Q.double_roof P g
  apply (F.map_isIso hs).cancel_left.mp
  rw [← Mor.seq_assoc, ← AF.map_seq, he, h, ← he, AF.map_seq,
    ← Mor.seq_assoc, ← h, Mor.seq_assoc]

variable {D : Ac}

/-- To prove strict equality of functors, test on double raw arrows. Particularly
useful with definitionally equal object maps. -/
theorem double_fun_ext {F G : AF Q.cat D} (obj : ∀ X, F X = G X)
    (map : ∀ X Y f, HEq (F.map (Q.double P X Y f)) (G.map (Q.double P X Y f))) : F = G := by
  obtain ⟨b, f, i, m, a⟩ := F
  obtain ⟨b', g, j, n, c⟩ := G
  have e : b = b' := funext obj
  subst b'
  have e : @f = @g := by
    funext X Y u
    let F : AF Q.cat D := ⟨b, f, i, m, a⟩
    let G : AF Q.cat D := ⟨b, g, j, n, c⟩
    have h : f u ≫ₐ aid _ = aid _ ≫ₐ g u := by
      refine Q.double_natural P F G (fun X => aid (b X)) ?_ u
      intro X Y v
      change f _ ≫ₐ aid _ = aid _ ≫ₐ g _
      rw [Mor.aid_seq, Mor.seq_aid]
      exact eq_of_heq (map X Y v)
    simpa using h
  subst g
  rfl

end OAI.NumberTheory.Langlands.ULPlan
