module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Catch
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Ring

/-! # Ordinary (non-fractional) carries -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Emission PIT Supply Cache

section id

theorem resolves_id {G : Graph} {C : Type} [SmallCategory C] [Preadditive C] (X : G.Rep C) :
    X.Resolves (.id G) where
  cover i := ⟨i,Iso.refl _,.id _⟩
  full := fun h => h

theorem fixture_id {I : Type} {M : Machine I} (G : Grove M)
    {C : Type} [SmallCategory C] [Preadditive C] (X : G.graph.Rep C) :
    Fixture G X (.id _) :=
  ⟨resolves_id _, fun v => ⟨v,.refl _⟩⟩

end id

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J}
variable {x : Years K S} {y : Years K T} {U : UFrame I} {V : UFrame J}
variable {F : Face} {m : S.Records} {n : T.Records}

variable {α : house x U F m ⟶ house y V F n}

structure Linked (α : house x U F m ⟶ house y V F n)
    (f : (net x U F m).Map (net y V F n)) : Prop where
  reach : Reach α
  carries : Nonempty ((pos x U F m).post α.h ≅ (pos y V F n).pre f)
  width (v) : v.val.width = (f.obj v).val.width

section

variable {G : Graph}

abbrev plain (l : G.Map (net x U F m)) (r : G.Map (net y V F n)) :
    Wing (net x U F m) (net y V F n) where
  core := G
  left := l
  right := r.obj
  peg _ := rest y V F n _
  tip := r.map

def plainCarries {l : G.Map (net x U F m)} {r : G.Map (net y V F n)}
    (h : Quiet y V F n)
    (i : ((pos x U F m).post α.h).pre l ≅ (pos y V F n).pre r) :
    (plain l r).Carries ((pos x U F m).post α.h) (pos y V F n) where
  iso v := Graph.Rep.isoAt i v
  isIso _ := by
    change IsIso ((pos y V F n).map (rest ..))
    rw [h]
    infer_instance
  commute {v _} e := by
    erw [h (r.obj v), Category.id_comp,
      ← cancel_epi (Graph.Rep.isoAt i v).hom, Iso.hom_inv_id_assoc]
    exact i.hom.naturality e

end

variable {f : (net x U F m).Map (net y V F n)}

theorem Linked.crosses (e : Linked α f) (h : Quiet y V F n) :
    Crosses α (plain (.id _) f) :=
  ⟨fixture_id ..,⟨plainCarries h e.carries.some⟩,e.width⟩

theorem Linked.turn (e : Linked α f) {β : house y V F n ⟶ house x U F m}
    (i : α ≫ β = 𝟙 _) (h : Quiet x U F m) (w : Fixture _ (pos y V F n) f) :
    Crosses β (plain f (.id _)) := by
  refine ⟨w,⟨plainCarries h ?_⟩,fun v => (e.width v).symm⟩
  let c : α.h ⋙ β.h ≅ 𝟭 _ :=
    (α.hComp β).symm ≪≫ eqToIso (congrArg DMap.h i) ≪≫ DMap.hId _
  exact Graph.Rep.isoPost e.carries.some.symm β.h ≪≫ (pos x U F m).postIso c

open Probe

variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}
variable {H : Heart}
variable {a : Pole x U F m d s H} {b : Pole y V F n d s H}

theorem Linked.audible [PricingAPI] [PrismLaw]
    (e : Linked α f) (sy : Sunny s) (hx : Powered x U F m) (hy : Powered y V F n)
    (pa : a.Lit) (pb : b.Lit)
    (z : (straight f).Yoke a.log b.log) :
    Audible α (Contact.yoke (R := a.log) (S := b.log) (.id _) (.id _) z) :=
  audible_yoke (a := a) (b := b) (α := α) (u := .id _) (v := .id _) sy hx hy pa pb e.reach (resolves_id _) (straight_full f)
    z (straight_carry f e.carries.some)

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
