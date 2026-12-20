module
public import OAI.NumberTheory.RankCircuits.XL.Patch.Entropy
public import OAI.NumberTheory.RankCircuits.XL.Patch.Garden

/-!
A chart algebra acting on a garden.
-/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.XL.Patch

open Nat (Primes)
open Module (End)
open Gal North Iw Auto

noncomputable section
variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
variable {a : Anchor p}
variable {tr : GQ → End ℤ_[p] H}
variable (s : Finset (Packet a))

/-- The algebra of script values on a sample. -/
def pages : Script p →ₐ[ℤ_[p]] (s → QL p) :=
  AlgHom.pi (fun Z => page Z.val)

def Pages := (pages s).range

def atom (g : GQ) : Script p := FreeAlgebra.ι _ g

theorem pages_apply (f) (Z) : pages s f Z = page Z.val f := rfl

theorem pages_atom (g : GQ) :
    pages s (atom g) = fun Z => Z.val.tr g :=
  funext fun _ => FreeAlgebra.lift_ι_apply ..

theorem play_atom (g : GQ) : play tr (atom g) = tr g :=
  FreeAlgebra.lift_ι_apply ..

theorem Pages_le {D : Subalgebra ℤ_[p] (s → QL p)} :
    Pages s ≤ D ↔ ∀ g, (fun Z : s => Z.val.tr g) ∈ D := by
  refine ⟨fun h g => h ⟨_, pages_atom s g⟩, ?_⟩
  rintro h _ ⟨f, rfl⟩
  change pages s f ∈ D
  induction f using FreeAlgebra.induction with
  | grade0 => rw [AlgHom.commutes]; exact D.algebraMap_mem _
  | grade1 g => exact (pages_atom s g).symm ▸ h g
  | add _ _ a b => rw [map_add]; exact D.add_mem a b
  | mul _ _ a b => rw [map_mul]; exact D.mul_mem a b

variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
variable {X : Submodule ℤ_[p] H} {B L r t : ℕ}

namespace Garden
variable {s} (g : Garden tr s X B L r t)
include g

theorem mono {s'} (h : s ⊆ s') : Garden tr s' X B L r t :=
  {g with support := fun _ hx => (g.support _ hx).mono h}

theorem nonempty : s.Nonempty := by
  have := g.fin
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp
    (lt_of_le_of_lt (Nat.one_le_pow _ _ p.property.pos) g.big)
  by_contra! h
  subst s
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  exact hx (Subtype.ext (g.support _ x.property).eq_zero)

/-- Any algebra mapping to Pages acts naturally. -/
private theorem representation (π : A →ₐ[ℤ_[p]] (s → QL p))
    (hπ : π.range ≤ Pages s) :
    ∃ act : A →ₐ[ℤ_[p]] End ℤ_[p] X,
      ∀ (a : A) (f : Script p), pages s f = π a →
        ∀ x : X, (act a x).val = play tr f x.val := by
  choose rep hr using show ∀ a, ∃ f, pages s f = π a from fun a => hπ ⟨a, rfl⟩
  let op (a : A) : End ℤ_[p] X :=
    (play tr (rep a)).restrict (fun _ hx => holds_play g.held _ hx)
  have run (a f) (e : pages s f = π a) (x) :
      (op a x).val = play tr f x.val :=
    (g.support _ x.property).rel (fun Z hZ => congrFun ((hr a).trans e.symm) ⟨Z, hZ⟩)
  refine ⟨{ toFun := op
            map_one' := ?_
            map_mul' := ?_
            map_zero' := ?_
            map_add' := ?_
            commutes' := ?_ }, run⟩
  · refine DFunLike.ext _ _ fun x => Subtype.ext ?_
    rw [run 1 1 (by simp), map_one]; rfl
  · intro a b
    refine DFunLike.ext _ _ fun x => Subtype.ext ?_
    rw [run _ (rep a * rep b) (by rw [map_mul, hr, hr, map_mul]), map_mul]; rfl
  · refine DFunLike.ext _ _ fun x => Subtype.ext ?_
    rw [run 0 0 (by simp), map_zero]; rfl
  · intro a b
    refine DFunLike.ext _ _ fun x => Subtype.ext ?_
    rw [run _ (rep a + rep b) (by rw [map_add, hr, hr, map_add]), map_add]; rfl
  · intro z
    refine DFunLike.ext _ _ fun x => Subtype.ext ?_
    rw [run _ (algebraMap _ _ z) (by simp), AlgHom.commutes,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply]; rfl

end Garden

open Wash

/-- Extract thick eigenclasses specialized at an augmentation of an
abstract chart algebra. Matching of operators is checked purely on
characteristic zero values on the sample. -/
theorem Garden.specialize {s : Finset (Packet a)}
    (π : A →ₐ[ℤ_[p]] (s → QL p)) (ev : A →ₐ[ℤ_[p]] ℤ_[p])
    (hπ : π.range = Pages s)
    (red : ∀ a Z, Reduces (π a Z) (PadicInt.toZMod (ev a)))
    {α β : Type} [Finite α] [Finite β] (w : Tone α β) (c : α → A)
    (gen : Algebra.adjoin ℤ_[p] (Set.range c) = ⊤)
    (small : ∀ i, ‖ev (c i)‖ < 1)
    (ties : Ties p w c)
    {N : ℕ} (g : Garden tr s X B (w.cost B N) (Nat.card β) t) :
    ∃ x ∈ X, p.val ^ N • x ≠ 0 ∧
      ∀ a f, pages s f = π a → play tr f x = ev a • x := by
  have := g.fin
  obtain ⟨act, run⟩ := g.representation π hπ.le
  obtain ⟨Z, hZ⟩ := g.nonempty
  have compat (r f) (h : pages s f = π r) :
      PadicInt.toZMod (ev r) = PadicInt.toZMod (score (resTr a) f) :=
    (red r ⟨Z, hZ⟩).unique (by rw [← h]; exact page_reduces _ _)
  have dry : Dry ev act w c t := by
    refine ⟨gen, small, ties, ?_⟩
    choose rep hr using show ∀ a, ∃ f, pages s f = π a from fun a => hπ.le ⟨a, rfl⟩
    intro l len hl
    refine DFunLike.ext _ _ fun x => Subtype.ext ?_
    rw [run _ (l.map rep).prod (by simp [map_list_prod, List.map_map, Function.comp_def, hr])]
    refine g.nil _ (by simpa) ?_ _ x.property
    intro f hf
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
    rw [muted, ← padic_zero_iff, ← compat _ _ (hr a), padic_zero_iff]; exact hl _ ha
  have smallc : Tiny (crown ev act) B := by
    refine g.tiny.pull (fun x => ⟨x.val.val, x.val.property, ?_⟩)
      (fun _ _ h => by have := congrArg Subtype.val h; exact Subtype.ext (Subtype.ext this))
    have hx : p.val • x.val.val = 0 := congrArg Subtype.val x.property.1
    refine mem_gray.mpr ⟨fun j => ?_, hx⟩
    obtain ⟨r, hr⟩ := hπ.ge (show pages s (atom j) ∈ Pages s from ⟨_, rfl⟩)
    rw [← play_atom (tr := tr), ← run r _ hr.symm, x.property.2]
    exact smul_eq_res hx (by rw [compat _ _ hr.symm, atom, score, FreeAlgebra.lift_ι_apply])
  obtain ⟨x, hx, h⟩ := dry.eigen B N smallc.2 g.big
  exact ⟨x.val, x.property, fun e => hx (Subtype.ext e), fun a f hf => by rw [← run _ _ hf, h]; rfl⟩

end
end OAI.NumberTheory.RankCircuits.XL.Patch
