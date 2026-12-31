module

public import OAI.NumberTheory.Langlands.Ac.Size
public import OAI.NumberTheory.Langlands.LabelCat
import OAI.NumberTheory.Langlands.LabelCat.LabelCatBasic
import OAI.NumberTheory.Langlands.AcBasic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Size bounds for labelled categories
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.Langlands
open scoped Ac
open Cardinal

structure SG.SizeLE (G : SG.{u,u}) (κ : Cardinal.{u}) : Prop where
  obj : #(G.Obj) ≤ κ
  arr (s t : G) : #(GA s t) ≤ κ

namespace LabelCat

variable {C : Ac.{u}} [Tensor C] {G : SG.{u,u}} (L : LabelCat C G) {κ : Cardinal.{u}}
  (hi : ℵ₀ ≤ κ) (hc : C.SizeLE κ) (hg : G.SizeLE κ)

/-- Build objects by stack operations. Postfix expressions. -/
private def push (l : List L.cat) : ℕ ⊕ (C × G) → List L.cat
  | .inr (X,s) => L.atom X s :: l
  | .inl 0 => 0 :: l
  | .inl 1 => tUnit _ :: l
  | .inl (n+2) => match l with
    | Y :: X :: t => (if n = 0 then bip X Y else X ⊗ₒ Y) :: t
    | _ => []

private theorem pushed (X : L.cat) :
    ∃ c : List (ℕ ⊕ (C × G)), ∀ l, c.foldl L.push l = X :: l := by
  obtain ⟨A,s,e⟩ := X
  induction e with
  | zero => exact ⟨[.inl 0], fun _ => rfl⟩
  | one => exact ⟨[.inl 1], fun _ => rfl⟩
  | atom A s => exact ⟨[.inr (A,s)], fun _ => rfl⟩
  | sum _ _ ih jh =>
    obtain ⟨u,h⟩ := ih
    obtain ⟨v,g⟩ := jh
    exact ⟨u ++ v ++ [.inl 2], fun _ => by
      rw [List.foldl_append, List.foldl_append, h, g]
      rfl⟩
  | mul _ _ ih jh =>
    obtain ⟨u,h⟩ := ih
    obtain ⟨v,g⟩ := jh
    exact ⟨u ++ v ++ [.inl 3], fun _ => by
      rw [List.foldl_append, List.foldl_append, h, g]
      rfl⟩

include hi hc hg in
private theorem obj_le : #(L.cat.Obj) ≤ κ := by
  let f (c : List (ℕ ⊕ (C × G))) := (c.foldl L.push []).headD 0
  have surj : Function.Surjective f := by
    intro X
    obtain ⟨c,h⟩ := L.pushed X
    exact ⟨c, by simp [f,h]⟩
  refine ((mk_le_of_surjective surj).trans (mk_list_le_max _)).trans (max_le hi ?_)
  simpa [mk_sum, mk_prod] using
    add_le_of_le hi hi (mul_le_of_le hi hc.obj hg.obj)

include hi hc hg in
private theorem pure_le {X Y : L.cat} (hX : L.Pure X) (hY : L.Pure Y) :
    #(Mor X Y) ≤ κ := by
  let f (l : List (GA (L.lab X) (L.lab Y) × Mor (L.base X) (L.base Y))) :=
    (l.map (fun p => L.single hX hY p.1 p.2)).sum
  have surj : Function.Surjective f := by
    intro a
    induction a using L.mor_induction hX hY with
    | zero => exact ⟨[], rfl⟩
    | add a b ih jh =>
      obtain ⟨l,rfl⟩ := ih
      obtain ⟨m,rfl⟩ := jh
      exact ⟨l ++ m, by simp [f]⟩
    | single g b => exact ⟨[(g,b)], by simp [f]⟩
  refine ((mk_le_of_surjective surj).trans (mk_list_le_max _)).trans (max_le hi ?_)
  rw [mk_prod, lift_id, lift_id]
  exact mul_le_of_le hi (hg.arr ..) (hc.mor ..)

/-- Objects built from pure ones, zero, and biproduct. -/
private inductive Built (L : LabelCat C G) : L.cat → Prop
  | pure {X} : L.Pure X → Built L X
  | zero : Built L 0
  | iso {X Y} : Built L X → IsoA Y X → Built L Y
  | bip {X Y} : Built L X → Built L Y → Built L (bip X Y)

private theorem liftBuilt (F : AF L.cat L.cat)
    (pure : ∀ X, L.Pure X → Built L (F X))
    {X} (h : Built L X) : Built L (F X) := by
  induction h with
  | pure h => exact pure _ h
  | zero => exact .iso .zero F.zeroIso
  | iso _ e ih => exact .iso ih (F.iso e)
  | bip _ _ ih jh => exact .iso (.bip ih jh) (F.bipIso ..)

private theorem built (X : L.cat) : Built L X := by
  obtain ⟨A,s,e⟩ := X
  induction e with
  | zero => exact .zero
  | one => exact .pure L.pure_unit
  | atom _ _ => exact .pure (L.pure_atom ..)
  | sum _ _ ih jh => exact .bip ih jh
  | @mul A B s t x y ih jh =>
    exact L.liftBuilt (tRight ⟨B,t,y⟩)
      (fun X hx => L.liftBuilt (tLeft X) (fun _ hy => .pure (hx.mul hy)) jh) ih


include hi in
private theorem viaProd {A B D : Type u} (a : #A ≤ κ) (b : #B ≤ κ)
    (f : D → A × B) (hf : Function.Injective f) : #D ≤ κ := by
  apply (mk_le_of_injective hf).trans
  simpa [mk_prod] using mul_le_of_le hi a b

include hi in
private theorem trivialSize {A : Type u} (x : A) (h : ∀ y, y = x) : #A ≤ κ := by
  have : Subsingleton A := ⟨fun y z => (h y).trans (h z).symm⟩
  exact mk_le_aleph0.trans hi

include hi hc hg

theorem sizeLE : L.cat.SizeLE κ where
  obj := L.obj_le hi hc hg
  mor X Y := by
    induction L.built X with
    | pure hx =>
      induction L.built Y with
      | pure hy => exact L.pure_le hi hc hg hx hy
      | zero => exact trivialSize hi _ ((IsZeroA.zero _).eq_to)
      | iso _ e ih =>
        apply (mk_le_of_injective (f := fun f => f ≫ₐ e.hom) ?_).trans ih
        intro a b h
        simpa using congrArg (· ≫ₐ e.inv) h
      | bip _ _ ih jh =>
        apply viaProd hi ih jh (fun f => (f ≫ₐ bip.fst, f ≫ₐ bip.snd))
        exact fun _ _ h => bip.ext_in (congrArg Prod.fst h) (congrArg Prod.snd h)
    | zero => exact trivialSize hi _ ((IsZeroA.zero _).eq_from)
    | iso _ e ih =>
      apply (mk_le_of_injective (f := fun f => e.inv ≫ₐ f) ?_).trans ih
      intro a b h
      simpa using congrArg (e.hom ≫ₐ ·) h
    | bip _ _ ih jh =>
      apply viaProd hi ih jh (fun f => (bip.inl ≫ₐ f, bip.inr ≫ₐ f))
      exact fun _ _ h => bip.ext_out (congrArg Prod.fst h) (congrArg Prod.snd h)

end LabelCat
end OAI.NumberTheory.Langlands
