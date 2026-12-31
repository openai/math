module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Connector
public import Mathlib.CategoryTheory.Iso
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Coherent placement comparison

For placements, use the thin category given by restriction. We prove
it is connected, and every diagram of isomorphisms on it has a trivialization.
This suffices in lieu of groupoid-completing it explicitly. We allow a parameter
space `A` of placements with extra data; we ask that the basic placement be
retrievable (a retract).
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Record.Placement

variable {κ : Cardinal.{0}} {R S : Rows κ} {f : S.Token → R.Token}
  {A : Type}
  (plan : A → Placement R S f)
  (surj : Function.Surjective plan)

include surj

private theorem lift_contract {I : Type} [Finite I] [Nonempty I] (a : I → A) :
    ∃ z : A, ∃ b : I → A,
      (∀ i, Maps (plan z) (plan (b i))) ∧ (∀ i, Maps (plan (a i)) (plan (b i))) ∧
      (∀ i j, Maps (plan (a i)) (plan (a j)) → Maps (plan (b i)) (plan (b j))) := by
  obtain ⟨z, r, hz, ha, hb⟩ := contract (fun i => plan (a i))
  obtain ⟨z, rfl⟩ := surj z
  choose b e using fun i => surj (r i)
  exact ⟨z, b, fun i => (e i).symm ▸ hz i, fun i => (e i).symm ▸ ha i, fun i j h => by
    rw [e, e]
    exact hb i j h⟩

/-- Connectedness, in induction form: an assertion transporting along
all restrictions holds for all or none. -/
theorem connected (P : A → Prop)
    (step : ∀ a b, Maps (plan a) (plan b) → (P a ↔ P b))
    (a : A) (ha : P a) (b : A) : P b := by
  obtain ⟨z, r, hz, hx, -⟩ := lift_contract plan surj (fun i : Bool => cond i a b)
  have h : P z := (step _ _ (hz true)).mpr ((step _ _ (hx true)).mp ha)
  exact (step _ _ (hx false)).mpr ((step _ _ (hz false)).mp h)

open CategoryTheory

variable {D : Type*} [Category D]
  (F : A → D)
  (edge : ∀ (a b : A), Maps (plan a) (plan b) → (F a ≅ F b))
  (comp : ∀ (a b c) (u : Maps (plan a) (plan b)) (v : Maps (plan b) (plan c)),
    edge a b u ≪≫ edge b c v = edge a c (u.trans v))

include edge in
private theorem linked (a b : A) : Nonempty (F a ≅ F b) :=
  connected plan surj (fun x => Nonempty (F a ≅ F x))
    (fun x y h => ⟨fun ⟨i⟩ => ⟨i ≪≫ edge x y h⟩, fun ⟨i⟩ => ⟨i ≪≫ (edge x y h).symm⟩⟩)
    a ⟨.refl _⟩ b

include comp
private theorem preframe (o : A) (s : Finset A) :
    ∃ η : ∀ a, F o ≅ F a, ∀ a ∈ s, ∀ b ∈ s, ∀ h, η a ≪≫ edge a b h = η b := by
  classical
  let k a := (linked plan surj F edge o a).some
  rcases s.eq_empty_or_nonempty with rfl|hne
  · exact ⟨k, fun a h => (Finset.notMem_empty a h).elim⟩
  have : Nonempty s := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  obtain ⟨z, r, hz, ha, hb⟩ := lift_contract plan surj (fun i : s => (i : A))
  let t (i : s) := (k z ≪≫ edge z _ (hz i)) ≪≫ (edge _ _ (ha i)).symm
  have ti (i : s) : t i ≪≫ edge _ _ (ha i) = k z ≪≫ edge z _ (hz i) := by
    unfold t
    rw [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  refine ⟨fun a => if h : a ∈ s then t ⟨a,h⟩ else k a, fun a has b hbs h => ?_⟩
  simp only [dite_eq_left has, dite_eq_left hbs]
  let i : s := ⟨a,has⟩
  let j : s := ⟨b,hbs⟩
  have aux : (t i ≪≫ edge i j h) ≪≫ edge _ _ (ha j) = k z ≪≫ edge z _ (hz j) := by
    rw [Iso.trans_assoc, comp, ← comp i _ _ (ha i) (hb i j h),
      ← Iso.trans_assoc, ti, Iso.trans_assoc, comp]
  change t i ≪≫ edge i j h = (k z ≪≫ edge z _ (hz j)) ≪≫ (edge _ _ (ha j)).symm
  rw [← aux]
  conv_rhs => rw [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

open Filter

private theorem frame (o : A) :
    ∃ e : ∀ a, F o ≅ F a, ∀ a b h, e a ≪≫ edge a b h = e b := by
  classical
  -- Take frames coherent on each finite subset; normalized at o,
  -- they are eventually constant at every vertex by connectedness.
  choose t ht using preframe plan surj F edge comp o
  let j (s : Finset A) (a : A) := (t s o).symm ≪≫ t s a
  have edge_evt (a b h) : ∀ᶠ s in atTop, j s a ≪≫ edge a b h = j s b := by
    filter_upwards [eventually_ge_atTop ({a,b} : Finset A)] with s hs
    have sub : ({a,b} : Finset A) ⊆ s := hs
    unfold j
    rw [Iso.trans_assoc, ht s a (sub (by simp)) b (sub (by simp)) h]
  have stable : ∀ a, ∃ e : F o ≅ F a, ∀ᶠ s in atTop, j s a = e := by
    refine connected plan surj _ ?_ o ⟨.refl _, Eventually.of_forall (fun _ => Iso.symm_self_id _)⟩
    intro a b h
    constructor
    · rintro ⟨e, he⟩
      refine ⟨e ≪≫ edge a b h, ?_⟩
      filter_upwards [he, edge_evt a b h] with s hs e'
      rw [← hs, e']
    · rintro ⟨e, he⟩
      refine ⟨e ≪≫ (edge a b h).symm, ?_⟩
      filter_upwards [he, edge_evt a b h] with s hs e'
      rw [← hs, ← e', Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  choose e he using stable
  refine ⟨e, fun a b h => ?_⟩
  obtain ⟨s, ⟨ha,hb⟩, hs⟩ := (((he a).and (he b)).and (edge_evt a b h)).exists
  rwa [← ha, ← hb]

/-- Extend a diagram of isomorphisms on the category of placements
to coherent comparisons for every pair of placements. -/
theorem coherent :
    ∃ cmp : ∀ a b, F a ≅ F b,
      (∀ a, cmp a a = Iso.refl _) ∧
      (∀ a b c, cmp a b ≪≫ cmp b c = cmp a c) ∧
      (∀ a b h, cmp a b = edge a b h) := by
  obtain ⟨o,-⟩ := surj Placement.inhabited.some
  obtain ⟨e, he⟩ := frame plan surj F edge comp o
  refine ⟨fun a b => (e a).symm ≪≫ e b, fun _ => Iso.symm_self_id _, ?_, ?_⟩
  · intro a b c
    rw [Iso.trans_assoc, Iso.self_symm_id_assoc]
  intro a b h
  change (e a).symm ≪≫ e b = _
  rw [← he a b h, Iso.symm_self_id_assoc]

end OAI.NumberTheory.Langlands.FundamentalCurve.Record.Placement
