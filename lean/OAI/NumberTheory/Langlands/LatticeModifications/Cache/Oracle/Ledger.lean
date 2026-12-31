module
import OAI.NumberTheory.Langlands.AbelSbBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Oracle.Span

/-! # Countable to total lifting -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Oracle
open _root_.CategoryTheory Flight
open scoped Ac

variable {C D : TriCat.{0}} {ι : Type} {E : Ac.{0}} {s : Sky ι D E}
variable {F : C ⥤ D} {B : C} {T : D} {I : Type}

/-- Lift with some arrows. -/
structure Ledger (q : I → (F.obj B ⟶ T)) (u : Set I) where
  Z : C
  e : F.obj Z ≅ T
  r : I → (B ⟶ Z)
  sq : ∀ i ∈ u, F.map (r i) ≫ e.hom = q i

variable {q : I → (F.obj B ⟶ T)} {u : Set I}
lemma Ledger.spans (l : Ledger q u) (h : Spans s 0 u q) :
    Spans s 0 u (fun i => F.map (l.r i)) := by
  intro x hx Z f g eq
  apply (cancel_epi ((observe s x).mapIso l.e).inv).mp
  change (observe s x).map l.e.inv ≫ _ = (observe s x).map l.e.inv ≫ _
  apply h x hx
  intro i hi
  have e : q i ≫ l.e.inv = F.map (l.r i) := by rw [← l.sq i hi,Category.assoc,l.e.hom_inv_id,Category.comp_id]
  rw [← Category.assoc,← Category.assoc,← Functor.map_comp,e]
  exact eq i hi


variable [Abel E] [Measured E] [LengthComplete E]

lemma universal (p : s.Path F)
    (b : s.Bright (F.obj B)) (t : s.Bright T)
    (c : u.Countable) (h : Spans s 0 u q)
    (lift : ∀ v : Set I, u ⊆ v → v.Countable → Nonempty (Ledger q v)) :
    Nonempty (Ledger q Set.univ) := by
  obtain ⟨l⟩ := lift u le_rfl c
  suffices ∀ i, ∃ r, F.map r ≫ l.e.hom = q i by
    choose r hr using this
    exact ⟨⟨_,l.e,r,fun i _ => hr i⟩⟩
  intro j
  obtain ⟨k⟩ := lift (insert j u) (Set.subset_insert _ _) (c.insert j)
  let a := l.e ≪≫ k.e.symm
  have lb : s.Bright (F.obj l.Z) :=
    let ⟨w,le,d⟩ := t
    ⟨w,le,d.of_iso l.e.symm⟩
  have kz : s.Lit 0 (F.obj k.Z) := t.lit.of_iso k.e.symm
  have comm (i) (hi : i ∈ u) : F.map (l.r i) ≫ a.hom = F.map (k.r i) := by
    change _ ≫ _ ≫ k.e.inv = _
    rw [← Category.assoc,l.sq i hi,← k.sq i (Set.mem_insert_of_mem _ hi),Category.assoc,
      k.e.hom_inv_id,Category.comp_id]

  obtain ⟨f,hf⟩ := descend p c b.lit lb.lit kz l.r (l.spans h)
    (fun x _ => (observe s x).map a.hom) k.r
    (fun i hi x _ => by
      exact ((observe s x).map_comp _ _).symm.trans (congrArg _ (comm i hi)))
  have eq : F.map f = a.hom := p.faithfulTop lb kz _ _ (hf 0 le_rfl)
  let iso x : IsoA (s.val x (F.obj l.Z)) (s.val x (F.obj k.Z)) :=
    let i := (observe s x).mapIso a
    ⟨i.hom,i.inv,i.hom_inv_id,i.inv_hom_id⟩
  obtain ⟨g,hg⟩ := p.factor (k.r j) f b lb.lit kz
    (fun x _ => by rw [eq]; exact (iso x).hom_monic)
    (by
      rw [eq]
      exact le_top.trans (iso 0).hom_epic.range.ge)
  refine ⟨g, ?_⟩
  rw [← k.sq j (Set.mem_insert _ _),← hg,F.map_comp,eq,Category.assoc]
  rw [show a.hom = l.e.hom ≫ k.e.inv from rfl,Category.assoc,k.e.inv_hom_id,Category.comp_id]
end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Oracle
