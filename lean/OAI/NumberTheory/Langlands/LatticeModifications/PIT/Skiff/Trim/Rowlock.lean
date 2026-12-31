module
import OAI.NumberTheory.Langlands.Active.ActiveBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rivet
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Skiff.Skiff
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open scoped Ac

open Supply DG Filter Bench
variable {I D : Type} {M : Machine I}

namespace Skiff.Trim
open _root_.CategoryTheory Bench.Thread

variable [AddCommGroup D] {v : Skiff I D} {H : Hedge M} (x : v.Trim H)
  {C : Type*} [Category* C] {eff : D → Prop}

variable (o : H.Open) (y : (H.grove.seeds eff).Rep C)

abbrev beam (X) := y.obj (x.with eff X)
abbrev ply (X Y : H.thread) (f : Arr X Y) (hf : Supported H.region f) :
    x.beam y X ⟶ x.beam y Y :=
  y.map (x.row eff o X Y f hf)

variable {y} (h : Rivet y)
local notation "α" X:arg i:arg => Grain.atom (v.grain (N := M.N) (Subtype.val X)) i

include h

lemma ply_id (X : H.thread) (f : Arr X X) (hf : Supported H.region f)
    (r : ∀ᶠ i in H.st.U.f, f i = aid _) :
    x.ply o y X X f hf = 𝟙 _ := by
  refine h.refl (r.mono fun i e => ?_)
  exact congrArg (Ent.ofEq (x := α X i) (y := α X i) (M.R i) (M.bench i).A rfl) e

lemma ply_seq (X Y Z) (f : Arr X Y) (g : Arr Y Z) (l : Arr X Z) (hf hg hl)
    (r : ∀ᶠ i in H.st.U.f, f i ≫ₐ g i = l i) :
    x.ply o y X Y f hf ≫ x.ply o y Y Z g hg = x.ply o y X Z l hl := by
  refine h.seq (r.mono fun i e => ?_)
  exact (Ent.ofEq_seq (x := α X i) (y := α Y i) (z := α Z i) (M.R i) (M.bench i).A rfl rfl (f i) (g i)).trans (congrArg _ e)

lemma ply_cancel (X Y) (f : Arr X Y) (g : Arr Y X) (hf : Supported H.region f) (hg : Supported H.region g)
    (r : ∀ᶠ i in H.st.U.f, f i ≫ₐ g i = aid _) :
    x.ply o y X Y f hf ≫ x.ply o y Y X g hg = 𝟙 _ := by
  let l : Arr X X := thenDo f g
  have hl : Supported H.region l := (hf.and hg).mono fun i t => t.1.seq t.2
  rw [x.ply_seq o h X Y X f g l hf hg hl (.of_forall fun _ => rfl)]
  exact x.ply_id o h X l hl r

lemma ply_square (X Y Z T) (f : Arr X Y) (g : Arr Y T) (a : Arr X Z) (b : Arr Z T)
    (hf hg ha hb) (r : ∀ᶠ i in H.st.U.f, f i ≫ₐ g i = a i ≫ₐ b i) :
    x.ply o y X Y f hf ≫ x.ply o y Y T g hg = x.ply o y X Z a ha ≫ x.ply o y Z T b hb := by
  let l := thenDo a b
  have hl : Supported H.region l := (ha.and hb).mono fun i t => t.1.seq t.2
  rw [x.ply_seq o h X Y T f g l hf hg hl r,
    x.ply_seq o h X Z T a b l ha hb hl (.of_forall fun _ => rfl)]

@[expose] def plyIso (X Y) (f : Arr X Y) (g : Arr Y X) (hf : Supported H.region f) (hg : Supported H.region g)
    (r : ∀ᶠ i in H.st.U.f, f i ≫ₐ g i = aid _ ∧ g i ≫ₐ f i = aid _) :
    x.beam y X ≅ x.beam y Y where
  hom := x.ply o y X Y f hf
  inv := x.ply o y Y X g hg
  hom_inv_id := x.ply_cancel o h _ _ _ _ _ _ (r.mono fun _ t => t.1)
  inv_hom_id := x.ply_cancel o h _ _ _ _ _ _ (r.mono fun _ t => t.2)

abbrev base (x : v.Trim H) (eff : D → Prop) :=
  x.with eff (tUnit _)

@[expose] def unloaded (a : H.thread) :
    y.obj (Hedge.loaded (x.base eff) a) ≅ x.beam y a :=
  x.plyIso o h (tUnit H.thread ⊗ₒ a) a
    (fun i => (M.bench i).F.map (tLUnit _).hom)
    (fun i => (M.bench i).F.map (tLUnit _).inv)
    (.of_forall fun _ => Stored.supports_passive ..)
    (.of_forall fun _ => Stored.supports_passive ..)
    (.of_forall fun i => ⟨((M.bench i).F.iso _).hom_inv, ((M.bench i).F.iso _).inv_hom⟩)

lemma unloaded_load (a b) (f : Arr a b) (hf : Supported H.region f) :
    y.map (o.load (x.base eff) a b f hf) ≫ (x.unloaded o h b).hom =
      (x.unloaded o h a).hom ≫ x.ply o y a b f hf := by
  let i := tUnit H.thread
  let l (c) : Arr (i ⊗ₒ c) c := fun j => (M.bench j).F.map (tLUnit _).hom
  exact x.ply_square o h (i ⊗ₒ a) (i ⊗ₒ b) a b
    (left i f) (l b) (l a) f (hf.mono fun _ t => t.wl _) _ _ hf
    (.of_forall fun j => (M.bench j).A.wl_unit (f j))

end Skiff.Trim
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
