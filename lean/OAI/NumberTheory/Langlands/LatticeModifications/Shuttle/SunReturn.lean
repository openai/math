module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Boiler
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Rig

/-!
# Getting refunds from a natural map
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG


open Pane Probe

variable {ι : Type} {d : ι → ℕ} {m : ℤ}
variable {A B D R M : DGCat.{0}}

section Sunny

variable {s : Set (ι → ℚ)} {F G : R.Obj ⥤ (SubLine.cat d s B).Obj}
variable [Stable R] [Stable B] {u : F ⟶ G}

lemma Rig.Cone.sunny (c : Rig.Cone u) (x : ι → ℚ) :
    R.triCat.Stable (fun X => Sunny x (u.app X)) := by
  have k (t : SubLine d s) := c.via (vert B t).exact
  apply TriCat.Stable.of_susp
  · exact ⟨fun i => x i - 1, fun _ => sub_lt_self _ zero_lt_one, fun t _ => (k t).zero⟩
  · intro X Y h
    unfold Sunny
    exact exists_congr fun _ => and_congr_right fun _ => forall_congr' fun t =>
      forall_congr' fun _ => (k t).susp h
  · rintro X Y Z e ⟨a,p,h⟩ ⟨b,q,g⟩
    exact ⟨a ⊔ b, fun i => max_lt (p i) (q i),
      fun t d => (k t).mid e (h t (le_sup_left.trans d)) (g t (le_sup_right.trans d))⟩

end Sunny

open CategoryTheory.Functor

private lemma echoed {C E B D A : Type} [Category.{0} C] [Category.{0} E]
    [Category.{0} B] [Category.{0} D] [Category.{0} A]
    {F : C ⥤ E} {G : E ⥤ B} {S : C ⥤ D} {Ω : D ⥤ A} {H : A ⥤ B}
    (u : F ⋙ G ⟶ (S ⋙ Ω) ⋙ H) {X Y : ℕ ⥤ C} (f : X ⟶ Y)
    (h : ∀ n, IsIso (u.app (Y.obj n)))
    (P : ℕ → ∀ {x y : B}, (x ⟶ y) → Prop)
    (p : ∀ n, P n (u.app (X.obj n))) :
    ∃ Z, ∃ b : Z ⟶ ((X ⋙ S) ⋙ Ω) ⋙ H,
      (∀ n, P n (b.app n)) ∧
      Echo (whiskerRight (whiskerRight f F) G)
        (b ≫ whiskerRight (whiskerRight (whiskerRight f S) Ω) H) := by
  refine ⟨(X ⋙ F) ⋙ G,whiskerLeft X u,p, ?_⟩
  let g : (Y ⋙ F) ⋙ G ⟶ ((Y ⋙ S) ⋙ Ω) ⋙ H := whiskerLeft Y u
  have : ∀ n, IsIso (g.app n) := h
  have : IsIso g := NatIso.isIso_of_isIso_app _
  refine Echo.square (𝟙 _) g ?_
  rw [Category.id_comp]
  ext n
  exact u.naturality (f.app n)

variable {r : Run ι m}
variable [Stable R] [Stable B]
variable {p : Pantry R.triCat} {Ω : D.Obj ⥤ (Probe.cat ℚ d A).Obj} {J : Enh A B}
variable {S : R.Obj ⥤ D.Obj} {Y : ℕ ⥤ R.Obj}
variable {F : Enh R M} {G : M.Obj ⥤ (SubLine.cat d r.patch B).Obj}

lemma Pantry.refund_nat {u : F.h ⋙ G ⟶ (S ⋙ Ω) ⋙ view d r.patch J}
    (c : Rig.Cone u)
    (su : ∀ n X, p.stock n X → Sunny (r.center (n+1)) (u.app X))
    (seed : ∀ n, IsIso (u.app (Y.obj n))) :
    p.Refund r Ω J S F G Y := by
  intro K k e
  refine echoed u k seed (fun n => Sunny (r.center n))
    (fun n => Batch.stable (e n).1 (c.sunny (r.center n)) ?_)
  rintro X ⟨j,b,t⟩
  obtain ⟨y,l,h⟩ := su _ _ t
  exact ⟨y,fun i => (l i).trans_le (r.center_mono b i),h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
