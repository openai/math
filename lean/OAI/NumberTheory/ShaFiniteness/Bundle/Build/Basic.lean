module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Kit

/-!
# Kit degree calculus
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower
namespace WC

variable {V : Type} {wt : V → ℝ}


namespace Kit
variable {K : Kit wt} [K.Law] {F G : K.Face}
variable {a : K.Label F} {b : K.Label G} {f : F.obj ⟶ₒ G.obj}
variable {g : ∀ v, F.loc v ⟶ₜ G.loc v}

theorem Arrow.grade (h : K.Arrow a b f g) (X Y) :
    K.d a X + K.d b Y ≤ K.d a (X ⊓ f.comap Y) + K.d b (f.map X ⊔ Y) := by
  simpa using h.rebate X Y ∅ 0

theorem Arrow.map (h : K.Arrow a b f g) (X) :
    K.d a X ≤ K.d a (X ⊓ f.ker) + K.d b (f.map X) := by
  simpa [Law.d_bot] using! h.grade X ⊥

variable (a b)

private theorem d_left (X) :
    K.d (K.prod a b).label (X.prod ⊥) = K.d a X := by
  apply le_antisymm
  · have e : X.prod ⊥ ⊓ (F.obj.fst G.obj).ker = ⊥ := by
      apply le_bot_iff.mp
      intro p hp
      exact Prod.ext hp.2 hp.1.2
    have h := (Law.fst a b).map (X.prod ⊥)
    rwa [e, Law.d_bot, zero_add, fst_map_prod] at h
  · have h := (Law.inl a b).map X
    have e : X ⊓ (F.obj.inl G.obj).ker = ⊥ := by
      apply le_bot_iff.mp
      intro x hx
      exact congrArg Prod.fst (Obj.Hom.mem_ker.mp hx.2)
    have r : (F.obj.inl G.obj).map X = X.prod ⊥ := by
      apply le_antisymm
      · exact Obj.Hom.map_le.mpr fun _ hx => ⟨hx, rfl⟩
      rintro ⟨x,y⟩ hp
      exact Obj.Hom.mem_map.mpr ⟨x,hp.1,Prod.ext rfl (Eq.symm hp.2)⟩
    rwa [e, Law.d_bot, zero_add, r] at h

/-- Degrees split on rectangles. -/
theorem d_prod (X Y) :
    K.d (K.prod a b).label (X.prod Y) = K.d a X + K.d b Y := by
  apply le_antisymm
  · have e : X.prod Y ⊓ (F.obj.snd G.obj).ker = X.prod ⊥ := by
      ext ⟨x,y⟩
      simp [and_assoc]
      rintro - rfl; exact Y.zero_mem
    have h := (Law.snd a b).map (X.prod Y)
    rwa [e, d_left, snd_map_prod] at h
  · have e : Y ⊓ (F.obj.inr G.obj).comap (X.prod ⊥) = ⊥ :=
      le_bot_iff.mp fun _ hy => hy.2.2
    have r : (F.obj.inr G.obj).map Y ⊔ X.prod ⊥ = X.prod Y := by
      apply le_antisymm
      · refine sup_le (Obj.Hom.map_le.mpr fun _ hy => ⟨X.zero_mem,hy⟩) ?_
        intro _ hp
        exact ⟨hp.1, (bot_le (a := Y)) hp.2⟩
      rintro ⟨x,y⟩ hp
      exact Cut.mem_sup.mpr ⟨_, Obj.Hom.mem_map.mpr ⟨y, hp.2, rfl⟩,
        (x,0), ⟨hp.1,rfl⟩, Prod.ext (zero_add x) (add_zero y)⟩
    have h := (Law.inr a b).grade Y (X.prod ⊥)
    rwa [e, Law.d_bot, zero_add, r, d_left, add_comm] at h


theorem red_prod (v X Y) :
    (K.prod a b).red v (X.prod Y) = (F.red v X).prod (G.red v Y) := by
  apply le_antisymm
  · intro p hp
    exact ⟨(Law.fst a b).carries v (fst_map_prod X Y).le hp,
      (Law.snd a b).carries v (snd_map_prod X Y).le hp⟩
  rintro ⟨x,y⟩ hp
  have hx : (F.obj.inl G.obj).map X ≤ X.prod Y :=
    Obj.Hom.map_le.mpr fun _ hx => ⟨hx, Y.zero_mem⟩
  have hy : (F.obj.inr G.obj).map Y ≤ X.prod Y :=
    Obj.Hom.map_le.mpr fun _ hy => ⟨X.zero_mem, hy⟩
  have e : (x,y) = (F.loc v).inl (G.loc v) x + (F.loc v).inr (G.loc v) y :=
    Prod.ext (add_zero x).symm (zero_add y).symm
  rw [e]
  exact ((K.prod a b).red _ _).add_mem ((Law.inl a b).carries v hx hp.1)
    ((Law.inr a b).carries v hy hp.2)

end Kit
end WC

end OAI.NumberTheory.ShaFiniteness
