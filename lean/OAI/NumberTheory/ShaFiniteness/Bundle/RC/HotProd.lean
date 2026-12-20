module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.HotBasic
public import OAI.NumberTheory.RankCircuits.HX.BarProduct

/-!
# Products of hot links
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
open OAI.NumberTheory.HeckeWeil.AR Stage Tower
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {H : HX G κ} [H.Rolls]
variable {B : G.R} {D : Stage} {M : D.Motion}
variable {read : ∀ X : H.Obj, X.Sub → X.Sub → G.R}
  {P : Heat H B read M} {X Y Z : H.Obj} {x y z : Tower M}



theorem Bar.prod (h : Bar B X) (k : Bar B Y) : Bar B (X ×ₕ Y) := by
  obtain ⟨a,u,ha⟩ := h
  obtain ⟨b,v,hb⟩ := k
  exact ⟨a+b,u.prod v,by trop⟩

namespace Heat.Link

variable (l : P.Link X x) (m : P.Link Y y)
open HX.Hom (fst snd inl inr)

theorem map_after (n : P.Link Z z) (g : Y ⟶ₕ Z) (f : X ⟶ₕ Y) (u) :
    m.map n g (l.map m f u) = l.map n (g.comp f) u := by
  rw [l.map_comp m n]; rfl

section
variable (n : P.Link (X ×ₕ Y) z)

def π : z ⟶ₜ x ×ₜ y :=
  (n.map l (fst X Y)).prod (n.map m (snd X Y))

def ι : x ×ₜ y ⟶ₜ z :=
  (l.map n (inl X Y)).comp (x.fst y) + (m.map n (inr X Y)).comp (x.snd y)

theorem ι_π (w) : ι l m n (π l m n w) = w := by
  have e : (inl X Y).comp (fst X Y) + (inr X Y).comp (snd X Y) = HX.Hom.id _ := by
    ext <;> simp
  simp only [ι,π,Tower.Hom.add_apply,Tower.Hom.comp_apply,Tower.Hom.prod_apply,
    Tower.fst_apply,Tower.snd_apply]
  rw [map_after,map_after,← Tower.Hom.add_apply,← map_add,e,map_id]; rfl

theorem π_pair {W : H.Obj} {w} (k : P.Link W w) (f : W ⟶ₕ X) (g : W ⟶ₕ Y) (u) :
    π l m n (k.map n (f.pair g) u) = (k.map l f u,k.map m g u) := by
  have a : (fst X Y).comp (f.pair g) = f := by ext; simp
  have b : (snd X Y).comp (f.pair g) = g := by ext; simp
  rw [π,Tower.Hom.prod_apply,map_after,map_after,a,b]

theorem π_inl (u) : π l m n (l.map n (inl X Y) u) = (u,0) := by
  rw [show inl X Y = (HX.Hom.id X).pair 0 from by ext <;> simp,π_pair,map_id,map_zero]
  rfl

theorem π_inr (u) : π l m n (m.map n (inr X Y) u) = (0,u) := by
  rw [show inr X Y = HX.Hom.pair 0 (HX.Hom.id Y) from by ext <;> simp,π_pair,map_id,map_zero]
  rfl

theorem π_ι (p) : π l m n (ι l m n p) = p := by
  rw [ι,Tower.Hom.add_apply,Tower.Hom.comp_apply,Tower.Hom.comp_apply,_root_.map_add,
    π_inl,π_inr]
  exact Prod.ext (add_zero _) (zero_add _)

end

def prod : P.Link (X ×ₕ Y) (x ×ₜ y) :=
  let n := P.root _ (l.bar.prod m.bar)
  ⟨n.bar,⟨π l m n,ι l m n,ι_π l m n,π_ι l m n⟩⟩

private theorem π_prod (p) : π l m (l.prod m) p = p :=
  π_ι l m (P.root _ (l.bar.prod m.bar)) p

theorem map_fst : (l.prod m).map l (fst X Y) = x.fst y := by
  ext p; exact congrArg Prod.fst (π_prod l m p)

theorem map_snd : (l.prod m).map m (snd X Y) = x.snd y := by
  ext p; exact congrArg Prod.snd (π_prod l m p)

theorem map_inl : l.map (l.prod m) (inl X Y) = x.inl y := by
  apply Tower.Hom.ext
  intro u
  exact (π_prod l m _).symm.trans (π_inl ..)

theorem map_inr : m.map (l.prod m) (inr X Y) = x.inr y := by
  apply Tower.Hom.ext
  intro u
  exact (π_prod l m _).symm.trans (π_inr ..)

theorem map_pair (k : P.Link Z z) (f : Z ⟶ₕ X) (g : Z ⟶ₕ Y) :
    k.map (l.prod m) (f.pair g) = (k.map l f).prod (k.map m g) := by
  apply Tower.Hom.ext
  intro u
  exact (π_prod l m _).symm.trans (π_pair ..)

theorem base_prod : (l.prod m).base = l.base.prod m.base := by
  apply le_antisymm
  · intro p hp
    have a := (l.prod m).sends l (fst X Y) hp
    have b := (l.prod m).sends m (snd X Y) hp
    rw [map_fst] at a; rw [map_snd] at b; exact ⟨a,b⟩
  · rintro ⟨u,v⟩ ⟨hu,hv⟩
    have a := l.sends (l.prod m) (inl X Y) hu
    have b := m.sends (l.prod m) (inr X Y) hv
    rw [map_inl] at a; rw [map_inr] at b
    have eq : (u,v) = x.inl y u + x.inr y v :=
      (Prod.ext (add_zero _) (zero_add _)).symm
    rw [eq]
    exact Lat.add_mem _ a b

end OAI.NumberTheory.ShaFiniteness.RC.Heat.Link
