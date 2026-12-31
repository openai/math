module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle.Sheets
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Dense

/-!
# Constant-rank finite locally constant sheaves and their persistence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst

open CategoryTheory Sites LoomBundle

variable {k l : Type} [Field k] [Field l] {D : Display k} {E : Display l}

variable {X Y : D.Test} {W : Pre.{1} D} {I : Type}

/-- Splitting indexed by I. -/
structure Panel (W : Pre.{1} D) (I : Type) (X : D.Test) where
  lab : I → W.obj X
  apart {Y : D.Test} (f : Y ⟶ X) {i j} : W.res f (lab i) = W.res f (lab j) → Y.base.space → i = j
  hit {Y : D.Test} (f : Y ⟶ X) (s : W.obj Y) :
    Locally Y (fun _ g => ∃ i, W.res g s = W.res (g ≫ f) (lab i))

def Splits (W : Pre.{1} D) (I : Type) : Prop :=
  ∀ X, Locally X (fun Y _ => Nonempty (Panel W I Y))

/-- A finite locally constant sheaf (constant rank). -/
def Packet (W : Pre.{1} D) : Prop :=
  W.Sheafy ∧ ∃ I : Type, Finite I ∧ Splits W I

def Panel.res (p : Panel W I X) (f : Y ⟶ X) : Panel W I Y where
  lab i := W.res f (p.lab i)
  apart g _ _ h := p.apart (g ≫ f) (by simpa)
  hit g s := (p.hit (g ≫ f) s).mono (by rintro _ _ ⟨i,h⟩; exact ⟨i,by simpa using h⟩)

variable {e : Retag k l} (v : View e D E)

def scan (V : Pre.{1} E) : Pre.{1} D where
  obj X := V.obj (v.obj X)
  res f := V.res (v.map f)
  res_id _ := by simp
  res_comp _ _ _ := by simp

variable {V : Pre.{1} E} [IsPrest D] [IsPrest E]

theorem Packet.scan_pull (h : Packet V) : Packet (scan v V) := by
  obtain ⟨w,I,hI,k⟩ := h
  refine ⟨v.isSheaf w,I,hI,fun X => (v.comapLocally (k _)).mono ?_⟩
  rintro Y _ ⟨p⟩
  refine ⟨⟨p.lab,fun f => p.apart (v.map f),fun f s => ?_⟩⟩
  refine (v.comapLocally (p.hit (v.map f) s)).mono ?_
  rintro _ g ⟨i,h⟩
  exact ⟨i,(show _ = V.res (v.map (g ≫ f)) _ by rw [v.map_comp]; exact h)⟩

private theorem over (A : E.Test) (g : A ⟶ v.obj X) :
    ∃ (Y : D.Test) (f : Y ⟶ X) (a : A ≅ v.obj Y), a.inv ≫ g = v.map f := by
  obtain ⟨S,A⟩ := A
  obtain ⟨S,rfl⟩ := e.obj_bijective.2 S
  obtain ⟨Y,f,-,hf⟩ := IsPrest.hasLift X (e.pull (baseMap g))
  obtain ⟨b,h,hb⟩ := (IsPrest.cartesian g).exists_lift (v.map f) (𝟙 _)
    (by rw [v.base_map,hf,e.map_pull,Category.id_comp])
  have := (IsPrest.cartesian b).isIso (by rw [hb]; infer_instance)
  exact ⟨_,f,(asIso b).symm,h⟩

variable (t : ∀ X, V.obj (v.obj X) ≃ W.obj X)
  (nat : ∀ {X Y} (f : X ⟶ Y) s, t X (V.res (v.map f) s) = W.res f (t Y s))

include nat in
private theorem up (p : Panel W I X) : Nonempty (Panel V I (v.obj X)) := by
  let l i := (t X).symm (p.lab i)
  refine ⟨⟨l,?_,?_⟩⟩
  · intro A g i j h x
    obtain ⟨Y,f,a,hf⟩ := over v A g
    apply p.apart f _ (locMap a.hom x)
    have d : V.res (v.map f) (l i) = V.res (v.map f) (l j) := by
      rw [←hf,V.res_comp,V.res_comp,h]
    simpa [nat,l] using congrArg (t Y) d
  · have hit {Y} (f : Y ⟶ X) (s) : Locally (v.obj Y)
        (fun _ g => ∃ i, V.res g s = V.res (g ≫ v.map f) (l i)) := by
      refine v.mapLocally (p.hit f (t Y s)) ?_
      rintro Z g ⟨i,h⟩ _ a
      have d : V.res (v.map g) s = V.res (v.map (g ≫ f)) (l i) :=
        (t Z).injective (by rw [nat,nat,h]; dsimp [l]; rw [Equiv.apply_symm_apply])
      exact ⟨i,by rw [V.res_comp,d,← V.res_comp,v.map_comp,Category.assoc]⟩
    intro A g s
    obtain ⟨Y,f,a,hf⟩ := over v A g
    refine ((hit f (V.res a.inv s)).pull a.hom).mono ?_
    rintro _ b ⟨i,h⟩
    rw [←hf,← V.res_comp] at h
    exact ⟨i, by simpa only [Category.assoc,Iso.hom_inv_id,Category.comp_id,
      Iso.hom_inv_id_assoc] using h⟩

variable [IsDenseView v]

include nat in
private theorem rise (hs : V.Sheafy) (h : Packet W) : Packet V := by
  obtain ⟨-,I,hI,r⟩ := h
  have loc (X) : Locally (v.obj X) (fun Y _ => Nonempty (Panel V I Y)) := by
    refine v.mapLocally (r X) ?_
    rintro _ _ ⟨p⟩ _ a
    exact ⟨(up v t nat p).some.res a⟩
  refine ⟨hs,I,hI,fun A => (v.hit A).bind ?_⟩
  rintro _ _ ⟨X,g,-,-⟩
  exact (loc X).pull g

open Opposite

theorem Packet.descend (h : Packet W) :
    ∃ (V : Pre.{1} E), Packet V ∧ ∃ t : ∀ X, V.obj (v.obj X) ≃ W.obj X,
      ∀ {X Y} (f : X ⟶ Y) s, t X (V.res (v.map f) s) = W.res f (t Y s) := by
  have := v.restrictSheaf_isEquivalence (Type 1)
  let S := (v.restrictSheaf (Type 1)).objPreimage ⟨W.psh,h.1⟩
  let V : Pre.{1} E := {
    obj X := S.obj.obj (op X)
    res f := S.obj.map f.op
    res_id _ := by simp
    res_comp _ _ _ := by simp
  }
  let i : (scan v V).psh ≅ W.psh := (sheafToPresheaf _ _).mapIso
    ((v.restrictSheaf (Type 1)).objObjPreimageIso ⟨W.psh,h.1⟩)
  let a X : V.obj (v.obj X) ≃ W.obj X := (i.app (op X)).toEquiv
  have b {X Y} (f : X ⟶ Y) s : a X (V.res (v.map f) s) = W.res f (a Y s) :=
    ConcreteCategory.congr_hom (i.hom.naturality f.op) s
  exact ⟨V,rise v a b S.property h,a,b⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst
