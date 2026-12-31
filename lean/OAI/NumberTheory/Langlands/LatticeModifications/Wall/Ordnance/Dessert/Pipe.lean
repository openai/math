module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Pass
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.KRoof
public import OAI.NumberTheory.Langlands.AG.GD.Transform.GDTransform

/-!
Some rules for carrying a supported WK class.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance.Dessert

open _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S T : Shape R}

open Lamp

variable {k : Type} [Field k] {X Y Z : Node k} {x : X.K} {y : Y.K}
  {f : X.space ⟶ Y.space} {m : GD.Map X.gd Y.gd f}

lemma Carries.transform {g} {n : GD.Map X.gd Y.gd g} (c : Carries m y x)
    (e : Nonempty (GD.Transform m n)) : Carries n y x := by
  obtain ⟨h,rfl⟩ := c
  obtain ⟨u⟩ := e
  have h' : ptMap g ⁻¹' Y.cap ⊆ X.cap := (u.preimage Y.stable).symm.subset.trans h
  have q : Node.Map.Agrees (X := X) (Y := Y) ⟨g,n,h'⟩ ⟨f,m,h⟩ := ⟨u.symm⟩
  exact ⟨h',by rw [q.kPull_eq]⟩

lemma carry (u : X.Map Y) (y) : Carries u.map y (u.kPull y) :=
  ⟨u.sub,rfl⟩

lemma carried (u : Y.Map Z) (s : u.Strict) {z : Z.K}
    (h : Carries (m.trans u.map) z x) :
    Carries m (u.kPull z) x := by
  obtain ⟨p,rfl⟩ := h
  have q : ptMap f ⁻¹' Y.cap ⊆ X.cap := by
    rw [← s]; exact fun _ e => p (by simpa using e)
  exact ⟨q,(Node.Map.kPull_trans ⟨f,m,q⟩ u z).symm⟩

variable {U : Space k} {π : U ⟶ X.space}


lemma descend [WK.StackAPI k] (surj : FpqcSurj π)
    (h : Carries ((X.gd.restrictMap π).trans m) y ((X.fromRestrict π).kPull x)) :
    Carries m y x := by
  obtain ⟨p,e⟩ := h
  have q : ptMap f ⁻¹' Y.cap ⊆ X.cap := by
    intro t h
    obtain ⟨a,rfl⟩ := surj.pt t
    exact p (by simpa using h)
  have i : Function.Bijective (X.fromRestrict π).kPull :=
    WK.StackAPI.restrict X.gd surj rfl
  exact ⟨q, i.1 ((Node.Map.kPull_trans (X.fromRestrict π) ⟨f,m,q⟩ y).symm.trans e)⟩

lemma descend_with [WK.StackAPI k]
    {src} {a : GD.Map X.gd Z.gd src} {z : Z.K}
    {V} {v : V ⟶ Z.space} (surj : ZarSurj v)
    (cz : Carries a z x)
    (localize : ∀ {W : Node k} {w b} (u : GD.Map W.gd X.gd w)
      (n : GD.Map W.gd (Z.gd.restrict v) b) (t : W.K),
      Together (n.trans (Z.gd.restrictMap v)) (u.trans a) →
      Carries n ((Z.fromRestrict v).kPull z) t →
      Carries (u.trans m) y t) :
    Carries m y x := by
  let π := pb.fst src v
  let u := X.gd.restrictMap π
  let n := (u.trans a).lift (f := v) (pb.snd ..) (pb.condition ..).symm
  have e : Together (n.trans (Z.gd.restrictMap v)) (u.trans a) :=
    ⟨(pb.condition ..).symm,rfl⟩
  have c := (cz.trans (carry (X.fromRestrict π) x)).transform e.symm.transform
  apply descend (π := π) (surj.fpqc.base (pb.isPullback ..).flip)
  apply localize (W := X.restrict π) u n _ e
  apply carried (X := X.restrict π) (m := n) (Z.fromRestrict v) rfl
  exact c

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert
