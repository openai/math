module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Play
public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Side
import OAI.NumberTheory.Langlands.DG.Graph.QuiverTight

/-!
# Restriction to the generators
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

open CategoryTheory DG Lab

variable {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode}
variable {D : DGCat.{0}}

/-- Restrict an enhanced functor (or transformation) to a quiver. -/
abbrev record {C : DGCat.{0}} {G : Graph} (r : G.Rep C.Obj) (D : DGCat.{0}) :
    Enh C D ⥤ G.Rep D.Obj :=
  underlying C D ⋙ r.postMap

section
variable {C : DGCat.{0}} {G : Graph} (r : Diag G.shape C)

private lemma readLeft (F : Enh C D) {a b} (e : G.edge a b) :
    ((F.comp r).sketch.map e) ≫ 𝟙 _ =
      𝟙 _ ≫ ((record r.sketch D).obj F).map e := by
  rw [Category.comp_id, Category.id_comp]
  exact F.comp_arm r (G.arrow_gen e)

private lemma readMap {F H : Enh C D} (f : F ⟶ H) (a : G.Obj) :
    atV ((r.pre _).h.map f) a ≫ 𝟙 _ =
      𝟙 _ ≫ ((record r.sketch D).map f).app a := by
  rw [Category.comp_id, Category.id_comp]
  exact atV_pre r f a

private lemma readIso :
    Nonempty ((r.pre D).h ⋙ G.sketch D ≅ record r.sketch D) :=
  ⟨NatIso.ofComponents (fun F => Graph.Rep.isoMk (fun _ => .refl _)
    (fun e => readLeft r F e))
    (fun f => Graph.Rep.hom_ext (readMap r f))⟩

end

lemma double_sketch {G : Graph} {x y : Diag G.shape D}
    (n : ∀ a b, D.NoNeg (x.ob a) (y.ob b)) :
    Double (G.sketch D) x y :=
  ⟨fun _ _ h => G.ext_of_neg (fun {_ _} _ => n _ _ (-1) (by decide)) (fun a =>
      congrArg (fun f => f.app a) h), (G.sketch D).map_surjective⟩

/-- Restrict to generators. -/
abbrev logbook (A : Scene L) (m) (D : DGCat.{0}) :
    Enh (A.sec m).C D ⥤ A.seed.Rep D.Obj :=
  record (A.gen m) D

/-- For restriction of diagrams via the seal UP,
a match of ordinary representations suffices. -/
lemma lift_logbook [SealLaw] {E : DGCat.{0}} [Stable D] [Stable E] (r : A.Ready)
    {p : Enh D E} {F : Enh (A.sec m).C E}
    (h : (A.seal m).Ready m p F) (k : A.seed.Rep D.Obj)
    (g : Nonempty (k.post p.h ≅ (logbook A m E).obj F)) :
    ∃ H : Enh (A.sec m).C D,
      Nonempty (p.comp H ≅ F) ∧ Nonempty ((logbook A m D).obj H ≅ k) := by
  obtain ⟨H, u, v⟩ := (r.spec m).lift (k := k.diag) h (by
    apply (sketch_iso (G := A.seed)).mpr
    rw [p.sketch_comp, F.sketch_comp, k.sketch_diag]
    exact g)
  replace v := (sketch_iso (G := A.seed)).mp v
  rw [H.sketch_comp, k.sketch_diag] at v
  exact ⟨H, u, v⟩

set_option backward.isDefEq.lazyProjDelta false in
lemma double_logbook [SealLaw] [Stable D] (r : A.Ready)
    {F H : Enh (A.sec m).C D}
    (e : (A.seal m).Echo m F) (e' : (A.seal m).Echo m H) (o : (A.seal m).Orth F H)
    (n : ∀ a b, D.NoNeg (F.ob ((A.gen m).obj a)) (H.ob ((A.gen m).obj b))) :
    Double (logbook A m D) F H := by
  obtain ⟨i⟩ := readIso (G := A.seed) (D := D) (A.seal m).gen
  refine Double.of_iso (Double.comp ?_ (double_sketch n)) i
  exact (r.spec m).bijective e e' o

section

/-- Restrict a chord of enhanced functors to generators. -/
abbrev listen (A : Scene L) (m) (D : DGCat.{0}) :
    Diag shape ((A.sec m).C ⇉ D) ⥤ Ray (A.seed.Rep D.Obj) :=
  hear _ ⋙ Ray.mapping (logbook A m D)

/-- In the opposite order: restrict, then take the ray. -/
abbrev scorebook (A : Scene L) (m) (D : DGCat.{0}) :
    Enh (A.sec m).C (shape ⤇ D) ⥤ Ray (A.seed.Rep D.Obj) :=
  logbook A m _ ⋙ hearGraph _ _

lemma listenIso : Nonempty (listen A m D ≅ twist .. ⋙ scorebook A m D) :=
  (Scout.on (A.gen m)).swapIso _

end

end OAI.NumberTheory.Langlands.LatticeModifications.Chord
