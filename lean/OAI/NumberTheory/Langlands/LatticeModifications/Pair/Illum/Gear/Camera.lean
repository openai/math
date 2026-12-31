module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GearLamp

/-! Camera team interface -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


namespace Gear

open Probe

@[implicit_reducible]
def zeroKm (A : DGCat.{0}) : Gear A A := ⟨_, 𝟭 A.Obj, A.eta_h⟩

/-- Camera team interface. Composition of gel lenses; squares, post and trace. -/
class Gels : Prop where
  symm {A B : DGCat.{0}} {f g : Gear A B} {i} : f.Gel g i → g.Gel f i.symm
  trans {A B : DGCat.{0}} {f g h : Gear A B} {i j} :
    f.Gel g i → g.Gel h j → f.Gel h (i ≪≫ j)
  post {A B C : DGCat.{0}} {f g : Gear A B} {i} :
    f.Gel g i → (h : Gear B C) → (f.seq h).Gel (g.seq h) (Functor.isoWhiskerRight i h.h)
  pre {A B C : DGCat.{0}} {f g : Gear B C} {i} :
    f.Gel g i → (h : Gear A B) → (h.seq f).Gel (h.seq g) (Functor.isoWhiskerLeft h.h i)
  assoc {A B C D : DGCat.{0}} (f : Gear A B) (g : Gear B C) (h : Gear C D) :
    ((f.seq g).seq h).Gel (f.seq (g.seq h)) (.refl _)
  code {A B : DGCat.{0}} {f g : Gear A B} :
    f.code = g.code ↔ ∃ i, f.Gel g i
  peer {A B : DGCat.{0}} {x y : A.Obj} (e : x ≅ y) :
    Gel (.ofStrict (vert B (K := A.bar) x)) (.ofStrict (vert B y))
      ((underlying A B).flip.mapIso e)
  tracePost {σ : Type} {d : σ → ℕ} {C : DGCat.{0}} {M N : Metal}
    (j : Light C M d) (F : M.C ⟶ N.C) (t) :
    (strip (Light.post j F) t).Gel ((strip j t).seq (.ofMap F)) (Light.tracePost ..)



  lampTrace {ι σ : Type} [RoofLaw] [Fintype σ] {d : σ → ℕ} {U : Studio ι} {s : Lab.Stencil σ ι}
    (L : Lab ι) (m : Seal.Mode) (Y : Mint U.heart) (P : U.test.Pencil d s) (t) :
    (strip (U.lamp L m Y P) t).Gel (studio U L m Y (P.f.obj t)) (U.lampTrace L m Y P t)
  hId (A : DGCat.{0}) : (ofMap (𝟙 A)).Gel (zeroKm A) (DMap.hId A)
  hComp {A B C : DGCat.{0}} (F : A ⟶ B) (G : B ⟶ C) :
    (ofMap (F ≫ G)).Gel ((ofMap F).seq (ofMap G)) (DMap.hComp F G)
  frozen {A B : DGCat.{0}} {f g : Gear A B} (e : f.enh = g.enh) (q : f.h = g.h) :
    f.Gel g (eqToIso q)
  light_iso {ι σ : Type} [RoofLaw] [Fintype σ] {d : σ → ℕ} {S : Test ι} {s : Lab.Stencil σ ι}
    (P : S.Pencil d s) (M : Metal) (t) :
    (strip (P.light M) t).Gel (ofStrict (S.atPacket M.C (P.f.obj t)))
      (Functor.isoWhiskerRight (P.light_iso M) ((evaluation _ _).obj t))
  sparseSquare_of_glows {ι σ : Type} [Fintype σ] [SealLaw] [PricingAPI] [PrismLaw]
    {L : Lab ι} {A : Scene L} {m : Seal.Mode}
    {d : σ → ℕ} {M : Metal} {r s : ℝ}
    {D : DGCat.{0}} {F : (A.sec m).C ⟶ D}
    {J : Light (A.sec m).C M d} {K : Light D M d}
    {G : Graph} {R : Roll G (Line ℚ d) M.C.Obj} {g : G.Rep D.Obj}
    (h : A.Ready) (v : M.Good)
    {f : G.Map A.seed} (cover : (A.gen m).Resolves f)
    (w : ((A.gen m).pre f).post F.h ≅ g) (pos : (M.portrait d).Positive R)
    (x : Light.Frame J R ((A.gen m).pre f)) (y : Light.Frame K R g)
    (cost : ∀ z, z ∈ L.tube → ∃ t,
      Light.Glows J ((A.sec m).P.price z) t r ∧
      Light.Glows (F ≫ K) ((A.sec m).P.price z) t s) :
    ∃ p : LampSquare w x y,
      ((ofMap F).seq (ofMap K)).Gel (ofMap J) p.iso



section
variable [Gels] {A B C : DGCat.{0}} {f g h : Gear A B} {i : f.h ≅ g.h} {j : g.h ≅ h.h}

lemma Gel.symm (p : f.Gel g i) : g.Gel f i.symm := Gels.symm p
lemma Gel.trans (p : f.Gel g i) (q : g.Gel h j) : f.Gel h (i ≪≫ j) := Gels.trans p q
lemma Gel.code (p : f.Gel g i) : f.code = g.code := Gels.code.mpr ⟨_, p⟩
lemma Gel.post (p : f.Gel g i) (k : Gear B C) :
    (f.seq k).Gel (g.seq k) (Functor.isoWhiskerRight i k.h) := Gels.post p k
lemma Gel.pre (p : f.Gel g i) (k : Gear C A) :
    (k.seq f).Gel (k.seq g) (Functor.isoWhiskerLeft k.h i) := Gels.pre p k



/-- Slip across reassociations that are identity on h. -/
lemma slideLeft {D : DGCat.{0}} (a : Gear A B) (b : Gear B C) (c : Gear C D)
    {k : Gear A D} {w} :
    ((a.seq b).seq c).Gel k w ↔ (a.seq (b.seq c)).Gel k w := by
  constructor
  · intro h
    have := (Gels.assoc a b c).symm.trans h
    convert this using 2
    apply Iso.ext
    exact (Category.id_comp _).symm
  · intro h
    have := (Gels.assoc a b c).trans h
    convert this using 2
    apply Iso.ext
    exact (Category.id_comp _).symm

lemma slideRight {D : DGCat.{0}} (a : Gear A B) (b : Gear B C) (c : Gear C D)
    {k : Gear A D} {w} :
    k.Gel ((a.seq b).seq c) w ↔ k.Gel (a.seq (b.seq c)) w := by
  constructor
  · intro h
    exact ((slideLeft a b c).mp h.symm).symm
  · intro h
    exact ((slideLeft a b c).mpr h.symm).symm

omit [Gels] in
theorem seq_code (x : Gear A B) (y : Gear B C) :
    (x.seq y).code = x.code ≫ y.code := rfl

omit [Gels] in
theorem ofMap_code (x : A ⟶ B) : (ofMap x).code = x := DMap.mk_rep _


end

variable [Gels] {ι σ : Type} [Fintype σ] [SealLaw] [PricingAPI] [PrismLaw]
  {L : Lab ι} {A : Scene L} {m : Seal.Mode}
  {d : σ → ℕ} {M : Metal} {r s : ℝ}
  {D : DGCat.{0}} {F : (A.sec m).C ⟶ D}
  {J : Light (A.sec m).C M d} {K : Light D M d}
  {G : Graph} {R : Roll G (Line ℚ d) M.C.Obj} {g : G.Rep D.Obj}



lemma sparse (h : A.Ready) (v : M.Good)
    {f : G.Map A.seed} (cover : (A.gen m).Resolves f)
    (w : ((A.gen m).pre f).post F.h ≅ g) (pos : (M.portrait d).Positive R)
    (x : Light.Frame J R ((A.gen m).pre f)) (y : Light.Frame K R g)
    (cost : ∀ z, z ∈ L.tube → ∃ t,
      Light.Glows J ((A.sec m).P.price z) t r ∧
      Light.Glows (F ≫ K) ((A.sec m).P.price z) t s) :
    ∃ p : LampSquare w x y,
      ((ofMap F).seq (ofMap K)).Gel (ofMap J) p.iso ∧
      ∀ t, ((ofMap F).seq (strip K t)).Gel (strip J t) (p.line t) := by
  obtain ⟨p,gel⟩ := Gels.sparseSquare_of_glows h v cover w pos x y cost
  refine ⟨p,gel,fun t => ?_⟩
  exact slideLeft _ _ _ |>.mp (gel.post _)

lemma Gels.square (h : A.Ready) (v : M.Good)
    {f : G.Map A.seed} (cover : (A.gen m).Resolves f)
    (w : ((A.gen m).pre f).post F.h ≅ g) (pos : (M.portrait d).Positive R)
    (x : Light.Frame J R ((A.gen m).pre f)) (y : Light.Frame K R g)
    {c : Lab.Stencil σ ι} (u : c.Covers L)
    (one : Light.Shines J L c (A.sec m).P.price r)
    (two : Light.Shines (F ≫ K) L c (A.sec m).P.price s) :
    ∃ p : LampSquare w x y,
      ∀ t, ((ofMap F).seq (strip K t)).Gel (strip J t) (p.line t) := by
  obtain ⟨p,_,q⟩ := sparse (r := r) (s := s) h v cover w pos x y (by
    intro z hz
    obtain ⟨t,k,rfl⟩ := u hz
    exact ⟨_,one k hz,two k hz⟩)
  exact ⟨p,q⟩

variable {R : Roll A.seed (Line ℚ d) M.C.Obj} {g : A.seed.Rep D.Obj}

lemma lampSquare_of_glows (h : A.Ready) (v : M.Good)
    (w : (A.gen m).post F.h ≅ g) (pos : (M.portrait d).Positive R)
    (x : Light.Frame J R (A.gen m)) (y : Light.Frame K R g)
    (cost : ∀ z, z ∈ L.tube → ∃ t,
      Light.Glows J ((A.sec m).P.price z) t r ∧
      Light.Glows (F ≫ K) ((A.sec m).P.price z) t s) :
    ∃ p : LampSquare w x y,
      ((ofMap F).seq (ofMap K)).Gel (ofMap J) p.iso ∧
      ∀ t, ((ofMap F).seq (strip K t)).Gel (strip J t) (p.line t) := by
  have t : (A.gen m).Resolves (.id _) :=
    ⟨fun i => ⟨i,.refl _,.id _⟩, fun e => e⟩
  exact sparse h v t w pos x y cost

lemma lampSquare (h : A.Ready) (v : M.Good)
    (w : (A.gen m).post F.h ≅ g) (pos : (M.portrait d).Positive R)
    (x : Light.Frame J R (A.gen m)) (y : Light.Frame K R g)
    {c : Lab.Stencil σ ι} (u : c.Covers L)
    (one : Light.Shines J L c (A.sec m).P.price r)
    (two : Light.Shines (F ≫ K) L c (A.sec m).P.price s) :
    ∃ p : LampSquare w x y,
      ((ofMap F).seq (ofMap K)).Gel (ofMap J) p.iso ∧
      ∀ t, ((ofMap F).seq (strip K t)).Gel (strip J t) (p.line t) := by
  refine lampSquare_of_glows (r := r) (s := s) h v w pos x y ?_
  intro z hz
  obtain ⟨t,k,rfl⟩ := u hz
  exact ⟨_,one k hz,two k hz⟩


end Gear


end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
