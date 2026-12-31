module
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Push
public import OAI.NumberTheory.Langlands.DG.LinTrans
public import OAI.NumberTheory.Langlands.DG.Brand.BrandAcross
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Positive

/-!
# Packet enhancement calculus

2-functorial transport from cells on additive packet categories
to cells on their stable Verdier envelopes. Designed in particular
for reliefs.

Uses freely multipliable compare certificates (`Inkpad`), like
untyped code for a 2-isomorphism. No need to fix choices of
functors globally. The public relations `Records`, `Writes`
support flexible parenthesization of packet/derived composites.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Test.Relief

open _root_.CategoryTheory DG
set_option backward.isDefEq.lazyProjDelta false

variable {ι κ ν μ : Type} {S : Test ι} {T : Test κ} {U : Test ν} {V : Test μ}

abbrev Inkpad (S : Test ι) (T : Test κ) := Brand (Enh (lin S.Packet) T.T)

/-- `Records b F X`: X covers F by a comparison with signature b. -/
def Records (b : Inkpad S T) (F : S.Packet ⥤ T.Packet) [F.Additive] (X : Enh S.T T.T) :=
  Brand.Fits b (X.comp S.embed) (T.embed.comp (lin.map F).enh)

variable {F F' F'' : S.Packet ⥤ T.Packet} [F.Additive] [F'.Additive] [F''.Additive]
  {X X' X'' : Enh S.T T.T}

/-- `Writes b c f x`: the enhanced cell x covers the packet cell f,
with source and target comparisons of specified signatures. -/
def Writes (b c : Inkpad S T) (f : F ⟶ F') (x : X ⟶ X') :=
  Brand.Across b c (preMap S.embed x) (postMap T.embed (lin.map2 f))

open Brand

variable {a b c : Inkpad S T} {f : F ⟶ F'} {x : X ⟶ X'}

lemma records_id (S : Test ι) : Records 1 (𝟭 S.Packet) S.T.eta := by
  rw [Records, lin.map_id, Strict.id_enh, DGCat.Obj.eta_comp, DGCat.Obj.comp_eta]
  exact Fits.refl _

lemma records_up [PushLaw] (f : S.Up T) : ∃ b, Records b f.f f.lift :=
  let i := (PushLaw.avatar f).some
  ⟨sig i, fits i⟩

lemma Records.id (h : Records a F X) : Writes a a (𝟙 F) (𝟙 X) := by
  rw [Writes, lin.map2_id, postMap_id, preMap_id]
  exact Fits.id h

lemma Writes.src (h : Writes a b f x) : Records a F X := h.left

lemma Writes.tgt (h : Writes a b f x) : Records b F' X' := h.right

lemma Writes.comp {g : F' ⟶ F''} {y : X' ⟶ X''}
    (h : Writes a b f x) (k : Writes b c g y) :
    Writes a c (f ≫ g) (x ≫ y) := by
  rw [Writes, lin.map2_comp, postMap_comp, preMap_comp]
  exact Across.comp h k

lemma Writes.tip {Y : Enh S.T T.T} (h : Writes a b f x) (e : X' = Y) :
    Writes a b f (x ≫ eqToHom e) := by
  cases e
  rw [eqToHom_refl, Category.comp_id]
  exact h

lemma Writes.tail {Y : Enh S.T T.T} (h : Writes a b f x) (e : Y = X) :
    Writes a b f (eqToHom e ≫ x) := by
  cases e
  rw [eqToHom_refl, Category.id_comp]
  exact h

lemma Writes.add {g : F ⟶ F'} {y : X ⟶ X'}
    (h : Writes a b f x) (k : Writes a b g y) :
    Writes a b (f+g) (x+y) := by
  rw [Writes, lin.map2_add, postMap_add, preMap_add]
  exact Across.add h k

/-- Join signatures when composing (left-to-right order). -/
def join (F : S.Packet ⥤ T.Packet) [F.Additive] (Y : Enh T.T U.T)
    (a : Inkpad S T) (e : Inkpad T U) : Inkpad S U :=
  post Y a * pre (lin.map F).enh e

-- For unit: join 1 b simplifies when F = id;
-- joining a 1 simplifies when Y = eta.
@[simp] lemma join_id (X : Enh S.T T.T) (a : Inkpad S T) :
    join (𝟭 S.Packet) X 1 a = a := by
  rw [join, map_one, one_mul, lin.map_id, Strict.id_enh, pre_eta]

@[simp] lemma join_eta (F : S.Packet ⥤ T.Packet) [F.Additive] (a : Inkpad S T) :
    join F T.T.eta a 1 = a := by
  rw [join, map_one, mul_one, post_eta]

lemma join_assoc (F : S.Packet ⥤ T.Packet) (G : T.Packet ⥤ U.Packet) [F.Additive] [G.Additive]
    (Y : Enh T.T U.T) (Z : Enh U.T V.T) (a : Inkpad S T) (e : Inkpad T U) (g : Inkpad U V) :
    join (F ⋙ G) Z (join F Y a e) g =
      join F (Z.comp Y) a (join G Z e g) := by
  unfold join
  rw [map_mul, map_mul, lin.map_enh_comp, pre_comp, post_comp, pre_post, mul_assoc]

variable {e e' : Inkpad T U} {G G' : T.Packet ⥤ U.Packet} [G.Additive] [G'.Additive]
    {Y Y' : Enh T.T U.T}

lemma Records.comp (h : Records a F X) (k : Records e G Y) :
    Records (join F Y a e) (F ⋙ G) (Y.comp X) := by
  rw [Records, DGCat.Obj.comp_assoc, lin.map_enh_comp]
  exact (h.post Y).cat ((k.pre (lin.map F).enh).adjust rfl (DGCat.Obj.comp_assoc ..))
    (DGCat.Obj.comp_assoc ..).symm

private lemma chain {A : Type} [Category A] {x y p q u v i j : A}
    {f : x ⟶ y} {g : p ⟶ q} {g' : u ⟶ v} {h : i ⟶ j}
    {a b c d : Brand A}
    (l : Across a b f g) (r : Across c d g' h) (t : Aligned g g') :
    Across (a * c) (b * d) f h := by
  cases t
  exact l.trans r

lemma Writes.left {g : G ⟶ G'} {y : Y ⟶ Y'} (k : Writes e e' g y)
    (h : Records a F X) :
    Writes (join F Y a e) (join F Y' a e')
      (Functor.whiskerLeft F g) (preMap X y) := by
  have p := chain (pre_natural y h) (Across.pre k (lin.map F).enh) (preMap_preMap ..)
  exact p.adapt (preMap_preMap ..)
    ((preMap_postMap ..).trans ((lin.map2_left F g).post U.embed).symm)

lemma Writes.right (h : Writes a b f x) (k : Records e G Y) :
    Writes (join F Y a e) (join F' Y b e)
      (Functor.whiskerRight f G) (postMap Y x) := by
  have p := chain (Across.post h Y) (post_natural k (lin.map2 f)) (postMap_postMap ..).symm
  exact p.adapt (preMap_postMap ..).symm
    ((postMap_postMap ..).trans ((lin.map2_right f G).post U.embed).symm)

/-- Ignore name changes on either side. -/
lemma Writes.adapt (h : Writes a b f x)
    {G G' : S.Packet ⥤ T.Packet} [G.Additive] [G'.Additive] {g : G ⟶ G'}
    {Y Y' : Enh S.T T.T} {y : Y ⟶ Y'}
    (p : Aligned f g) (q : Aligned x y) :
    Writes a b g y :=
  Across.adapt h (q.pre _) ((lin.map2_aligned p).post _)

section
variable [MoritaLaw]

lemma Writes.unique (h : Writes a b f x) {y : X ⟶ X'} (k : Writes a b f y) : x = y :=
  (S.pre_embed T.T).bijective X X' |>.injective <| Across.unique h.symm k.symm

lemma writes (h : Records a F X) (k : Records b F' X') (f : F ⟶ F') :
    ∃ x : X ⟶ X', Writes a b f x := by
  obtain ⟨g, e⟩ := h.source k (postMap T.embed (lin.map2 f))
  obtain ⟨x, rfl⟩ := (S.pre_embed T.T).bijective X X' |>.surjective g
  exact ⟨x, e⟩

lemma Writes.iso (h : Writes a b f x) (v : IsIso f) : IsIso x := by
  obtain ⟨y, k⟩ := writes h.tgt h.src (inv f)
  refine ⟨y, ?_, ?_⟩
  · have p := h.comp k
    rw [IsIso.hom_inv_id] at p
    exact p.unique h.src.id
  · have p := k.comp h
    rw [IsIso.inv_hom_id] at p
    exact p.unique h.tgt.id

lemma Writes.vanish (h : Writes a b (0 : F ⟶ F') x) : x = 0 := by
  have p := h.add h
  rw [add_zero] at p
  exact add_left_cancel ((p.unique h).trans (add_zero x).symm)

lemma Writes.agree (h : Writes a b f x)
    {G G' : S.Packet ⥤ T.Packet} [G.Additive] [G'.Additive] {g : G ⟶ G'}
    {Y Y' : Enh S.T T.T} {y : Y ⟶ Y'}
    (k : Writes a b g y) (p : Aligned f g) (l : X = Y) (r : X' = Y') :
    Aligned x y := by
  cases l
  cases r
  exact .of_eq ((h.adapt p .refl).unique k)

end

lemma chopped {A : Type} [Category A] {x y z : A} (e : x = y) (f : y ⟶ z) :
    Aligned (eqToHom e ≫ f) f := by
  cases e
  exact .of_eq (Category.id_comp f)

lemma symbol_of {m : S.Push} (h : m.At m.core.s) :
    ∃ i : m.move.Avatar m.core.T,
      Aligned (preMap S.embed m.core.s ≫ i.hom) (postMap S.embed (lin.map2 m.s)) := by
  obtain ⟨i, s, h, e⟩ := h
  have k : Aligned s (lin.map2 m.s) := by
    apply lin.aligned_at _ rfl
    · intro z
      rw [h, lin.atV_map2]
      exact .refl
    · rw [lin.map_id, Strict.id_enh]
  refine ⟨i, ?_⟩
  exact (Aligned.of_eq e).trans ((chopped _ _).trans (k.post S.embed))

private lemma letter {A : Type} [Category A] {x y z w : A} {f : x ⟶ y} {g : w ⟶ z}
    {i : y ≅ z} (h : Aligned (f ≫ i.hom) g) :
    Across 1 (sig i) f g := by
  cases h
  rw [← sig_refl x, across]
  exact (Category.id_comp _).symm

lemma writes_core [PushLaw] (m : S.Push) : ∃ a : Inkpad S S, Writes 1 a m.s m.core.s :=
  let ⟨i, h⟩ := symbol_of (PushLaw.core m)
  ⟨sig i, letter h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Test.Relief
