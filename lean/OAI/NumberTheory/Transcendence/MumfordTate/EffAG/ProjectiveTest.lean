module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SymbolsTest
public import OAI.NumberTheory.Transcendence.Geo.Proj.Vector

/-! # Effective projectivity

For the projectivity notion used here, we can search for embeddings
into projective space. To present projective space we only need the
basic geometry of homogeneous coordinates.

We allow the full flexibility of arbitrary finite index types
by searching over an enumerable type of shapes.

-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.ProjectiveTest

open AGFrame Symbolic

open PSpace Limits PP

structure Shape where
  I : Type
  n : ℕ
  enum : I ≃ Fin n

instance (s : Shape) : Finite s.I := Finite.of_equiv _ s.enum.symm

instance : ERep Shape := .via Shape.n

@[local effect] lemma shapeN :
    Can (INPUT s : Shape, getE s.n) := by
  eff_intro (s,h)
  eff_apply h

@[local effect] lemma shapes : Can (enumerate Shape) := by
  eff_enum_rel fun n s => s.n = n
  · exact fun n => ⟨⟨Fin n,n,.refl _⟩,rfl⟩
  · exact fun _ => ⟨_,rfl⟩
  · eff
  · eff_intro n s e
    eff_rep
    rw [e]; eff

variable {A R : Type} [CommRing A] [CommRing R]

/-- Homogeneous coordinate name: normalized at some chart. -/
def normalized (s : Shape) (x : (PSpace s.I).pt A) (a : Fin s.n → A) : Prop :=
  ∃ i, InChart x i ∧ a = normVec i x ∘ s.enum.symm

variable (s : Shape)

lemma rep_iff (x : (PSpace s.I).pt A) (a) :
    normalized s x a ↔ Rep x (a ∘ s.enum) ∧ ∃ i, a i = 1 := by
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨by simpa [Function.comp_assoc] using h.rep,
      s.enum i,by simpa using h.normVec_self⟩
  · rintro ⟨h,i,hi⟩
    have e : (a ∘ s.enum) (s.enum.symm i) = 1 := by simpa
    have k := (h.inChart_iff (i := s.enum.symm i)).mpr (by rw [e]; exact isUnit_one)
    exact ⟨_,k,funext fun j => by simpa [hi] using (h.mul_normVec k (s.enum.symm j)).symm⟩


lemma exists_normal (a : Fin s.n → A) (ha : ∃ i, a i = 1) :
    ∃ x, normalized s x a := by
  have hu : Unimod (a ∘ s.enum) := by
    obtain ⟨i,h⟩ := ha
    exact unimod_of_isUnit (i := s.enum.symm i) (by simp [h])
  obtain ⟨x,h⟩ := hu.exists_pt
  exact ⟨x,(rep_iff ..).mpr ⟨h,ha⟩⟩

def agree (a b : Fin s.n → A) :=
  (∃ i, a i = 1) ∧ (∃ i, b i = 1) ∧ ∀ i j, a i * b j = a j * b i

lemma agree_iff (a b : Fin s.n → A) :
    agree s a b ↔ ∃ x, normalized s x a ∧ normalized s x b := by
  constructor
  · rintro ⟨ha,hb,h⟩
    obtain ⟨x,hx⟩ := exists_normal s a ha
    obtain ⟨y,hy⟩ := exists_normal s b hb
    have eq : x = y := (((rep_iff ..).mp hx).1.eq_iff_cross
      ((rep_iff ..).mp hy).1).mpr (fun _ _ => h _ _)
    exact ⟨x,hx,eq.symm ▸ hy⟩
  · simp only [rep_iff]
    rintro ⟨x,⟨hx,ha⟩,hy,hb⟩
    exact ⟨ha,hb,fun i j => by simpa using hx.cross hy (s.enum.symm i) (s.enum.symm j)⟩


lemma inChart_ι (i : s.I) (x : (chart i).toScheme.pt A) :
    InChart ((chart i).ι.pt x) i := fun _ _ => (x.hom _).2

lemma schDefChart (i : s.I) :
    SchDef (fun _ _ _ x a => a = normVec i ((chart i).ι.pt x) ∘ s.enum.symm) := by
  intro _ _ _ x
  simp only [Scheme.pt.pt_map]
  refine (Definable.vars_eq_const
    (normVec i ((chart i).ι.pt x) ∘ s.enum.symm)).congr ?_
  intro _ _ _ φ a
  rw [show _ = φ ∘ _ from funext fun j => (inChart_ι s i x).normVec_map φ j]
  rfl

lemma schDef :
    SchDef (fun _ _ _ => normalized s) := by
  unfold normalized
  apply SchDef.any
  intro i
  let Z : SchFT ℤ := {
    X := PSpace s.I
    π := terminal.from _ ≫ (terminalIsTerminal.uniqueUpToIso specZIsTerminal).hom
    sft := .mk }
  have : IsLocallyNoetherian (PSpace s.I) := SFT.instLocallyNoetherian Z
  have : IsSFT (chart i).ι := .mk
  refine ((schDefChart s i).ex (chart i).ι).congr ?_
  intro _ _ _ x a
  constructor
  · rintro ⟨y,rfl,rfl⟩
    exact ⟨inChart_ι s i y,rfl⟩
  · rintro ⟨hx,rfl⟩
    exact ⟨_,x.pt_restrict _ (inChart_iff.mp hx),by rw [x.pt_restrict]⟩


/-! ## Relative projective space -/

variable (Y : SchFT R)

@[implicit_reducible]
def target : SchFT R where
  X := Y.X ⨯ PSpace s.I
  π := prod.fst ≫ Y.π
  sft := .mk

def proj : target s Y ⟶ Y := ⟨prod.fst,rfl⟩

def vectorMap : (target s Y).X ⟶ PSpace s.I := prod.snd


section
variable [AGFrame Y]

instance frame : AGFrame (target s Y) where
  arity := arity Y + s.n
  names _ _ _ a x := names (a ∘ Fin.castAdd _) ((proj s Y).hom.pt x) ∧
    normalized s ((vectorMap s Y).pt x) (a ∘ Fin.natAdd _)
  unique := by
    intro _ _ _ a x y h hx hy
    have h₁ := AGFrame.unique (by simpa) hx.1 hy.1
    have h₂ := ((rep_iff ..).mp hx.2).1.unique ((rep_iff ..).mp hy.2).1
    apply Scheme.pt.ext
    exact prod.hom_ext (congrArg Scheme.pt.hom h₁) (congrArg Scheme.pt.hom h₂)
  exists_name _ _ _ x := by
    obtain ⟨a,h⟩ := exists_name ((proj s Y).hom.pt x)
    obtain ⟨i,g⟩ := exists_inChart ((vectorMap s Y).pt x)
    refine ⟨Fin.append a (normVec i ((vectorMap s Y).pt x) ∘ s.enum.symm), ?_⟩
    rw [append_comp_left,append_comp_right]
    exact ⟨h,i,g,rfl⟩
  definable _ _ _ x :=
    ((((schDef_names Y).pull _).reindex _).and (((schDef s).pull _).reindex _)) x


lemma shares_iff [IsLocalRing A] (t : (Sp R).pt A) (a b) :
    shares (target s Y) t a b ↔
      shares Y t (a ∘ Fin.castAdd s.n) (b ∘ Fin.castAdd _) ∧
      agree s (a ∘ Fin.natAdd (arity Y)) (b ∘ Fin.natAdd _) := by
  rw [agree_iff]
  constructor
  · rintro ⟨x,ha,hb⟩
    exact ⟨⟨(proj s Y).pt x,ha.1,hb.1⟩,_,ha.2,hb.2⟩
  · rintro ⟨⟨y,ha,hb⟩,z,h'a,h'b⟩
    let x : (target s Y).X.pt A := ⟨prod.lift y.1.hom z.hom⟩
    have e : (proj s Y).hom.pt x = y.1 := Scheme.pt.ext (prod.lift_fst ..)
    have f : (vectorMap s Y).pt x = z := Scheme.pt.ext (prod.lift_snd ..)
    have g : (target s Y).π.pt x = t := by rw [← (proj s Y).pt_over, e, y.2]
    rw [← e] at ha hb
    rw [← f] at h'a h'b
    exact ⟨⟨x,g⟩,⟨ha,h'a⟩,hb,h'b⟩
end

@[local effect high] lemma targetArity :
    Can (ER R, ESCH R Y, INPUT s, getE (arity (target s Y))) := by
  eff_intro' R Y s
  eff_change getE (arity Y + s.n); eff

@[local effect] lemma targetData :
    Can (ER R, ESCH R Y, INPUT s, schemeData (target s Y)) := by
  eff_intro' R Y s
  eff_aux eff_apply introScheme
  simp only [shares_iff,agree]; eff


@[local effect] lemma projData :
    Can (ER R, ESCH R Y, INPUT s, getE (proj s Y)) := by
  eff_intro' R Y s
  eff_aux eff_apply introHom
  eff_intro' A ρ G x hx
  eff_apply introNames
  eff_intro b _
  eff_kvia ∃ a, names a x ∧
    shares Y (Sp.pt ρ) (a ∘ Fin.castAdd s.n) b
  · eff
  · let y := (proj s Y).pt ⟨x,hx⟩
    have e (a) (ha : names a x) :
        shares Y (Sp.pt ρ) (a ∘ Fin.castAdd s.n) b ↔ names b y.1 :=
      shares_iff_of_names ha.1
    obtain ⟨a,ha⟩ := exists_name x
    exact ⟨fun ⟨_,h,g⟩ => (e _ h).mp g,fun h => ⟨a,ha,(e _ ha).mpr h⟩⟩

/-! ## Embedding tests -/

variable {Y}

lemma embed_iff {X : SchFT R} (f : X ⟶ Y) (P : MorphismProperty Scheme.{0}) :
    (∃ (ι : Type) (_ : Finite ι) (g : X.X ⟶ PSpace ι), P (prod.lift f.hom g)) ↔
    ∃ (s : Shape) (g : X ⟶ target s Y), g ≫ proj s Y = f ∧ P g.hom := by
  constructor
  · rintro ⟨ι,_,g,h⟩
    obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin ι
    refine ⟨⟨ι,n,e⟩,⟨_,?_⟩,Hom.ext (prod.lift_fst ..),h⟩
    exact (prod.lift_fst_assoc _ _ _).trans f.over

  · rintro ⟨s,g,rfl,h⟩
    exact ⟨_,inferInstance,g.hom ≫ prod.snd, by
      erw [← prod.comp_lift g.hom prod.fst prod.snd, prod.lift_fst_snd, Category.comp_id]
      exact h⟩

theorem tests [SchAPI] [SubAPI] :
    Can (ERING R, ESCH R X Y, INPUT f : X ⟶ Y,
      semi (IsProjective f.hom) ∧ₑ semi (IsQuasiProjective f.hom)) := by
  eff_intro' R X Y f
  eff_split
  · eff_semi_via ∃ (s : Shape) (g : X ⟶ target s Y), g ≫ proj s Y = f ∧ IsClosedImmersion g.hom
    · eff
    · rw [← embed_iff _ @IsClosedImmersion]; exact ⟨fun h => ⟨h⟩,fun h => h.embedding⟩
  · eff_semi_via ∃ (s : Shape) (g : X ⟶ target s Y), g ≫ proj s Y = f ∧ IsImmersion g.hom
    · eff
    · rw [← embed_iff _ @IsImmersion]; exact ⟨fun h => ⟨h,inferInstance⟩,fun h => h.embedding⟩

end OAI.NumberTheory.Transcendence.Effective.ProjectiveTest
