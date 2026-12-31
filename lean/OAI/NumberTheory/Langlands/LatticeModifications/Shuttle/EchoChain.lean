module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Leg.Boot

/-!
# Echo calculus on chains
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open CategoryTheory DG

open CategoryTheory.Functor

section

variable {C D E : Type} [Category.{0} C] [Category.{0} D] [Category.{0} E]
variable {X Y Z T U V : C}
variable {a : X ⟶ Y} {b : Z ⟶ T} {c : U ⟶ V}

/-- `a ≫ b = c` up to echo. -/
def Chord (a : X ⟶ Y) (b : Z ⟶ T) (c : U ⟶ V) : Prop :=
  ∃ f : U ⟶ Z, ∃ e : T ≅ V, Echo a f ∧ f ≫ b ≫ e.hom = c

lemma Chord.comp (a : X ⟶ Y) (b : Y ⟶ Z) : Chord a b (a ≫ b) :=
  ⟨a,.refl _, .refl _,by simp⟩

lemma Chord.echo {A B H I J K : C} {a' : A ⟶ B} {b' : H ⟶ I} {c' : J ⟶ K}
    (h : Chord a b c) (x : Echo a a') (y : Echo b b') (z : Echo c c') : Chord a' b' c' := by
  obtain ⟨f,e,p,rfl⟩ := h
  obtain ⟨j,l,u⟩ := y
  obtain ⟨m,n,w⟩ := z
  refine ⟨m.inv ≫ f ≫ j.hom, l.symm ≪≫ e ≪≫ n,
    (x.symm.trans p).trans (((Echo.pre _).trans (Echo.post _)).symm), ?_⟩
  rw [← cancel_epi m.hom, ← w]
  rw [Category.assoc, Category.assoc, ← Category.assoc j.hom, ← u]
  simp

lemma Chord.map (F : C ⥤ D) (h : Chord a b c) : Chord (F.map a) (F.map b) (F.map c) := by
  obtain ⟨f,e,p,rfl⟩ := h
  exact ⟨F.map f,F.mapIso e,p.map F,by simp⟩

-- Explicitly whiskering chains
def castChain (F : C ⥤ D) : (ℕ ⥤ C) ⥤ (ℕ ⥤ D) :=
  (whiskeringRight _ _ _).obj F

-- Prefer `.whiskerRight` on arrows.
variable {A B H I : ℕ ⥤ C} {f : A ⟶ B} {g : H ⟶ I}

namespace Echo

lemma app (p : Echo f g) (n : ℕ) : Echo (f.app n) (g.app n) :=
  p.map ((evaluation _ _).obj n)

lemma whisker (p : Echo f g) (F : C ⥤ D) : Echo (whiskerRight f F) (whiskerRight g F) :=
  p.map (castChain F)

lemma reroute {F G : C ⥤ D} (e : F ≅ G) (f : A ⟶ B) :
    Echo (whiskerRight f F) (whiskerRight f G) :=
  via ((whiskeringRight ℕ _ _).mapIso e) f

lemma regroup (f : A ⟶ B) (F : C ⥤ D) (G : D ⥤ E) :
    Echo (whiskerRight (whiskerRight f F) G) (whiskerRight f (F ⋙ G)) :=
  refl _

lemma two {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E}
    (e : F ⋙ G ≅ H) (f : A ⟶ B) :
    Echo (whiskerRight (whiskerRight f F) G) (whiskerRight f H) :=
  (regroup ..).trans (reroute e _)

end Echo

def Booted (a : X ⟶ Y) (b : Z ⟶ T) : Prop :=
  ∀ e : Y ≅ T, ∃ i : X ≅ Z, a ≫ e.hom = i.hom ≫ b

lemma Booted.map (h : Booted a b) {F : C ⥤ D} (ff : F.FullyFaithful) :
    Booted (F.map a) (F.map b) := by
  have := ff.full
  have := ff.faithful
  intro e
  obtain ⟨i,w⟩ := h (F.preimageIso e)
  exact ⟨F.mapIso i, by simpa using congrArg F.map w⟩

lemma Booted.echo_left (h : Booted a b) (p : Echo a c) : Booted c b := by
  intro e
  obtain ⟨u,v,w⟩ := p
  obtain ⟨i,t⟩ := h (v ≪≫ e)
  refine ⟨u.symm ≪≫ i,?_⟩
  rw [← cancel_epi u.hom,← Category.assoc, ← w,Category.assoc, ← Iso.trans_hom,t]
  simp

end

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
