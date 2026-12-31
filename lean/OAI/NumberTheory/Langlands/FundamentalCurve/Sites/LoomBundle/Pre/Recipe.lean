module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Torsor

/-!
# Glues and operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle

open CategoryTheory

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}


universe u v w

/-- Presheaf of sets. -/
structure Pre (D : Display k) where
  obj : D.Test → Type u
  res {X Y : D.Test} : (X ⟶ Y) → obj Y → obj X
  res_id {X : D.Test} (p) : res (𝟙 X) p = p
  res_comp {X Y Z : D.Test} (f : X ⟶ Y) (g : Y ⟶ Z) (p) :
    res (f ≫ g) p = res f (res g p)

attribute [simp] Pre.res_id Pre.res_comp

namespace Pre

variable (F : Pre.{u} D)

def psh : D.Testᵒᵖ ⥤ Type u where
  obj X := F.obj X.unop
  map f := ↾(F.res f.unop)
  map_id _ := by ext; exact F.res_id _
  map_comp _ _ := by ext; exact F.res_comp ..

def Sheafy : Prop := Presheaf.IsSheaf D.J F.psh

variable {F}

theorem Sheafy.ext (h : F.Sheafy) {a b : F.obj X}
    (e : Locally X (fun _ f => F.res f a = F.res f b)) : a = b :=
  Locally.eq h e


structure Patch (F : Pre D) (X : D.Test) where
  at_ {Y : D.Test} : (Y ⟶ X) → F.obj Y → Prop
  stable {Y Z : D.Test} (f : Y ⟶ X) (s) : at_ f s → ∀ g : Z ⟶ Y, at_ (g ≫ f) (F.res g s)
  unique {Y : D.Test} (f : Y ⟶ X) {s t} : at_ f s → at_ f t → s = t
  covers : Locally X (fun _ f => ∃ s, at_ f s)

def Patch.Fits (p : F.Patch X) (s : F.obj X) : Prop :=
  ∀ ⦃Y⦄ (f : Y ⟶ X) t, p.at_ f t → F.res f s = t

theorem Sheafy.patch (h : F.Sheafy) (p : F.Patch X) : ∃! s, p.Fits s :=
  existsUnique_glue h (fun _ f s => p.at_ f s) p.covers (fun _ f s hs _ => p.stable f s hs)
    (fun _ f _ _ => p.unique f)

theorem ofPatch (patch : ∀ {X} (p : F.Patch X), ∃! s, p.Fits s) : F.Sheafy := by
  apply (isSheaf_iff_isSheaf_of_type ..).mpr
  intro X S hS a ha
  let p : F.Patch X := {
    at_ f s := ∃ h, s = a f h
    stable := by
      rintro Y Z f _ ⟨hf,rfl⟩ g
      have h := S.downward_closed hf g
      have := ha g (𝟙 _) hf h (Category.id_comp _).symm
      exact ⟨h,this.trans (F.res_id _)⟩
    unique := by rintro _ _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; rfl
    covers := Locally.of_sieve hS fun _ f hf => ⟨_, hf, rfl⟩
  }
  obtain ⟨s,hs,hu⟩ := patch p
  refine ⟨s, fun _ f hf => hs f _ ⟨hf,rfl⟩, fun t ht => hu _ ?_⟩
  rintro _ f _ ⟨hf,rfl⟩
  exact ht f hf

variable {G : Pre.{v} D} {H : Pre.{w} D}

/-- Push patch along a map. -/
theorem Sheafy.push (h : G.Sheafy) (a : ∀ X, F.obj X → G.obj X)
    (nat : ∀ {X Y : D.Test} (f : X ⟶ Y) s, G.res f (a _ s) = a _ (F.res f s))
    (p : F.Patch X) :
    ∃! y, ∀ ⦃Y⦄ (f : Y ⟶ X) t, p.at_ f t → G.res f y = a _ t := by
  let q : G.Patch X := {
    at_ f s := ∃ t, p.at_ f t ∧ s = a _ t
    stable := by
      rintro _ _ f _ ⟨t,hf,rfl⟩ g
      exact ⟨_, p.stable f t hf g, nat g t⟩
    unique := by
      rintro _ f _ _ ⟨t,hf,rfl⟩ ⟨u,hf',rfl⟩
      rw [p.unique f hf hf']
    covers := p.covers.mono fun _ _ ⟨t,ht⟩ => ⟨_, t, ht, rfl⟩
  }
  obtain ⟨s,hs,hu⟩ := h.patch q
  refine ⟨s, fun _ f t hf => hs f _ ⟨t,hf,rfl⟩, fun y hy => hu _ ?_⟩
  rintro _ f _ ⟨t,hf,rfl⟩
  exact hy f t hf

/-- Closed condition inside two sheaves. -/
theorem inside (g : G.Sheafy) (h : H.Sheafy)
    (a : ∀ X, F.obj X → G.obj X) (b : ∀ X, F.obj X → H.obj X)
    (na : ∀ {X Y : D.Test} (f : X ⟶ Y) s, G.res f (a _ s) = a _ (F.res f s))
    (nb : ∀ {X Y : D.Test} (f : X ⟶ Y) s, H.res f (b _ s) = b _ (F.res f s))
    (inj : ∀ X (s t : F.obj X), a _ s = a _ t → b _ s = b _ t → s = t)
    (closed : ∀ {X} (y : G.obj X) (z : H.obj X),
      Locally X (fun _ f => ∃ s, G.res f y = a _ s ∧ H.res f z = b _ s) →
      ∃ s, y = a _ s ∧ z = b _ s) : F.Sheafy := by
  refine ofPatch fun {X} p => ?_
  obtain ⟨y,hy,uy⟩ := g.push a na p
  obtain ⟨z,hz,uz⟩ := h.push b nb p
  obtain ⟨s,rfl,rfl⟩ := closed y z (p.covers.mono fun _ f ⟨t,ht⟩ =>
    ⟨t, hy f t ht, hz f t ht⟩)
  refine ⟨s, fun _ f t ht => inj _ _ _ ?_ ?_, fun t ht => inj _ _ _ (uy _ ?_) (uz _ ?_)⟩
  · rw [← na, hy f t ht]
  · rw [← nb, hz f t ht]
  · intro Y f u hu
    rw [na, ht f u hu]
  · intro Y f u hu
    rw [nb, ht f u hu]

def star (D : Display k) : Pre D where
  obj _ := Unit
  res _ _ := ()
  res_id _ := rfl
  res_comp _ _ _ := rfl

theorem star_sheafy : (star D).Sheafy :=
  ofPatch fun _ => ⟨(), fun _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem transport (g : G.Sheafy)
    (a : ∀ X, F.obj X → G.obj X)
    (na : ∀ {X Y : D.Test} (f : X ⟶ Y) s, G.res f (a _ s) = a _ (F.res f s))
    (bij : ∀ X, Function.Bijective (a X)) : F.Sheafy := by
  refine inside g star_sheafy a (fun _ _ => ()) na (fun _ _ => rfl)
    (fun _ _ _ e _ => (bij _).1 e) ?_
  intro X y _ _
  obtain ⟨s,rfl⟩ := (bij X).2 y
  exact ⟨s,rfl,rfl⟩

/-- Operations on sections below a given test (along π). -/
@[ext] structure Op (π : DisplayMap D E) (F : Pre.{u} D) (G : Pre.{v} D) (A : E.Test) where
  run {X : D.Test} (f : π.obj X ⟶ A) : F.obj X → G.obj X
  natural {X Y : D.Test} (g : X ⟶ Y) (f : π.obj Y ⟶ A) (t) :
    G.res g (run f t) = run (π.map g ≫ f) (F.res g t)


def box (π : DisplayMap D E) (F : Pre.{u} D) (G : Pre.{v} D) : Pre E where
  obj := Op π F G
  res f s := { run g := s.run (g ≫ f)
               natural := by intro _ _ _ _ _; rw [s.natural,Category.assoc] }
  res_id s := Op.ext (by simp)
  res_comp _ _ _ := Op.ext (by simp)

theorem box_sheafy [IsSite D] [IsSite E] (π : DisplayMap D E)
    (F : Pre.{u} D) (g : G.Sheafy) : (box π F G).Sheafy := by
  refine ofPatch fun {A} p => ?_
  let q (X) (f : π.obj X ⟶ A) (t : F.obj X) : G.Patch X := {
    at_ h u := ∃ a, p.at_ (π.map h ≫ f) a ∧ u = Op.run a (𝟙 _) (F.res h t)
    stable := by
      rintro Y Z h _ ⟨a,ha,rfl⟩ i
      refine ⟨(box π F G).res (π.map i) a, ?_, ?_⟩
      · rw [π.map_comp,Category.assoc]; exact p.stable _ a ha _
      · erw [Op.natural, F.res_comp]
        change _ = Op.run a (𝟙 _ ≫ _) _
        simp
    unique := by
      rintro Y h _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
      rw [p.unique _ ha hb]
    covers := ((p.covers.pull f).comap π).mono fun _ _ ⟨a,ha⟩ => ⟨_, a, ha, rfl⟩
  }
  choose val fits un using fun X f t => g.patch (q X f t)
  let s : Op π F G A := {
    run := val _
    natural := by
      intro X Y i f t
      apply un
      rintro Z h _ ⟨a,ha,rfl⟩
      rw [← G.res_comp, ← F.res_comp]
      exact fits _ f t _ _ ⟨a, by rw [π.map_comp, Category.assoc]; exact ha,rfl⟩
  }
  refine ⟨s, ?_, ?_⟩
  · intro B f a ha
    apply Op.ext
    funext X i t
    have h : G.res (𝟙 _) (val X (i ≫ f) t) = Op.run a i t :=
      fits _ _ t _ _ ⟨(box π F G).res i a, by
        rw [π.map_id,Category.id_comp]; exact p.stable _ _ ha i, by
        change _ = Op.run a (𝟙 _ ≫ i) _
        simp⟩
    rw [G.res_id] at h
    exact h
  · intro s' hs'
    apply Op.ext
    funext X i t
    apply un
    rintro Y h _ ⟨a,ha,rfl⟩
    erw [Op.natural, ← hs' _ a ha]
    change _ = Op.run s' (𝟙 _ ≫ _) _
    rw [Category.id_comp]

end Pre
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle
