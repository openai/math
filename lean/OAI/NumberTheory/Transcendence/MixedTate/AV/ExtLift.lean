module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Limits

/-!
# Lifting maps of groups or 1-motives to vector extensions

Via pullback of extensions and universality.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {G H K : AGp S}

namespace Extension

variable {i : G ⟶ H} {p : H ⟶ K} (h : Extension i p)

include h

lemma mono : Mono i := mono_of_pt_injective i h.inj

lemma epi : Epi p :=
  ⟨fun _ _ e => Hom.ext_local fun s x => by
    obtain ⟨x,rfl⟩ := h.surj s x
    exact congr_pt e x⟩

variable {L P : AGp S} {a : P ⟶ L} {b : P ⟶ H} {f : L ⟶ K}

lemma of_isPullback (w : IsPullback a b f p) (j : G ⟶ P)
    (hj : j ≫ a = 0) (hi : j ≫ b = i) : Extension j a where
  inj s := by
    intro x y e
    apply h.inj s
    simp [← hi, e]
  exact s x := by
    constructor
    · intro e
      have : p.pt s (b.pt s x) = 0 := by
        rw [← AddMonoidHom.comp_apply, ← comp_pt, ← w.w]; simp [e]
      obtain ⟨y,hy⟩ := (h.exact s _).mp this
      exact ⟨y, (ptPullback w).ext ((congr_pt hj y).trans e.symm) ((congr_pt hi y).trans hy)⟩
    · rintro ⟨y,rfl⟩; exact congr_pt hj y
  surj s x := by
    obtain ⟨y,e⟩ := h.surj s (f.pt s x)
    exact ⟨pbPt w x y e.symm, fst_pbPt _ _ _ _⟩

def pullIn (f : L ⟶ K) : G ⟶ pullback f p :=
  pullback.lift 0 i (by rw [zero_comp, h.zero])

@[reassoc (attr := simp)] lemma pullIn_fst (f : L ⟶ K) : h.pullIn f ≫ pullback.fst f p = 0 :=
  pullback.lift_fst ..

@[reassoc (attr := simp)] lemma pullIn_snd (f : L ⟶ K) : h.pullIn f ≫ pullback.snd f p = i :=
  pullback.lift_snd ..

lemma pull (f : L ⟶ K) : Extension (h.pullIn f) (pullback.fst f p) :=
  h.of_isPullback (.of_hasPullback ..) _ (h.pullIn_fst f) (h.pullIn_snd f)

end Extension

namespace VecExt

variable {E : G.VecExt} {F : H.VecExt}

@[implicit_reducible] def pull (F : H.VecExt) (f : G ⟶ H) : G.VecExt where
  total := pullback f F.p
  ker := F.ker
  i := F.seq.pullIn f
  p := pullback.fst f F.p
  vector := F.vector
  seq := F.seq.pull f

def fromPull (F : H.VecExt) (f : G ⟶ H) : (F.pull f).total ⟶ F.total :=
  pullback.snd f F.p

lemma pull_isPullback (F : H.VecExt) (f : G ⟶ H) :
    IsPullback (F.pull f).p (F.fromPull f) f F.p :=
  .of_hasPullback ..

@[reassoc (attr := simp)] lemma fromPull_p (F : H.VecExt) (f : G ⟶ H) :
    F.fromPull f ≫ F.p = (F.pull f).p ≫ f :=
  (F.pull_isPullback f).w.symm

@[reassoc (attr := simp)] lemma i_fromPull (F : H.VecExt) (f : G ⟶ H) :
    (F.pull f).i ≫ F.fromPull f = F.i :=
  F.seq.pullIn_snd f

namespace Universal

variable (hE : E.Universal)

include hE

lemma existsUnique_lift (F : H.VecExt) (f : G ⟶ H) :
    ∃! φ : E.total ⟶ F.total, φ ≫ F.p = E.p ≫ f := by
  obtain ⟨g,hg,hg'⟩ := hE (F.pull f)
  refine ⟨g ≫ F.fromPull f, ?_, ?_⟩
  · dsimp
    rw [Category.assoc, fromPull_p, ← Category.assoc, hg]
  · intro φ hφ
    exact ((F.pull_isPullback f).lift_snd E.p φ hφ.symm).symm.trans
      (congrArg (· ≫ F.fromPull f) (hg' _ ((F.pull_isPullback f).lift_fst _ _ _)))

lemma hom_ext {φ ψ : E.total ⟶ F.total} (e : φ ≫ F.p = ψ ≫ F.p) : φ = ψ :=
  sub_eq_zero.mp ((hE.existsUnique_lift F 0).unique
    (by simp [Preadditive.sub_comp, e]) (by simp))

/-- Canonical lift. -/
def lift (F : H.VecExt) (f : G ⟶ H) : E.total ⟶ F.total :=
  (hE.existsUnique_lift F f).exists.choose

@[reassoc (attr := simp)] lemma lift_p (F : H.VecExt) (f : G ⟶ H) :
    hE.lift F f ≫ F.p = E.p ≫ f :=
  (hE.existsUnique_lift F f).exists.choose_spec

lemma eq_lift {f : G ⟶ H} {φ : E.total ⟶ F.total}
    (e : φ ≫ F.p = E.p ≫ f) : φ = hE.lift F f :=
  hE.hom_ext (by rw [lift_p, e])

@[simp] lemma lift_id : hE.lift E (𝟙 _) = 𝟙 _ := hE.hom_ext (by simp)

@[simp] lemma lift_zero (F : H.VecExt) : hE.lift F 0 = 0 := hE.hom_ext (by simp)

@[simp] lemma lift_add (F : H.VecExt) (f g : G ⟶ H) :
    hE.lift F (f + g) = hE.lift F f + hE.lift F g :=
  hE.hom_ext (by simp [Preadditive.add_comp, Preadditive.comp_add])

@[reassoc (attr := simp)] lemma lift_comp_lift (hF : F.Universal) (W : K.VecExt)
    (f : G ⟶ H) (g : H ⟶ K) :
    hE.lift F f ≫ hF.lift W g = hE.lift W (f ≫ g) :=
  hE.hom_ext (by simp)

@[simps] def liftHom (F : H.VecExt) : (G ⟶ H) →+ (E.total ⟶ F.total) where
  toFun := hE.lift F
  map_zero' := hE.lift_zero F
  map_add' := hE.lift_add F

def liftEnd : G.End →+* E.total.End where
  __ := hE.liftHom E
  map_one' := hE.lift_id
  map_mul' _ _ := (hE.lift_comp_lift hE E ..).symm

@[simp] lemma liftEnd_apply (f : G.End) : hE.liftEnd f = hE.lift E f := rfl

lemma lift_injective (F : H.VecExt) : Function.Injective (hE.lift F) := by
  have := E.seq.epi
  intro f g h
  rw [← cancel_epi E.p, ← hE.lift_p F, ← hE.lift_p F, h]

lemma liftEnd_injective : Function.Injective hE.liftEnd := hE.lift_injective E

@[simps] def liftIso (hF : F.Universal) (e : G ≅ H) : E.total ≅ F.total where
  hom := hE.lift F e.hom
  inv := hF.lift E e.inv
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- Uniqueness of universal extensions. -/
def iso {E' : G.VecExt} (hE' : E'.Universal) : E.total ≅ E'.total :=
  hE.liftIso hE' (Iso.refl _)

@[reassoc (attr := simp)] lemma iso_p {E' : G.VecExt} (hE' : E'.Universal) :
    (hE.iso hE').hom ≫ E'.p = E.p := by simp [iso]

@[reassoc (attr := simp)] lemma iso_inv_p {E' : G.VecExt} (hE' : E'.Universal) :
    (hE.iso hE').inv ≫ E.p = E'.p := by simp [iso]

end Universal
end VecExt
end OAI.NumberTheory.Transcendence.AGp

namespace OAI.NumberTheory.Transcendence.OneMotive.VecExt

variable {k : Type} [Field k] {M : OneMotive k} {H : AGp (Sp k)}

section Pull

variable (M) (F : H.VecExt) (f : M.G ⟶ H) (v : M.Y →+ F.total.ratPt)
  (hv : ∀ y, F.p.pt _ (v y) = f.pt _ (M.u y))

/-- Pull extension back to a 1-motive with prescribed lift of markers. -/
@[implicit_reducible] def ofPull
    (hv : ∀ y, F.p.pt _ (v y) = f.pt _ (M.u y)) : M.VecExt where
  toVecExt := F.pull f
  u := .mk' (fun y => AGp.pbPt (F.pull_isPullback f) (M.u y) (v y) (hv y).symm) (by
    intros; apply (AGp.ptPullback (F.pull_isPullback f)).ext <;> simp)
  projects y := AGp.fst_pbPt (F.pull_isPullback f) _ _ (hv y).symm

lemma fromPull_u (y : M.Y) : (F.fromPull f).pt _ ((ofPull M F f v hv).u y) = v y :=
  AGp.snd_pbPt (F.pull_isPullback f) _ _ (hv y).symm

end Pull

namespace Universal

variable {E : M.VecExt} (hE : E.Universal)

include hE

section General

variable (F : H.VecExt) (f : M.G ⟶ H) (v : M.Y →+ F.total.ratPt)

lemma existsUnique_over (hv : ∀ y, F.p.pt _ (v y) = f.pt _ (M.u y)) :
    ∃! φ : E.total ⟶ F.total, φ ≫ F.p = E.p ≫ f ∧ ∀ y, φ.pt _ (E.u y) = v y := by
  let P := ofPull M F f v hv
  let b : P.total ⟶ F.total := F.fromPull f
  have bu (y) : b.pt _ (P.u y) = v y := fromPull_u ..
  have sq : IsPullback P.p b f F.p := F.pull_isPullback f
  obtain ⟨g,⟨hg, hg'⟩,hu⟩ := hE P
  refine ⟨g ≫ b, ⟨?_, ?_⟩, ?_⟩
  · rw [Category.assoc, ← sq.w, ← Category.assoc, hg]
  · simp [hg', bu]
  · rintro φ ⟨hφ,hφ'⟩
    let l := sq.lift E.p φ hφ.symm
    have h₁ : l ≫ P.p = E.p := sq.lift_fst ..
    have h₂ : l ≫ b = φ := sq.lift_snd ..
    have he : l = g := hu l ⟨h₁, fun y => (AGp.ptPullback sq).ext
      ((AGp.congr_pt h₁ _).trans ((E.projects y).trans (P.projects y).symm))
      ((AGp.congr_pt h₂ _).trans ((hφ' y).trans (bu y).symm))⟩
    rw [← he, h₂]

lemma hom_ext {φ ψ : E.total ⟶ F.total} (h : φ ≫ F.p = ψ ≫ F.p)
    (hu : ∀ y, φ.pt _ (E.u y) = ψ.pt _ (E.u y)) : φ = ψ :=
  sub_eq_zero.mp ((hE.existsUnique_over F 0 0 (by simp)).unique
    (by simp [Preadditive.sub_comp, h, hu]) (by simp))

end General

section Lift
variable {N : OneMotive k} (F : N.VecExt) (f : M.G ⟶ N.G) (g : M.Y →+ N.Y)
  (w : ∀ y, f.pt _ (M.u y) = N.u (g y))

include w

lemma existsUnique_lift :
    ∃! φ : E.total ⟶ F.total,
      φ ≫ F.p = E.p ≫ f ∧ ∀ y, φ.pt _ (E.u y) = F.u (g y) :=
  hE.existsUnique_over F.toVecExt f (F.u.comp g) (by simp [w, F.projects])

/-- Lift a map of 1-motives. -/
def lift (w : ∀ y, f.pt _ (M.u y) = N.u (g y)) : E.total ⟶ F.total :=
  (hE.existsUnique_lift F f g w).exists.choose

@[reassoc (attr := simp)] lemma lift_p :
    hE.lift F f g w ≫ F.p = E.p ≫ f :=
  (hE.existsUnique_lift F f g w).exists.choose_spec.1

@[simp] lemma lift_u (y : M.Y) :
    (hE.lift F f g w).pt _ (E.u y) = F.u (g y) :=
  (hE.existsUnique_lift F f g w).exists.choose_spec.2 y

lemma eq_lift (φ : E.total ⟶ F.total) (h : φ ≫ F.p = E.p ≫ f)
    (hu : ∀ y, φ.pt _ (E.u y) = F.u (g y)) : φ = hE.lift F f g w :=
  hE.hom_ext F.toVecExt (by simp [h]) (by simp [hu])

@[reassoc (attr := simp)] lemma lift_comp_lift (hF : F.Universal) {P : OneMotive k}
    (W : P.VecExt) (f' : N.G ⟶ P.G) (g' : N.Y →+ P.Y)
    (w' : ∀ y, f'.pt _ (N.u y) = P.u (g' y)) :
    hE.lift F f g w ≫ hF.lift W f' g' w' =
      hE.lift W (f ≫ f') (g'.comp g) (by simp [w, w']) :=
  hE.hom_ext W.toVecExt (by simp) (by simp)

end Lift

@[simp] lemma lift_id : hE.lift E (𝟙 _) (.id _) (fun _ => rfl) = 𝟙 _ :=
  hE.hom_ext E.toVecExt (by simp) (by simp)

/-- Uniqueness of universal extensions. -/
def iso {F : M.VecExt} (hF : F.Universal) : E.total ≅ F.total where
  hom := hE.lift F (𝟙 _) (.id _) (fun _ => rfl)
  inv := hF.lift E (𝟙 _) (.id _) (fun _ => rfl)
  hom_inv_id := by simp
  inv_hom_id := by simp

variable {F : M.VecExt} (hF : F.Universal)

@[reassoc (attr := simp)] lemma iso_p : (hE.iso hF).hom ≫ F.p = E.p := by simp [iso]

@[simp] lemma iso_u (y : M.Y) :
    (hE.iso hF).hom.pt _ (E.u y) = F.u y := by simp [iso]

@[reassoc (attr := simp)] lemma iso_inv_p : (hE.iso hF).inv ≫ E.p = F.p := by simp [iso]

@[simp] lemma iso_inv_u (y : M.Y) :
    (hE.iso hF).inv.pt _ (F.u y) = E.u y := by simp [iso]

end Universal

end OAI.NumberTheory.Transcendence.OneMotive.VecExt
