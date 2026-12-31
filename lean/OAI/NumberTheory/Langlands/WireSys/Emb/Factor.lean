module

public import OAI.NumberTheory.Langlands.WireSys.Image
public import OAI.NumberTheory.Langlands.RawPP.Hom.PPFactor

/-!
# Factoring embeddings

Besides inclusions and restrictions, using range containment gives a flexible
way to treat subobjects and images in the same fashion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.Emb

variable {C : Ac} [Tensor C] {S T R : WireSys C} {X : C}

theorem hom_injective (f : S.Emb T) : f.Injective :=
  fun _ => f.injective

theorem surjective_iff {f : S.Emb T} : f.Surjective ↔ f.range = ⊤ :=
  ⟨fun h => top_unique fun _ q _ => h q, fun e _ q => by change f.range.mem q; simp [e]⟩

theorem range_comp (g : T.Emb R) (f : S.Emb T) :
    (g.comp f).range = g.image f.range := by
  ext X r
  simp only [mem_range, mem_image, comp_app]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, ⟨p, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨p, rfl⟩

theorem range_comp_le (g : T.Emb R) (f : S.Emb T) :
    (g.comp f).range ≤ g.range :=
  range_le_iff.mpr (fun p => g.app_mem_range (f p))

section Factor

variable (f : S.Emb R) (g : T.Emb R) (h : f.range ≤ g.range)

/-- Factor an embedding through one with larger range. -/
def liftThrough : S.Emb T where
  toHom := f.toHom.liftThrough g.toHom g.hom_injective h
  app_cyl _ _ _ := by
    apply g.injective
    erw [app_cyl, RawPP.Hom.app_liftThrough, RawPP.Hom.app_liftThrough, app_cyl]
  rk_app _ := by erw [← g.rk_app, RawPP.Hom.app_liftThrough, rk_app]

@[simp] theorem app_liftThrough (p : S.pred X) : g (f.liftThrough g h p) = f p :=
  f.toHom.app_liftThrough g.toHom g.hom_injective h p

@[simp] theorem comp_liftThrough : g.comp (f.liftThrough g h) = f :=
  ext (fun p => app_liftThrough f g h p)

theorem range_liftThrough : (f.liftThrough g h).range = g.comap f.range := by
  rw [← g.comap_image (f.liftThrough g h).range, ← range_comp, comp_liftThrough]

end Factor

section Inv

variable (f : S.Emb T) (hf : f.Surjective)

/-- Inverse embedding. -/
def inv : T.Emb S :=
  (Emb.id T).liftThrough f (by rw [surjective_iff.mp hf]; exact le_top)

@[simp] theorem app_inv (q : T.pred X) : f (f.inv hf q) = q :=
  app_liftThrough (.id T) f _ _

@[simp] theorem inv_app (p : S.pred X) : f.inv hf (f p) = p :=
  f.injective (app_inv f hf _)

@[simp] theorem comp_inv : f.comp (f.inv hf) = .id T :=
  ext (fun q => app_inv f hf q)

@[simp] theorem inv_comp : (f.inv hf).comp f = .id S :=
  ext (fun p => inv_app f hf p)

theorem inv_surjective : (f.inv hf).Surjective :=
  fun _ p => ⟨_, inv_app f hf p⟩

end Inv

/-- Restrict codomain to the range. -/
def rangeRestrict (f : S.Emb T) : S.Emb f.range.sys :=
  f.range.lift f (fun p => f.app_mem_range p)

@[simp] theorem incl_rangeRestrict (f : S.Emb T) (p : S.pred X) :
    f.range.incl (f.rangeRestrict p) = f p := rfl

theorem rangeRestrict_surjective (f : S.Emb T) : f.rangeRestrict.Surjective :=
  f.toHom.surjective_rangeRestrict

section Restrict

variable (f : S.Emb T) {U : S.Sub} {V : T.Sub}

/-- Restrict domain and codomain to given subsystems. -/
def restrict (h : U ≤ f.comap V) : U.sys.Emb V.sys :=
  V.lift (f.comp U.incl) (fun p => h (U.incl_mem p))

@[simp] theorem incl_restrict (h : U ≤ f.comap V) (p : U.sys.pred X) :
    V.incl (f.restrict h p) = f (U.incl p) := rfl

theorem surjective_restrict_iff (h : U ≤ f.comap V) :
    (f.restrict h).Surjective ↔ V ≤ f.image U := by
  constructor
  · intro hs X p hp
    obtain ⟨q, hq⟩ := hs (X := X) ⟨p, hp⟩
    exact ⟨_, U.incl_mem q, congrArg V.incl.app hq⟩
  · intro hle X p
    obtain ⟨q, hq, e⟩ := hle (V.incl_mem p)
    exact ⟨⟨q, hq⟩, V.incl.injective e⟩

end Restrict

end OAI.NumberTheory.Langlands.WireSys.Emb
