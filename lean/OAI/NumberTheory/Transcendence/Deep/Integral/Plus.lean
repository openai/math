module

public import OAI.NumberTheory.Transcendence.Deep.Integral.Const
public import OAI.NumberTheory.Transcendence.Deep.TraySh.U

/-!
# Resolved valuation-site period trays

The period trays `vCoeffs` further map to their plus resolution
`vPlus`, which is convenient as target when evaluating U. This file
gives notation and naturality.

In the plus resolution we choose the same length as in `vCoeffs`.
When evaluating U via the plus-resolution maps `U.eval`, this means
that one uses at source that same length (one may of course map in
from larger lengths by naturality).

Performance tip: `attribute [local irreducible] PM.tray TraySh.U
TraySh.U.map TraySh.U.base` is helpful for reindexing definitional
identifications. Conversely, annotating shallow projections like
`TrayCoeffs.cdga` with `[local implicit_reducible]` may help with
unification. As usual, avoid e.g. `le_refl .coarse` in arguments
affecting the type of a large term; write `le_refl Cut.coarse`.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence.TrayCoeffs.Map

variable {J : Type*} [Category* J]
variable {S : Sites J} {T : Sites J} {f : T.Map S}
variable {A : TrayCoeffs S} {A' : TrayCoeffs S} {B : TrayCoeffs T} {B' : TrayCoeffs T}
variable {L L' L'' : ℕ∞}

lemma plus_pre (u : Map f A B) (v : A'.Hom A) (h' : L'' ≤ L') (h : L' ≤ L) :
    (u.pre v).plus (h'.trans h) = (u.plus h').pre (v.plus h) := by
  apply arrow_injective
  rw [pre_arrow, ← comp_arrow, ← plus_comp]
  exact plus_congr (by simp) _

lemma plus_post (u : Map f A B) (v : B.Hom B') (h' : L'' ≤ L') (h : L' ≤ L) :
    (u.post v).plus (h'.trans h) = (u.plus h).post (v.plus h') := by
  apply arrow_injective
  rw [post_arrow, ← comp_arrow, ← plus_comp]
  exact plus_congr (by simp) _

end OAI.NumberTheory.Transcendence.TrayCoeffs.Map

namespace OAI.NumberTheory.Transcendence.Deep.PM

attribute [local implicit_reducible] Sites.Map.id Sites.Map.comp Geom.id Geom.comp
attribute [local irreducible] tray
attribute [local irreducible] TraySh.U TraySh.U.map TraySh.U.base

variable (p : ℕ) [Fact p.Prime] (s : Cut) (n : ℕ)
variable {I J : Type*} [Category* I] [Category* J]
variable (G : J ⥤ PairScheme) [Admissible p G]

/-- Period trays with plus resolution. -/
abbrev vPlus := (vCoeffs p s n G).plus s.len

abbrev basePlus : (vCoeffs p s n G).Hom (vPlus p s n G) :=
  (vCoeffs p s n G).plusBase s.len

lemma reindex_vPlus (F : I ⥤ J) :
    (vPlus p s n G).reindex F = vPlus p s n (F ⋙ G) := rfl

lemma reindex_basePlus (F : I ⥤ J) :
    (basePlus p s n G).reindex F = basePlus p s n (F ⋙ G) := rfl

variable {G} {H D : J ⥤ PairScheme} [Admissible p H] [Admissible p D]

abbrev pullPlus (η : G ⟶ H) :
    TrayCoeffs.Map (valSites.preMap η) (vPlus p s n H) (vPlus p s n G) :=
  (pull p s n η).plus le_rfl

lemma pullPlus_base (η : G ⟶ H) :
    (pullPlus p s n η).pre (basePlus p s n H) =
      (pull p s n η).post (basePlus p s n G) :=
  TrayCoeffs.Map.plus_base _ _

lemma pullPlus_isIso (η : G ⟶ H) : (pullPlus p s n η).IsIso :=
  (pull_isIso p s n η).plus _

lemma pullPlus_id : (pullPlus p s n (𝟙 G)).arrow = .id _ :=
  (TrayCoeffs.Map.plus_congr (ψ := .id _) (pull_id p s n) _).trans
    (congrArg TrayCoeffs.Map.arrow (TrayCoeffs.Map.plus_id _ _))

lemma pullPlus_comp (η : G ⟶ H) (ε : H ⟶ D) :
    (pullPlus p s n (η ≫ ε)).arrow =
      (pullPlus p s n η).arrow.comp (pullPlus p s n ε).arrow := by
  unfold pullPlus
  rw [← TrayCoeffs.Map.comp_arrow, ← TrayCoeffs.Map.plus_comp]
  exact TrayCoeffs.Map.plus_congr (pull_comp p s n η ε) _

lemma pullPlus_whiskerLeft (F : I ⥤ J) (η : G ⟶ H) :
    pullPlus p s n (Functor.whiskerLeft F η) = (pullPlus p s n η).reindex F := rfl

variable (G)

lemma pullPlus_whiskerRight {F F' : I ⥤ J} (η : F ⟶ F') :
    pullPlus p s n (Functor.whiskerRight η G) = (vPlus p s n G).preMap η := rfl

section
variable {s n} {t : Cut} {m : ℕ} (k : t ≤ s) (h : m ≤ n)

abbrev lowerPlus : (vPlus p s n G).Hom (vPlus p t m G) :=
  (lowerMap p G k h).plus (Cut.len_mono k)

lemma reindex_lowerPlus (F : I ⥤ J) :
    (lowerPlus p G k h).reindex F = lowerPlus p (F ⋙ G) k h := rfl

lemma lowerPlus_base :
    (lowerPlus p G k h).pre (basePlus p s n G) =
      (lowerMap p G k h).post (basePlus p t m G) :=
  TrayCoeffs.Map.plus_base _ _

variable {G} in
lemma lowerPlus_pull (η : G ⟶ H) :
    (pullPlus p s n η).post (lowerPlus p G k h) =
      (pullPlus p t m η).pre (lowerPlus p H k h) := by
  unfold pullPlus lowerPlus
  rw [← TrayCoeffs.Map.plus_post, lowerMap_pull, ← TrayCoeffs.Map.plus_pre]

lemma lowerPlus_lowerPlus {r : Cut} {d : ℕ} (k' : r ≤ t) (h' : d ≤ m) :
    (lowerPlus p G k h).post (lowerPlus p G k' h') =
      lowerPlus p G (k'.trans k) (h'.trans h) := by
  unfold lowerPlus
  rw [← TrayCoeffs.Map.plus_post, lowerMap_lowerMap]

end

lemma lowerPlus_self : lowerPlus p G (le_refl s) (le_refl n) = .id _ := by
  rw [lowerPlus, lowerMap_self, TrayCoeffs.Map.plus_id]

abbrev φPlus : (vPlus p .coarse n G).Hom (vPlus p .coarse n G) :=
  (φMap p n G).plus le_rfl

lemma reindex_φPlus (F : I ⥤ J) : (φPlus p n G).reindex F = φPlus p n (F ⋙ G) := rfl

lemma φPlus_base :
    (φPlus p n G).pre (basePlus p .coarse n G) =
      (φMap p n G).post (basePlus p .coarse n G) :=
  TrayCoeffs.Map.plus_base _ _

variable {n G} in
lemma φPlus_natural {m : ℕ} {g : (valSites.pre G).Map (valSites.pre H)}
    (u : TrayCoeffs.Map g (vCoeffs p .coarse n H) (vCoeffs p .coarse m G)) :
    (u.plus (le_refl ⊤)).post (φPlus p m G) =
      (u.plus (le_refl ⊤)).pre (φPlus p n H) := by
  unfold φPlus
  rw [← TrayCoeffs.Map.plus_post, φMap_natural, ← TrayCoeffs.Map.plus_pre]

variable {G} in
lemma φPlus_pull (η : G ⟶ H) :
    (pullPlus p .coarse n η).post (φPlus p n G) =
      (pullPlus p .coarse n η).pre (φPlus p n H) :=
  φPlus_natural p _

variable {n} in
lemma φPlus_lower {m : ℕ} (h : m ≤ n) :
    (lowerPlus p G (le_refl Cut.coarse) h).post (φPlus p m G) =
      (lowerPlus p G (le_refl Cut.coarse) h).pre (φPlus p n G) :=
  φPlus_natural p _

/-! ## Scalar action -/

variable {G}
variable {R A : Type} [CommRing R] [CommRing A] [FontaineBase p R] [FontaineBase p A]
variable (u : ValBase G R)

/-- The constant chart gives scalar action by the constant period ring. -/
def scal : (vCoeffs p s n G).cdga.ConstMap (PD p R s.len n) :=
  ((constChart p s n u).pre (basicMap p s n (.id _))).scal

lemma reindex_scal (F : I ⥤ J) : (scal p s n u).reindex F = scal p s n (u.reindex F) :=
  rfl

lemma scal_basic {B : Type*} [CommRing B] (f : B →+* PD p R s.len n) :
    ((constChart p s n u).pre (basicMap p s n f)).scal = (scal p s n u).pre f :=
  rfl

lemma pull_scal (η : G ⟶ H) (v : ValBase H A) (σ : A →+* R)
    (w : v.pull η = u.pre σ) :
    (scal p s n v).Maps (scal p s n u) (PD.map p s.len n σ) (pull p s n η).cdga.arrow := by
  rw [CDGACoeffs.ConstMap.Maps, ← scal_basic, scal, ← TrayCoeffs.Chart.post_scal,
    ← TrayCoeffs.Chart.post_pre, constChart_natural p s n u η v σ w,
    TrayCoeffs.Chart.pre_pre, map_basicMap, RingHom.comp_id]

lemma scal_pre (σ : A →+* R) :
    scal p s n (u.pre σ) = (scal p s n u).pre (PD.map p s.len n σ) := by
  rw [← scal_basic, scal, constChart_pre, TrayCoeffs.Chart.pre_pre, map_basicMap, RingHom.comp_id]

variable {s n} in
lemma lower_scal {t : Cut} {m : ℕ} (k : t ≤ s) (h : m ≤ n) :
    (scal p s n u).Maps (scal p t m u)
      (PD.lower (Cut.len_mono k) (ENat.natCast_le_natCast.mpr h)) (lowerMap p G k h).cdga.arrow := by
  rw [CDGACoeffs.ConstMap.Maps, ← scal_basic, scal, ← TrayCoeffs.Chart.post_scal,
    ← TrayCoeffs.Chart.post_pre, lower_constChart, TrayCoeffs.Chart.pre_pre,
    lower_basicMap, RingHom.comp_id]

lemma φ_scal :
    (scal p .coarse n u).Maps (scal p .coarse n u) PD.φ (φMap p n G).cdga.arrow := by
  rw [CDGACoeffs.ConstMap.Maps, ← scal_basic, scal, ← TrayCoeffs.Chart.post_scal,
    ← TrayCoeffs.Chart.post_pre, φ_constChart, TrayCoeffs.Chart.pre_pre,
    φ_basicMap, RingHom.comp_id]

lemma scal_strict {W : Type} [CommRing W] [StrictBase p W] (σ : W →+* R) :
    (strictChart p s n (u.pre σ)).scal = (scal p s n u).pre (PD.scalar p s.len n σ) := by
  rw [← scal_basic, constChart_strict]

universe v

attribute [local semireducible] tray
lemma scal_const {P : PLRing.{v,v}} {d : PDBase P} (f : d.tray.Hom (cTray p s n R))
    (σ : P.A →+* PD p R s.len n) (h : f.f = σ) :
    ((constChart p s n u).pre f).scal = (scal p s n u).pre σ := by
  subst σ; rfl

lemma scal_stalk (i q) (x : PD p R s.len n) :
    (((scal p s n u).app i).app q x).val.val =
      PD.map p s.len n (show R →+* (ValSite.small (G.obj i)).stalk q from
        ValSite.smallConst (u.π i) q) x := rfl

attribute [local irreducible] tray

def scalPlus : (vPlus p s n G).cdga.ConstMap (PD p R s.len n) :=
  (scal p s n u).post (basePlus p s n G).cdga.arrow

lemma reindex_scalPlus (F : I ⥤ J) :
    (scalPlus p s n u).reindex F = scalPlus p s n (u.reindex F) := rfl

lemma base_scal :
    (scal p s n u).Maps (scalPlus p s n u) (.id _) (basePlus p s n G).cdga.arrow :=
  (scal p s n u).maps_post _

lemma lift_scalPlus {t : Cut} {m : ℕ} (v : ValBase H A)
    {g : (valSites.pre H).Map (valSites.pre G)}
    (f : TrayCoeffs.Map g (vCoeffs p s n G) (vCoeffs p t m H))
    (k : t.len ≤ s.len) (σ)
    (h : (scal p s n u).Maps (scal p t m v) σ f.cdga.arrow) :
    (scalPlus p s n u).Maps (scalPlus p t m v) σ (f.plus k).cdga.arrow := by
  rw [scalPlus, CDGACoeffs.ConstMap.Maps, CDGACoeffs.ConstMap.post_post,
    ← CDGACoeffs.Map.pre_arrow, ← TrayCoeffs.Map.pre_cdga, basePlus,
    TrayCoeffs.Map.plus_base, TrayCoeffs.Map.post_cdga, CDGACoeffs.Map.post_arrow,
    ← CDGACoeffs.ConstMap.post_post, h]
  rfl

lemma pull_scalPlus (η : G ⟶ H) (v : ValBase H A) (σ : A →+* R)
    (w : v.pull η = u.pre σ) :
    (scalPlus p s n v).Maps (scalPlus p s n u) (PD.map p s.len n σ)
      (pullPlus p s n η).cdga.arrow :=
  lift_scalPlus p s n v u _ _ _ (pull_scal p s n u η v σ w)

lemma scalPlus_pre (σ : A →+* R) :
    scalPlus p s n (u.pre σ) = (scalPlus p s n u).pre (PD.map p s.len n σ) := by
  rw [scalPlus, scalPlus, scal_pre]
  rfl

variable {s n} in
lemma lower_scalPlus {t : Cut} {m : ℕ} (k : t ≤ s) (h : m ≤ n) :
    (scalPlus p s n u).Maps (scalPlus p t m u)
      (PD.lower (Cut.len_mono k) (ENat.natCast_le_natCast.mpr h)) (lowerPlus p G k h).cdga.arrow :=
  lift_scalPlus p s n u u _ _ _ (lower_scal p u k h)

lemma φ_scalPlus :
    (scalPlus p .coarse n u).Maps (scalPlus p .coarse n u) PD.φ (φPlus p n G).cdga.arrow :=
  lift_scalPlus p .coarse n u u _ _ _ (φ_scal p n u)

variable (G) in
lemma vPlus_killed (i q) : (p : ((vPlus p s n G).obj i).stalk q) ^ n = 0 := by
  let f := (((basePlus p s n G).app i).app q).f
  rw [← map_natCast f, ← map_pow, (fits_vCoeffs p s n i q).killed, map_zero]

end OAI.NumberTheory.Transcendence.Deep.PM
