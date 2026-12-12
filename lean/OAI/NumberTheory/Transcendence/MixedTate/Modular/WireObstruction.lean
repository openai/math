module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.QuietCone

/-! # Cone obstruction vanishes on the wire for a gauge quiet on curves -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Zeta

open Elliptic Kernel
open Cell hiding castB pullB crossB unitB pullBIso
open DAgm
open Pretriangulated

variable {i j : ℤ}

abbrev Dist (t : Triangle Mot) := t ∈ distTriang Mot

abbrev md (t : Triangle Mot) (h : i+1=j) : Mv t.obj₁ i →ₗ[ℂ] Mv t.obj₃ j :=
  DAgm.δB sQ ℂ t h

abbrev quietAct [HBFinite] (g : Gauge sQ) {A : CellQ} : Module.End ℂ (H A i) :=
  g.actB A i

section
variable [BettiDescent]

/-- Complete the square, remembering both induced cohomology squares. -/
lemma square_md {t u : Triangle Mot} (ht : Dist t) (hu : Dist u)
    (a : t.obj₁ ⟶ u.obj₁) (b : t.obj₂ ⟶ u.obj₂)
    (h : t.mor₁ ≫ b = a ≫ u.mor₁) (e : i+1=j) :
    ∃ c : t.obj₃ ⟶ u.obj₃,
      (∀ x : Mv u.obj₃ j, mp t.mor₂ (mp c x) = mp b (mp u.mor₂ x)) ∧
      (∀ y, mp c (md u e y) = md t e (mp a y)) := by
  obtain ⟨c,h₂,h₃⟩ := complete_distinguished_triangle_morphism t u ht hu a b h
  refine ⟨c, fun x => by rw [← mp_comp, h₂, mp_comp], fun y => ?_⟩
  exact (DAgm.δB_pullB sQ ℂ (show t ⟶ u from ⟨a,b,c,h,h₂,h₃⟩) e y).symm

variable [HBFinite] {g : Gauge sQ}

lemma quiet_mp {A B : Mot} (f : A ⟶ B) (x : Mv B i) :
    quietAct g (mp f x) = mp f (quietAct g x) :=
  actB_pullB ..

/-- Diagram chase across the two sides. -/
lemma quietDesc {R D : Mot} (h : QuietCone g R D) {t} (ht : Dist t)
    (r : R ⟶ t.obj₁) (d : t.obj₂ ⟶ D) (e : i+1=j) (x : Mv D j)
    (hx : quietAct g x = x) (hk : mp t.mor₁ (mp d x) = 0)
    (hz : Subsingleton (Mv D i)) :
    ∃ b y, mp t.mor₂ b = mp d x ∧ md t e y = quietAct g b - b ∧ mp r y = 0 := by
  obtain ⟨_,f,_,hu⟩ := distinguished_cocone_triangle (t.mor₁ ≫ d)
  obtain ⟨_,_,_,hw⟩ := distinguished_cocone_triangle (r ≫ t.mor₁ ≫ d)
  obtain ⟨c,h₁,h₂⟩ := square_md ht hu (𝟙 _) d ((Category.id_comp _).symm) e
  obtain ⟨c',-,h'⟩ := square_md hw hu r (𝟙 _) (Category.comp_id _) e
  rw [← mp_comp] at hk
  obtain ⟨b,hb⟩ := (DAgm.exact_pullB_pullB sQ ℂ j hu x).mp hk
  have hb' : mp f (quietAct g b - b) = 0 := by
    change mp f b = x at hb
    rw [map_sub, ← quiet_mp, hb, hx, sub_self]
  obtain ⟨y,hy⟩ := (DAgm.exact_δB_pullB sQ ℂ hu e _).mp hb'
  change md _ _ _ = _ at hy
  refine ⟨mp c b, y, (h₁ b).trans (congrArg _ hb), ?_, ?_⟩
  · specialize h₂ y
    rw [mp_id, hy, map_sub, ← quiet_mp] at h₂
    exact h₂.symm
  · specialize h' y
    have he : quietAct g (mp c' b) = mp c' b := h ⟨_, _, _, hw⟩ _ _
    rw [hy, map_sub, ← quiet_mp, he, sub_self] at h'
    obtain ⟨z,hz'⟩ := (DAgm.exact_pullB_δB sQ ℂ hw e _).mp h'.symm
    have ez : z = 0 := @Subsingleton.elim (Mv D i) hz z 0
    erw [← hz', ez, map_zero]

end

section
variable {X Y : SmFT ℚ}

private abbrev peel (X : SmFT ℚ) := (mapSingleIso (SmFT.forget ℚ) X).inv

private lemma peel_sp (f : X.toSFT ⟶ Y.toSFT) :
    peel X ≫ mapMap _ (singleMap (⟨f⟩ : X ⟶ Y)) = singleMap f ≫ peel Y := by
  rw [peel, Iso.inv_comp_eq, peel, ← Category.assoc, Iso.eq_comp_inv]
  exact mapSingleIso_naturality ..

open CategoryTheory.Preadditive in
private lemma peel_lift (f : S X.toSFT ⟶ S Y.toSFT) :
    ∃ a : single X ⟶ single Y, peel X ≫ mapMap _ a = f ≫ peel Y := by
  obtain ⟨z,rfl⟩ := singleEquiv.surjective f
  change ∃ a, peel X ≫ mapMap _ a = singleZ z ≫ peel Y
  induction z using FreeAbelianGroup.induction_on with
  | zero => exact ⟨0, by simp⟩
  | of f => exact ⟨_, peel_sp _⟩
  | neg z ih =>
    obtain ⟨a,h⟩ := ih
    exact ⟨-a, by rw [mapMap_neg, comp_neg, h, singleZ_neg, neg_comp]⟩
  | add z z' ih ih' =>
    obtain ⟨a,h⟩ := ih
    obtain ⟨b,h'⟩ := ih'
    exact ⟨a+b, by rw [mapMap_add, comp_add, h, h', singleZ_add, add_comp]⟩

variable [BettiDescent] [HBFinite] {g : Gauge sQ}


lemma quietBridge {R D : Mot} (h : QuietCone g R D)
    (f : S X.toSFT ⟶ S Y.toSFT)
    (r : R ⟶ ms X) (d : ms Y ⟶ D) (e : i+1=j) (x : Mv D j)
    (hx : quietAct g x = x) (hk : hPull f (over d x) = 0)
    (hz : Subsingleton (Mv D i)) :
    ∃ b y, hPull (inCone f) b = over d x ∧
      delta f e (strip X y) = quietAct g b - b ∧ mp r y = 0 := by
  obtain ⟨a,w⟩ := peel_lift f
  have hk' : mp (loc.map a) (mp d x) = 0 := by
    apply (strip X).injective
    rw [map_zero, mp, pullB_Q]
    change hPull (peel X) (hPull (mapMap _ a) _) = _
    rw [← hPull_comp, w, hPull_comp]
    exact hk
  obtain ⟨b,y,hb,hy,hz⟩ := quietDesc h (triangle_distinguished a) r d e x hx hk' hz
  refine ⟨hPull (coneMap _ _ _ _ w) (stripConeB sQ ℂ j a b), y, ?_, ?_, hz⟩
  · rw [← hPull_comp, inCone_coneMap, hPull_comp]
    change mp (loc.map (inCone a)) b = _ at hb
    rw [mp, DAgm.pullB_inCone] at hb
    exact congrArg _ hb
  · have hy' := DAgm.stripConeB_δB sQ ℂ a e y
    rw [← md, hy, map_sub] at hy'
    refine (δS_pullS (SFT.anFunctor Qc) ℂ _ _ _ _ w e y).trans ?_
    change hPull _ (Cell.δB _ _ _ _ _) = _
    rw [← hy', map_sub]
    have act : stripConeB sQ ℂ j a (quietAct g b) = quietAct g (stripConeB sQ ℂ j a b) :=
      stripB_actB ..
    exact congrArg₂ (· - ·) ((congrArg (hPull _) act).trans (g.actB_pull ..).symm) rfl

end

open Modular

variable {O : Orbit} (p : Params O) (X : CycleModel p.M) (m : ℕ)
  [KunB] [BettiDescent] [DAK.TwistCancel]
  [ArDeck] [Bottom] [GaloisTheory] [Reflection]

lemma wire_obstruction (z : FreeAbelianGroup ℤ) (d : Cable X.toModel)
    {g} (h : Light X.toModel m g) (hg : g.chi = 1) :
    ∃ b y, tip p X.toModel m z b = crestH p X.toModel m ∧
      edge p X.toModel m z y = tac (top m) g b - b ∧ d.tr m y = 0 := by
  obtain ⟨C⟩ := exists_crest p X m
  rw [← C.spec]
  obtain ⟨b,y,hb,hy,hz⟩ := quietBridge (X := X.K m) (Y := squareSm X m)
    (Light.body X.toModel h hg) (diag p X.toModel m z) (d.wire m) C.arrow
    (pen_succ m) (generator (bodyGen m))
    (by
      change actB _ _ _ _ = _
      rw [(bodyGen m).act, hg, one_pow, one_smul])
    (by rw [C.spec, diag_crestH])
    ((bodyGen m).pure ℂ _ (by have := pen_succ m; omega))
  exact ⟨b,_,hb,by rw [tac_eq, hg, one_zpow, one_smul]; exact hy,d.tr_kill m y hz⟩

end OAI.NumberTheory.Transcendence.MixedTate.Zeta
