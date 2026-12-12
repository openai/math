module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SmoothLayer
public import OAI.NumberTheory.Transcendence.MixedTate.MT.BettiTensor

/-! # Notation and bridges to the DA layer -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Zeta

open Elliptic Kernel
open Cell hiding castB pullB crossB unitB pullBIso
open DAgm

abbrev sQ := algebraMap ℚ ℂ
abbrev Mot := DAgm ℚ
abbrev loc := Q ℚ
abbrev Mv (M : Mot) (i : ℤ) := M.HB sQ ℂ i

variable {M N P : Mot} {i j k : ℤ} {X Y : SmFT ℚ}

abbrev mp (f : M ⟶ N) : Mv N i →ₗ[ℂ] Mv M i := pullB sQ ℂ i f

abbrev mcross (h : i+j=k) : Mv M i →ₗ[ℂ] Mv N j →ₗ[ℂ] Mv (M ⊗ N) k := crossB sQ ℂ h

lemma mp_cross [BettiDescent] {M' N' : Mot} (f : M' ⟶ M) (g : N' ⟶ N) (h : i+j=k) (x y) :
    mp (f ⊗ₘ g) (mcross h x y) = mcross h (mp f x) (mp g y) :=
  DAgm.pullB_crossB ..

abbrev ms (X : SmFT ℚ) := loc.obj (single X)
abbrev mf (f : X ⟶ Y) : ms X ⟶ ms Y := loc.map (singleMap f)

def strip (X : SmFT ℚ) : Mv (ms X) i ≃ₗ[ℂ] Hs X.toSFT i := stripSingleB sQ ℂ i X

def over (f : ms X ⟶ M) : Mv M i →ₗ[ℂ] Hs X.toSFT i :=
  (strip X).toLinearMap.comp (mp f)

lemma strip_act [HBFinite] (g : BaseGauge sQ) (x : Mv (ms X) i) :
    strip X (actB g (ms X) i x) = g.actB _ _ (strip X x) :=
  stripB_actB ..

lemma over_eq (f : ms X ⟶ M) (x : Mv M i) : over f x = strip X (mp f x) := rfl

def msplit (X Y : SmFT ℚ) : ms (X ⊗ Y) ≅ ms X ⊗ ms Y :=
  loc.mapIso (tensorSingleIso (tensor (SmFT ℚ)) X Y).symm

def joinM (f : ms X ⟶ M) (g : ms Y ⟶ N) : ms (X ⊗ Y) ⟶ M ⊗ N :=
  (msplit X Y).hom ≫ (f ⊗ₘ g)

variable [BettiDescent]

lemma mp_comp (f : M ⟶ N) (g : N ⟶ P) (x : Mv P i) :
    mp (f ≫ g) x = mp f (mp g x) :=
  DAgm.pullB_comp_apply ..

lemma mp_id (x : Mv M i) : mp (𝟙 M) x = x := by
  rw [mp, DAgm.pullB_id]; rfl

lemma mp_add (f g : M ⟶ N) (x : Mv N i) :
    mp (f+g) x = mp f x + mp g x := by
  rw [mp, DAgm.pullB_add]; rfl

def fixedPull (M : Mot) (x : Mv N i) : (M ⟶ N) →+ Mv M i where
  toFun f := mp f x
  map_add' f g := mp_add f g x
  map_zero' := by rw [mp, DAgm.pullB_zero]; rfl

lemma mp_smul (r : ℚ) (f : M ⟶ N) (x : Mv N i) :
    mp (r • f) x = (r : ℂ) • mp f x := by
  rw [Rat.cast_smul_eq_qsmul]; exact map_rat_smul (fixedPull M x) r f

lemma mp_sum {ι : Type*} [Fintype ι] (f : ι → (M ⟶ N)) (x : Mv N i) :
    mp (∑ l, f l) x = ∑ l, mp (f l) x :=
  map_sum (fixedPull M x) _ _

lemma strip_mp (f : X ⟶ Y) (x : Mv (ms Y) i) :
    strip X (mp (mf f) x) = sp f.base (strip Y x) :=
  stripSingleB_pullB ..

lemma over_mf (f : X ⟶ Y) (g : ms Y ⟶ M) (x : Mv M i) :
    over (mf f ≫ g) x = sp f.base (over g x) := by
  rw [over_eq, mp_comp, strip_mp, over_eq]

lemma over_act [HBFinite] (g : BaseGauge sQ) (f : ms X ⟶ M) (x : Mv M i) :
    over f (actB g M i x) = g.actB _ _ (over f x) := by
  rw [over_eq, mp, ← actB_pullB, strip_act, over_eq]

section
omit [BettiDescent]
local notation "F" => SmFT.forget ℚ
local notation "s" => mapSingleIso F

private lemma sSpot (X : SmFT ℚ) :
    Hom.Spot (s X).inv () () (FreeAbelianGroup.of (𝟙 _)) :=
  ⟨⟨mapSingleIso_inv_f .., fun _ h => (h rfl).elim⟩, fun _ h => (h rfl).elim⟩

private lemma tSpot {C : Type*} [Category* C] [MonoidalCategory C] (X Y : C) :
    Hom.Spot (tensorSingleIso (tensor C) X Y).inv () ((), ()) (FreeAbelianGroup.of (𝟙 _)) :=
  ⟨⟨tensorSingleIso_inv_f .., fun _ h => (h rfl).elim⟩, fun _ h => (h rfl).elim⟩

private lemma bridge (X Y : SmFT ℚ) :
    (s (X ⊗ Y)).inv ≫ mapMap F (tensorSingleIso (tensor _) X Y).inv ≫
        (mapMu F (single X) (single Y)).inv =
      (split X.toSFT Y.toSFT).hom ≫ ((s X).inv ⊗ₘ (s Y).inv) := by
  refine Cell.Hom.ext fun _ j =>
    ((sSpot _).comp (((tSpot X Y).map F).comp (mapMu_inv_spot F (single X) (single Y) () ()))).compare
      ((tSpot X.toSFT Y.toSFT).comp ((sSpot X).tensorHom (sSpot Y))) ?_ j
  simp [SmFT.forget_δ]
  rfl
end

lemma over_split (h : i+j=k) (x : Mv (ms X) i) (y : Mv (ms Y) j) :
    over (msplit X Y).hom (mcross h x y) = prod h (strip X x) (strip Y y) := by
  rw [over_eq, mp, msplit, Functor.mapIso_hom, pullB_Q]
  change hPull (mapSingleIso (SmFT.forget ℚ) (X ⊗ Y)).inv
    (hPull (mapMap _ _) (hPull (mapMu (SmFT.forget ℚ) (single X) (single Y)).inv (cross h x y))) = _
  rw [← hPull_comp, ← hPull_comp, Category.assoc, Iso.symm_hom,
    bridge, hPull_comp, prod_eq]
  exact congrArg _ (pullS_crossS ..)

lemma over_join (f : ms X ⟶ M) (g : ms Y ⟶ N) (h : i+j=k) (x y) :
    over (joinM f g) (mcross h x y) = prod h (over f x) (over g y) := by
  rw [joinM, over_eq, mp_comp, mp_cross, ← over_eq, over_split, over_eq, over_eq]

/-! ## Unframed arithmetic -/

variable {A B : CellQ} {w : ℕ}

/-- A based Tate generator. -/
abbrev Orientation (M : Mot) (i : ℤ) (w : ℕ) := M.BasedB sQ i w
variable (p : Orientation M i w)

def generator : Mv M i := p.gen ℂ 1

omit [BettiDescent] in
lemma generator_cast :
    generator p = M.castB sQ i ℚ ℂ (p.gen ℚ 1) := by rw [p.cast, map_one]; rfl

omit [BettiDescent] in
lemma generator_tensor [KunB] {v u : ℕ} (q : Orientation N j v) (h : i+j=k) (h' : w+v=u) :
    generator (p.tensor q h h') = mcross h (generator p) (generator q) :=
  BasedB.tensor_gen ..

omit [BettiDescent] in
lemma generator_ne : generator p ≠ 0 :=
  (map_ne_zero_iff _ (p.gen ℂ).injective).mpr one_ne_zero

variable [HBFinite]

/-- Twisted action. -/
def tac (w : ℤ) (g : Gauge sQ) : Module.End ℂ (H A i) :=
  (g.chi ^ (-w)) • g.actB A i

omit [BettiDescent] in
lemma tac_eq (w : ℤ) (g : Gauge sQ) (x : H A i) :
    tac w g x = (g.chi ^ (-w)) • g.actB A i x := rfl

/-- Tate vector. -/
structure Invariant (w : ℤ) (x : H A i) : Prop where
  rat : RatH x
  fixed (g : Gauge sQ) : tac w g x = x

/-- Arithmetic homomorphism between twisted groups. -/
structure Before (a b : ℤ) (f : H A i →ₗ[ℂ] H B j) : Prop where
  rat {x} : RatH x → RatH (f x)
  equiv (g : Gauge sQ) (x) : f (tac a g x) = tac b g (f x)

omit [BettiDescent] in
lemma Invariant.map {a b : ℤ} {x} {f : H A i →ₗ[ℂ] H B j}
    (hx : Invariant a x) (hf : Before a b f) :
    Invariant b (f x) :=
  ⟨hf.rat hx.rat, fun g => by rw [← hf.equiv, hx.fixed]⟩

section
omit [BettiDescent]

lemma invariant_generator : Invariant w (generator p) :=
  ⟨⟨_,(generator_cast p).symm⟩, fun g => by
    rw [tac_eq]
    change _ • actB _ _ _ _ = _
    rw [p.act, zpow_neg, zpow_natCast, inv_smul_smul₀ (pow_ne_zero _ g.chi_ne_zero)]⟩

namespace Before

lemma comp {a b c : ℤ} {C : CellQ} {f : H A i →ₗ[ℂ] H B j} {r : H B j →ₗ[ℂ] H C k}
    (hr : Before b c r) (hf : Before a b f) :
    Before a c (r ∘ₗ f) :=
  ⟨fun hx => hr.rat (hf.rat hx),
    fun g x => by simp only [LinearMap.comp_apply, hf.equiv, hr.equiv]⟩

lemma pull (a) (f : A ⟶ B) : Before a a (hPull (i := i) f) :=
  ⟨fun hx => hx.pull f,
    fun g x => by rw [tac_eq, tac_eq, map_smul]; congr 1; exact (g.actB_pull ..).symm⟩

lemma stripTo (a) (X : SmFT ℚ) : Before a a (strip (i := i) X).toLinearMap :=
  pull _ _

lemma stripFrom (a) (X : SmFT ℚ) : Before a a (strip (i := i) X).symm.toLinearMap :=
  pull _ _

lemma deltaMap (a) (f : A ⟶ B) (h : i+1=j) : Before a a (delta f h) := by
  refine ⟨?_, fun g x => ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨_, (δS_postS _ ℚ f (algebraMap ℚ ℂ).toAddMonoidHom h x).symm⟩
  · rw [tac_eq, tac_eq, map_smul]
    congr 1; exact (g.actB_δ ..).symm
end Before
end

lemma Before.mpMap (a) (f : M ⟶ N) : Before a a (mp (i := i) f) := by
  refine ⟨?_, fun g x => ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨_, castB_pullB sQ ℚ ℂ i f _⟩
  · rw [tac_eq, tac_eq, map_smul]
    congr 1; exact (actB_pullB ..).symm

lemma invariant_over (f : ms X ⟶ M) : Invariant w (over f (generator p)) :=
  ((invariant_generator p).map (.mpMap _ f)).map (.stripTo ..)

/-! ## Slant by a based factor -/

variable [KunB]

def slant (N : Mot) (e : i+j=k) : Mv (M ⊗ N) k ≃ₗ[ℂ] Mv N j :=
  (p.twist ℂ N e).symm

omit [BettiDescent] [HBFinite] in
lemma slant_symm (e : i+j=k) (x) :
    (slant p N e).symm x = mcross e (generator p) x := p.twist_apply ..

omit [BettiDescent] [HBFinite] in
lemma slant_cross (e : i+j=k) (x) :
    slant p N e (mcross e (generator p) x) = x := by rw [← slant_symm, LinearEquiv.apply_symm_apply]

omit [BettiDescent] in
lemma Before.slantTo (e : i+j=k) {a b : ℤ} (h : a = b+w) :
    Before a b (slant p N e).toLinearMap := by
  constructor
  · rintro _ ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := (p.twist ℚ N e).surjective x
    refine ⟨y, ?_⟩
    change _ = slant _ _ _ ((M ⊗ N).castB sQ k ℚ ℂ _)
    rw [BasedB.twist_apply, DAgm.castB_crossB, ← generator_cast, ← mcross, slant_cross]
  · intro g x
    obtain ⟨y,rfl⟩ := (slant p N e).symm.surjective x
    rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, tac_eq, tac_eq, slant_symm]
    change slant p N e (_ • actB _ _ _ (crossB _ _ _ _ _)) = _
    rw [actB_crossB, p.act, map_smul, map_smul, LinearMap.smul_apply, map_smul,
      ← mcross, slant_cross, smul_smul, ← zpow_natCast, ← zpow_add₀ g.chi_ne_zero,
      show -a + w = -b by omega]


end OAI.NumberTheory.Transcendence.MixedTate.Zeta
