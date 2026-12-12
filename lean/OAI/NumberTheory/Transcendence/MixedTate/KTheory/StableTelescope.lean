module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.StableBlocks
public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Basic
public import OAI.NumberTheory.Transcendence.Geo.Cx.Telescope
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Data.Nat.Pairing

/-!
# Stable homology telescopes

For commutative rings, take the chains of the general linear groups (or the diagonal tori
respectively), at dyadic sizes. Form the telescope of transition maps (`step`):
an appropriate linear combination of doubling, stabilization, and trivial homomorphism,
postcomposed with the permutation average. This gives `TelGL`, `TelTor`, functorially.

Design constraints: in positive homological degree, the telescope should universally
impose additivity for block sum (remove higher weights); in degree zero, each transition
should scale by 1/2. The latter is so the maps from GL homology to K-theory sending
the point to the sum of the diagonal lines can factor through the telescope.
-/

@[expose] public section
noncomputable section

open CategoryTheory Equiv

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable
open Cx

universe u

/-- Schedule of weights to remove (eventually kills every weight ≥2). -/
def schedule (r : ℕ) : ℕ := (Nat.unpair r).1 + 2

lemma schedule_gt (r : ℕ) : 1 < schedule r := by unfold schedule; omega

lemma schedule_cofinal {k : ℕ} (hk : 2 ≤ k) (r : ℕ) : ∃ s ≥ r, schedule s = k :=
  ⟨Nat.pair (k-2) r, Nat.right_le_pair .., by rw [schedule, Nat.unpair_pair]; exact Nat.sub_add_cancel hk⟩

def ca (r : ℕ) : ℚ := (2 - 2 ^ schedule r)⁻¹
def cb (r : ℕ) : ℚ := -(ca r * 2 ^ schedule r)
def cc (r : ℕ) : ℚ := 1/2 - (ca r + cb r)

lemma ca_add_cb (r : ℕ) : ca r * 2 + cb r = 1 := by
  have h : (2:ℚ) < 2 ^ schedule r :=
    pow_one (2:ℚ) ▸ pow_lt_pow_right₀ (by decide) (schedule_gt r)
  rw [cb, ← sub_eq_add_neg, ← mul_sub, ca, inv_mul_cancel₀ (sub_ne_zero.mpr h.ne)]

lemma ca_add_cb_add_cc (r : ℕ) : ca r + cb r + cc r = 1/2 := by
  rw [cc, add_sub_cancel]

lemma cb_add_cc (r : ℕ) : cb r + cc r * 2 = 0 := by
  rw [cc, sub_mul, div_mul_cancel₀ _ (by decide), add_mul, mul_two (cb r),
    ← add_assoc, ca_add_cb]
  abel

/-! ### Functorial block systems -/

instance : Category Blocks.{u} where
  Hom := Blocks.Hom
  id := Blocks.Hom.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev torSystem : CommRingCat.{u} ⥤ Blocks where
  obj R := torus R
  map f := torMap f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev glSystem : CommRingCat.{u} ⥤ Blocks where
  obj R := generalLinear R
  map f := glMap f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

def diagonal : torSystem.{u} ⟶ glSystem where
  app R := torToGL R
  naturality _ _ f := (glMap_comp_torToGL f.hom).symm

/-! ### Chains of a group -/

abbrev Chains (G : Type u) [Monoid G] : Cx.{u} := SC.bar (SingleObj G)

section
variable {G J K : Type u} [Monoid G] [Monoid J] [Monoid K]

def chainsMap (f : G →* J) : Chains G ⟶ Chains J :=
  SC.barMap f.toFunctor

lemma chainsMap_id : chainsMap (.id G) = 𝟙 _ :=
  SC.barMap_id

lemma chainsMap_comp (g : J →* K) (f : G →* J) :
    chainsMap (g.comp f) = chainsMap f ≫ chainsMap g :=
  SC.barMap_comp f.toFunctor g.toFunctor

lemma chainsMap_comm {L : Type u} [Monoid L]
    {f : G →* J} {g : J →* L} {f' : G →* K} {g' : K →* L}
    (h : ∀ x, g (f x) = g' (f' x)) :
    chainsMap f ≫ chainsMap g = chainsMap f' ≫ chainsMap g' := by
  rw [← chainsMap_comp, ← chainsMap_comp]
  exact congrArg _ (MonoidHom.ext h)

end

/-! ### Chains of block systems -/

namespace Blocks

variable (B : Blocks.{u}) {r : ℕ}

abbrev chains (r : ℕ) : Cx := Chains (B.G r)

def permMap (σ : Perm (Rows r)) : B.chains r ⟶ B.chains r :=
  chainsMap (B.perm σ)

/-- Symmetric group average. -/
def avg (r : ℕ) : B.chains r ⟶ B.chains r :=
  (Fintype.card (Perm (Rows r)) : ℚ)⁻¹ • ∑ σ : Perm (Rows r), B.permMap σ

lemma normalized_sum_const {ι M : Type*} [Fintype ι] [Nonempty ι]
    [AddCommMonoid M] [Module ℚ M] (x : M) :
    (Fintype.card ι : ℚ)⁻¹ • ∑ _i : ι, x = x := by
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

lemma permMap_comp (σ τ : Perm (Rows r)) :
    B.permMap σ ≫ B.permMap τ = B.permMap (τ * σ) := by
  unfold permMap
  rw [← chainsMap_comp, ← show B.perm (τ * σ) = (B.perm τ).comp (B.perm σ)
    from MonoidHom.ext (B.perm_mul τ σ)]

lemma perm_avg (σ : Perm (Rows r)) :
    B.permMap σ ≫ B.avg r = B.avg r := by
  rw [avg, Cx.comp_smul, Preadditive.comp_sum]
  simp only [permMap_comp]
  exact congrArg _ (Equiv.sum_comp (Equiv.mulRight σ) B.permMap)

lemma avg_perm (σ : Perm (Rows r)) :
    B.avg r ≫ B.permMap σ = B.avg r := by
  rw [avg, Cx.rat_smul_comp, Preadditive.sum_comp]
  simp only [permMap_comp]
  exact congrArg _ (Equiv.sum_comp (Equiv.mulLeft σ) B.permMap)

lemma avg_comp {Y : Cx} [Y.Scalar ℚ] (f : B.chains r ⟶ Y)
    (h : ∀ σ, B.permMap σ ≫ f = f) :
    B.avg r ≫ f = f := by
  rw [avg, Cx.rat_smul_comp, Preadditive.sum_comp]
  simp only [h]
  exact normalized_sum_const _

lemma avg_idem :
    B.avg r ≫ B.avg r = B.avg r :=
  B.avg_comp _ B.perm_avg

/-- Symmetrized doubling. -/
def D (r : ℕ) : B.chains r ⟶ B.chains (r+1) :=
  chainsMap (B.dbl r) ≫ B.avg (r+1)

/-- Symmetrized stabilization. -/
def S (r : ℕ) : B.chains r ⟶ B.chains (r+1) :=
  chainsMap (B.stab r) ≫ B.avg (r+1)

/-- (Symmetrized) trivial map. -/
def Z (r : ℕ) : B.chains r ⟶ B.chains (r+1) :=
  chainsMap 1 ≫ B.avg (r+1)

/-- Transition. -/
def step (r : ℕ) : B.chains r ⟶ B.chains (r+1) :=
  ca r • B.D r + cb r • B.S r + cc r • B.Z r

lemma step_eq (r : ℕ) :
    B.step r =
      (ca r • chainsMap (B.dbl r) + cb r • chainsMap (B.stab r) + cc r • chainsMap 1)
      ≫ B.avg (r+1) := by
  simp only [step, D, S, Z, Preadditive.add_comp, Cx.rat_smul_comp]

lemma comp_avg_eq {G : Type u} [Monoid G] (σ : Perm (Rows r))
    {f g : G →* B.G r} (h : ∀ x, B.perm σ (f x) = g x) :
    chainsMap g ≫ B.avg r = chainsMap f ≫ B.avg r := by
  have : (B.perm σ).comp f = g := MonoidHom.ext h
  rw [← this, chainsMap_comp, Category.assoc, show chainsMap _ = B.permMap σ from rfl, perm_avg]

lemma perm_D (σ : Perm (Rows r)) :
    B.permMap σ ≫ B.D r = B.D r := by
  rw [D, ← Category.assoc, permMap, ← chainsMap_comp]
  exact B.comp_avg_eq (permHalves σ σ) (fun x ↦ B.perm_block σ σ x x)

lemma perm_S (σ : Perm (Rows r)) :
    B.permMap σ ≫ B.S r = B.S r := by
  rw [S, ← Category.assoc, permMap, ← chainsMap_comp]
  apply B.comp_avg_eq (permHalves σ σ)
  intro x
  rw [stab_apply, perm_block, map_one]
  rfl

lemma perm_Z (σ : Perm (Rows r)) :
    B.permMap σ ≫ B.Z r = B.Z r := by
  rw [Z, ← Category.assoc, permMap, ← chainsMap_comp]
  rfl

lemma perm_step (σ : Perm (Rows r)) :
    B.permMap σ ≫ B.step r = B.step r := by
  simp only [step, Preadditive.comp_add, Cx.comp_smul, perm_D, perm_S, perm_Z]

lemma avg_D :
    B.avg r ≫ B.D r = B.D r :=
  B.avg_comp _ B.perm_D

lemma avg_S :
    B.avg r ≫ B.S r = B.S r :=
  B.avg_comp _ B.perm_S

lemma avg_step :
    B.avg r ≫ B.step r = B.step r :=
  B.avg_comp _ B.perm_step

lemma step_avg :
    B.step r ≫ B.avg (r+1) = B.step r := by
  rw [step_eq, Category.assoc, avg_idem]

/-- Stable homology telescope. -/
abbrev Tel : Cx := Cx.tel B.step

attribute [local instance] Cx.factLinearRat

instance : B.Tel.Scalar ℚ := by infer_instance

namespace Hom

variable {B} {C : Blocks.{u}} (f : B ⟶ C)

lemma perm_naturality (σ : Perm (Rows r)) :
    chainsMap (f.map r) ≫ C.permMap σ = B.permMap σ ≫ chainsMap (f.map r) :=
  chainsMap_comm fun x ↦ (f.map_perm σ x).symm

lemma avg_naturality (r : ℕ) :
    chainsMap (f.map r) ≫ C.avg r = B.avg r ≫ chainsMap (f.map r) := by
  simp only [avg, Cx.comp_smul, Preadditive.comp_sum, Cx.rat_smul_comp,
    Preadditive.sum_comp, perm_naturality]

@[reassoc] lemma dbl_naturality (r : ℕ) :
    chainsMap (f.map r) ≫ chainsMap (C.dbl r) =
      chainsMap (B.dbl r) ≫ chainsMap (f.map (r+1)) :=
  chainsMap_comm fun x ↦ (f.map_dbl x).symm

@[reassoc] lemma stab_naturality (r : ℕ) :
    chainsMap (f.map r) ≫ chainsMap (C.stab r) =
      chainsMap (B.stab r) ≫ chainsMap (f.map (r+1)) :=
  chainsMap_comm fun x ↦ (f.map_stab x).symm

@[reassoc] lemma trivial_naturality (r : ℕ) :
    chainsMap (f.map r) ≫ chainsMap 1 =
      chainsMap 1 ≫ chainsMap (f.map (r+1)) :=
  chainsMap_comm fun _ ↦ (map_one _).symm

lemma step_naturality (r : ℕ) :
    chainsMap (f.map r) ≫ C.step r = B.step r ≫ chainsMap (f.map (r+1)) := by
  simp only [step, Preadditive.comp_add, Cx.comp_smul, D, S, Z, dbl_naturality_assoc,
    stab_naturality_assoc, trivial_naturality_assoc, avg_naturality, Preadditive.add_comp,
    Cx.rat_smul_comp, Category.assoc]

end Hom
end Blocks

/-! ### Diagram version -/

namespace Diagram

variable {I : Type*} [Category* I] (F : I ⥤ Blocks.{u}) {r : ℕ}

@[implicit_reducible]
def chains (r : ℕ) : I ⥤ Cx where
  obj i := (F.obj i).chains r
  map f := chainsMap ((F.map f).map r)
  map_id i := by rw [F.map_id]; exact chainsMap_id
  map_comp f g := by rw [F.map_comp]; exact chainsMap_comp _ _

instance (r : ℕ) : ScalarF ℚ (chains F r) where
  scalar i := inferInstanceAs (((F.obj i).chains r).Scalar ℚ)
  linear f := Hom.linear_rat (chainsMap ((F.map f).map r))

def perm (σ : Perm (Rows r)) : chains F r ⟶ chains F r where
  app i := (F.obj i).permMap σ
  naturality _ _ f := (F.map f).perm_naturality σ

def avg (r : ℕ) : chains F r ⟶ chains F r where
  app i := (F.obj i).avg r
  naturality _ _ f := (F.map f).avg_naturality r

def dbl (r : ℕ) : chains F r ⟶ chains F (r+1) where
  app i := chainsMap ((F.obj i).dbl r)
  naturality _ _ f := (F.map f).dbl_naturality r

def stab (r : ℕ) : chains F r ⟶ chains F (r+1) where
  app i := chainsMap ((F.obj i).stab r)
  naturality _ _ f := (F.map f).stab_naturality r

def trivialMap (r : ℕ) : chains F r ⟶ chains F (r+1) where
  app _ := chainsMap 1
  naturality _ _ f := (F.map f).trivial_naturality r

def step (r : ℕ) : chains F r ⟶ chains F (r+1) where
  app i := (F.obj i).step r
  naturality _ _ f := (F.map f).step_naturality r

/-- Telescope as a diagram of complexes. -/
abbrev Tel : I ⥤ Cx := Cx.telF (step F)

attribute [local instance] Cx.factLinearFRat

instance : ScalarF ℚ (Tel F) := by infer_instance

lemma avg_eq (r : ℕ) :
    avg F r = (Fintype.card (Perm (Rows r)) : ℚ)⁻¹ • ∑ σ : Perm (Rows r), perm F σ := by
  refine NatTrans.ext (funext fun i ↦ ?_)
  simp
  rfl

lemma step_eq (r : ℕ) :
    step F r = (ca r • dbl F r + cb r • stab F r + cc r • trivialMap F r)
      ≫ avg F (r+1) :=
  NatTrans.ext (funext fun i ↦ (F.obj i).step_eq r)

lemma perm_step (σ : Perm (Rows r)) :
    perm F σ ≫ step F r = step F r :=
  NatTrans.ext (funext fun i ↦ (F.obj i).perm_step σ)

lemma avg_step (r : ℕ) :
    avg F r ≫ step F r = step F r :=
  NatTrans.ext (funext fun i ↦ (F.obj i).avg_step)

lemma step_avg (r : ℕ) :
    step F r ≫ avg F (r+1) = step F r :=
  NatTrans.ext (funext fun i ↦ (F.obj i).step_avg)

end Diagram

/-! ### Telescopes as functors on rings -/

variable {r : ℕ} {R S : CommRingCat.{u}}

/-- Chains of the tori at stage `r`. -/
abbrev TorChains (r : ℕ) : CommRingCat.{u} ⥤ Cx := Diagram.chains torSystem r

lemma TorChains_obj (r : ℕ) :
    (TorChains r).obj R = Chains (Tor (Rows r) R) := rfl

lemma TorChains_map (r : ℕ) (f : R ⟶ S) :
    (TorChains r).map f = chainsMap (Tor.map f.hom) := rfl

abbrev torPerm (σ : Perm (Rows r)) : TorChains.{u} r ⟶ TorChains r :=
  Diagram.perm torSystem σ

abbrev torAvg (r : ℕ) : TorChains.{u} r ⟶ TorChains r :=
  Diagram.avg torSystem r

abbrev torDbl (r : ℕ) : TorChains.{u} r ⟶ TorChains (r+1) :=
  Diagram.dbl torSystem r

abbrev torStab (r : ℕ) : TorChains.{u} r ⟶ TorChains (r+1) :=
  Diagram.stab torSystem r

abbrev torTrivial (r : ℕ) : TorChains.{u} r ⟶ TorChains (r+1) :=
  Diagram.trivialMap torSystem r

abbrev torStep (r : ℕ) : TorChains.{u} r ⟶ TorChains (r+1) :=
  Diagram.step torSystem r

/-- Telescope for the tori (`Cx.telF torStep`). -/
abbrev TelTor : CommRingCat.{u} ⥤ Cx := Diagram.Tel torSystem

lemma TelTor_obj : TelTor.obj R = (torus R).Tel := rfl

abbrev intoTelTor (r : ℕ) : TorChains.{u} r ⟶ TelTor :=
  Cx.telF.ι torStep r

lemma torPerm_app (σ : Perm (Rows r)) :
    (torPerm σ).app R = chainsMap (Tor.perm R σ) := rfl

lemma torDbl_app (r : ℕ) :
    (torDbl r).app R = chainsMap ((torus R).dbl r) := rfl

lemma torStab_app (r : ℕ) :
    (torStab r).app R = chainsMap ((torus R).stab r) := rfl

lemma torTrivial_app (r : ℕ) :
    (torTrivial r).app R = chainsMap 1 := rfl

lemma torAvg_eq (r : ℕ) :
    torAvg.{u} r = (Fintype.card (Perm (Rows r)) : ℚ)⁻¹ • ∑ σ : Perm (Rows r), torPerm σ :=
  Diagram.avg_eq torSystem r

lemma torStep_eq (r : ℕ) :
    torStep.{u} r = (ca r • torDbl r + cb r • torStab r + cc r • torTrivial r)
      ≫ torAvg (r+1) :=
  Diagram.step_eq torSystem r

lemma torPerm_step (σ : Perm (Rows r)) :
    torPerm.{u} σ ≫ torStep r = torStep r :=
  Diagram.perm_step torSystem σ

lemma torAvg_step (r : ℕ) :
    torAvg.{u} r ≫ torStep r = torStep r :=
  Diagram.avg_step torSystem r

lemma torStep_avg (r : ℕ) :
    torStep.{u} r ≫ torAvg (r+1) = torStep r :=
  Diagram.step_avg torSystem r

/-- Chains of the general linear groups at stage `r`. -/
abbrev GLChains (r : ℕ) : CommRingCat.{u} ⥤ Cx := Diagram.chains glSystem r

lemma GLChains_obj (r : ℕ) :
    (GLChains r).obj R = Chains (GL (Rows r) R) := rfl

lemma GLChains_map (r : ℕ) (f : R ⟶ S) :
    (GLChains r).map f = chainsMap (Matrix.GeneralLinearGroup.map f.hom) := rfl

abbrev glPerm (σ : Perm (Rows r)) : GLChains.{u} r ⟶ GLChains r :=
  Diagram.perm glSystem σ

abbrev glAvg (r : ℕ) : GLChains.{u} r ⟶ GLChains r :=
  Diagram.avg glSystem r

abbrev glDbl (r : ℕ) : GLChains.{u} r ⟶ GLChains (r+1) :=
  Diagram.dbl glSystem r

abbrev glStab (r : ℕ) : GLChains.{u} r ⟶ GLChains (r+1) :=
  Diagram.stab glSystem r

abbrev glTrivial (r : ℕ) : GLChains.{u} r ⟶ GLChains (r+1) :=
  Diagram.trivialMap glSystem r

abbrev glStep (r : ℕ) : GLChains.{u} r ⟶ GLChains (r+1) :=
  Diagram.step glSystem r

/-- Telescope for the general linear groups (`Cx.telF glStep`). -/
abbrev TelGL : CommRingCat.{u} ⥤ Cx := Diagram.Tel glSystem

lemma TelGL_obj : TelGL.obj R = (generalLinear R).Tel := rfl

abbrev intoTelGL (r : ℕ) : GLChains.{u} r ⟶ TelGL :=
  Cx.telF.ι glStep r

lemma glPerm_app (σ : Perm (Rows r)) :
    (glPerm σ).app R = chainsMap (permGL R σ) := rfl

lemma glDbl_app (r : ℕ) :
    (glDbl r).app R = chainsMap ((generalLinear R).dbl r) := rfl

lemma glStab_app (r : ℕ) :
    (glStab r).app R = chainsMap ((generalLinear R).stab r) := rfl

lemma glTrivial_app (r : ℕ) :
    (glTrivial r).app R = chainsMap 1 := rfl

lemma glAvg_eq (r : ℕ) :
    glAvg.{u} r = (Fintype.card (Perm (Rows r)) : ℚ)⁻¹ • ∑ σ : Perm (Rows r), glPerm σ :=
  Diagram.avg_eq glSystem r

lemma glStep_eq (r : ℕ) :
    glStep.{u} r = (ca r • glDbl r + cb r • glStab r + cc r • glTrivial r)
      ≫ glAvg (r+1) :=
  Diagram.step_eq glSystem r

lemma glPerm_step (σ : Perm (Rows r)) :
    glPerm.{u} σ ≫ glStep r = glStep r :=
  Diagram.perm_step glSystem σ

lemma glAvg_step (r : ℕ) :
    glAvg.{u} r ≫ glStep r = glStep r :=
  Diagram.avg_step glSystem r

lemma glStep_avg (r : ℕ) :
    glStep.{u} r ≫ glAvg (r+1) = glStep r :=
  Diagram.step_avg glSystem r

/-- Inclusion of diagonal matrices. -/
def torToGLChains (r : ℕ) : TorChains.{u} r ⟶ GLChains r where
  app R := chainsMap (Tor.diagonal R _)
  naturality _ _ f := chainsMap_comm fun x ↦ (Tor.map_diagonal f.hom x).symm

lemma torToGLChains_app (r : ℕ) :
    (torToGLChains r).app R = chainsMap (Tor.diagonal R _) := rfl

lemma torToGLChains_perm (σ : Perm (Rows r)) :
    torToGLChains.{u} r ≫ glPerm σ = torPerm σ ≫ torToGLChains r :=
  NatTrans.ext (funext fun R ↦ (diagonal.app R).perm_naturality σ)

lemma torToGLChains_avg (r : ℕ) :
    torToGLChains.{u} r ≫ glAvg r = torAvg r ≫ torToGLChains r :=
  NatTrans.ext (funext fun R ↦ (diagonal.app R).avg_naturality r)

lemma torToGLChains_step (r : ℕ) :
    torToGLChains.{u} r ≫ glStep r = torStep r ≫ torToGLChains (r+1) :=
  NatTrans.ext (funext fun R ↦ (diagonal.app R).step_naturality r)

/-- Inclusion of diagonal matrices, on telescopes. -/
def telDiagonal : TelTor.{u} ⟶ TelGL :=
  Cx.telF.map torToGLChains torToGLChains_step

lemma intoTelTor_telDiagonal (r : ℕ) :
    intoTelTor r ≫ telDiagonal.{u} = torToGLChains r ≫ intoTelGL r :=
  Cx.telF.ι_map _ _ _

/-! ### Units -/

@[implicit_reducible]
def UnitsChains : CommRingCat.{u} ⥤ Cx where
  obj R := Chains Rˣ
  map f := chainsMap (Units.map f.hom.toMonoidHom)
  map_id _ := chainsMap_id
  map_comp f g := chainsMap_comp (Units.map g.hom.toMonoidHom) (Units.map f.hom.toMonoidHom)

lemma UnitsChains_obj : UnitsChains.obj R = Chains Rˣ := rfl

lemma UnitsChains_map (f : R ⟶ S) : UnitsChains.map f = chainsMap (Units.map f.hom.toMonoidHom) := rfl

instance : ScalarF ℚ UnitsChains.{u} where
  scalar R := inferInstanceAs ((Chains Rˣ).Scalar ℚ)
  linear f := Hom.linear_rat (chainsMap (Units.map f.hom.toMonoidHom))

def torScalar (r : ℕ) : UnitsChains.{u} ⟶ TorChains r where
  app R := chainsMap (Tor.scalar R _)
  naturality _ _ _ := chainsMap_comm fun _ ↦ rfl

def torEval (i : Rows r) : TorChains.{u} r ⟶ UnitsChains where
  app R := chainsMap (Tor.eval R i)
  naturality _ _ _ := chainsMap_comm fun _ ↦ rfl

lemma torScalar_torEval (i : Rows r) :
    torScalar.{u} r ≫ torEval i = 𝟙 _ := by
  refine NatTrans.ext (funext fun R ↦ ?_)
  change chainsMap (Tor.scalar R _) ≫ chainsMap (Tor.eval R i) = 𝟙 _
  rw [← chainsMap_comp, Tor.eval_scalar, chainsMap_id]

/-- Identification of the units with the torus at stage zero. -/
abbrev unitsToTor : UnitsChains.{u} ⟶ TorChains 0 := torScalar 0

lemma unitsToTor_app :
    unitsToTor.app R = chainsMap (Tor.scalar R _) := rfl

instance : Subsingleton (Rows 0) := inferInstanceAs (Subsingleton (Fin 1))

lemma torEval_unitsToTor (i : Rows 0) :
    torEval i ≫ unitsToTor.{u} = 𝟙 _ := by
  refine NatTrans.ext (funext fun R ↦ ?_)
  change chainsMap (Tor.eval R i) ≫ chainsMap (Tor.scalar R (Rows 0)) = 𝟙 _
  rw [← chainsMap_comp, Tor.scalar_eval, chainsMap_id]

instance : IsIso (torScalar.{u} 0) :=
  ⟨torEval 0, torScalar_torEval _, torEval_unitsToTor _⟩

def unitsToTelTor : UnitsChains.{u} ⟶ TelTor :=
  unitsToTor ≫ intoTelTor 0

def unitsToGL : UnitsChains.{u} ⟶ GLChains 0 :=
  unitsToTor ≫ torToGLChains 0

lemma unitsToGL_app :
    unitsToGL.app R = chainsMap (Matrix.GeneralLinearGroup.scalar (Rows 0)) := by
  rw [unitsToGL, NatTrans.comp_app, unitsToTor_app, torToGLChains_app, ← chainsMap_comp]
  exact congrArg _ (MonoidHom.ext Tor.diagonal_scalar)

lemma unitsToTelTor_telDiagonal :
    unitsToTelTor ≫ telDiagonal.{u} = unitsToGL ≫ intoTelGL 0 := by
  rw [unitsToTelTor, Category.assoc, intoTelTor_telDiagonal, unitsToGL, Category.assoc]

/-! ### Degree zero -/

section

variable (G : Type u) [Monoid G]

lemma chains_isLE : (Chains G).IsLE 0 :=
  SC.chain_isLE _ _

def point : (Chains G).H 0 := SC.point (SingleObj.star G)

variable {G} {J : Type u} [Monoid J]

@[simp] lemma chainsMap_point (f : G →* J) :
    (chainsMap f).H 0 (point G) = point J :=
  SC.barMap_point f.toFunctor _

lemma vertex_spans (c : (Chains G).E 0) :
    ∃ a : ℚ, a • SC.vertex (SingleObj.star G) = c := by
  induction c using SC.chain_induction with
  | zero => exact ⟨0, zero_smul _ _⟩
  | add c d ih jh =>
    obtain ⟨a, rfl⟩ := ih
    obtain ⟨b, rfl⟩ := jh
    exact ⟨a+b, add_smul ..⟩
  | single n h s a =>
    obtain rfl : n = 0 := by omega
    obtain rfl : s = ComposableArrows.mk₀ (SingleObj.star G) := ComposableArrows.ext₀ rfl
    exact ⟨a, by erw [SC.vertex, ← SC.single_smul, smul_eq_mul, mul_one]⟩

lemma point_spans (x : (Chains G).H 0) : ∃ a : ℚ, a • point G = x := by
  obtain ⟨c, _, rfl⟩ := cl_surj x
  obtain ⟨a, rfl⟩ := vertex_spans c
  exact ⟨a, (cl_smul a (SC.cycle_vertex _)).symm⟩

lemma bijective_of_point (f : (Chains G).H 0 →+ (Chains J).H 0)
    {a : ℚ} (ha : a ≠ 0) (hf : f (point G) = a • point J) :
    Function.Bijective f := by
  let g := (chainsMap (1 : J →* G)).H 0
  constructor
  · apply Function.LeftInverse.injective (g := fun y ↦ a⁻¹ • g y)
    intro x
    obtain ⟨r, rfl⟩ := point_spans x
    dsimp only [g]
    rw [map_rat_smul, hf, smul_comm r a, map_rat_smul, inv_smul_smul₀ ha, map_rat_smul,
      chainsMap_point]
  · intro y
    obtain ⟨r, rfl⟩ := point_spans y
    exact ⟨r • a⁻¹ • point G, by rw [map_rat_smul, map_rat_smul, hf, inv_smul_smul₀ ha]⟩

lemma bijective_chainsMap_zero (f : G →* J) :
    Function.Bijective ((chainsMap f).H 0) :=
  bijective_of_point _ one_ne_zero (by rw [chainsMap_point, one_smul])

end

namespace Blocks

variable (B : Blocks.{u})

lemma avg_point (r : ℕ) :
    (B.avg r).H 0 (point (B.G r)) = point (B.G r) := by
  simp only [avg, Cx.smul_H, Cx.sum_H, AddMonoidHom.smul_apply, AddMonoidHom.finsetSum_apply,
    permMap, chainsMap_point]
  exact normalized_sum_const _

lemma step_point (r : ℕ) :
    (B.step r).H 0 (point (B.G r)) = (1/2 : ℚ) • point (B.G (r+1)) := by
  simp [step, D, S, Z, avg_point, ← add_smul, ca_add_cb_add_cc]

lemma bijective_step_zero (r : ℕ) : Function.Bijective ((B.step r).H 0) :=
  bijective_of_point _ (div_ne_zero one_ne_zero (by decide)) (B.step_point r)

lemma bijective_ι_zero (r : ℕ) : Function.Bijective ((tel.ι B.step r).H 0) :=
  tel.bijective_ι_H B.step B.bijective_step_zero r

lemma tel_isLE : B.Tel.IsLE 0 :=
  tel.isLE fun _ ↦ chains_isLE _

end Blocks

lemma bijective_intoTelTor_zero (r : ℕ) (R : CommRingCat.{u}) :
    Function.Bijective (((intoTelTor r).app R).H 0) :=
  (torus R).bijective_ι_zero r

lemma bijective_intoTelGL_zero (r : ℕ) (R : CommRingCat.{u}) :
    Function.Bijective (((intoTelGL r).app R).H 0) :=
  (generalLinear R).bijective_ι_zero r

/-- Comparison statement for the torus telescope. -/
def UnitsQiso : Prop := ∀ R : CommRingCat.{0}, (unitsToTelTor.app R).Qiso

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable
