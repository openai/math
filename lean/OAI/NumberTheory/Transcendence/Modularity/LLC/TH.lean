module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.CMoves
public import OAI.NumberTheory.Transcendence.Modularity.LLC.TDS
public import OAI.NumberTheory.Transcendence.Modularity.LLC.TContinuous


@[expose] public section

open CategoryTheory AlgebraicGeometry
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open Deep Arith Arith.Local _root_.OAI.NumberTheory.Transcendence.Modularity.LLC.Fiber
open scoped CScalar

variable (p : Nat.Primes)

/-- The system of transition pulls at all levels. -/
abbrev HSys : MovSys.{0} Lvl where
  V m := Et.oneC (Fiber (X m) qbar) p
  act h := Et.pullOneC p (xmap qbar (move h))
  act_K m _ hg := by
    simp only [LvlIndex.lvl_lvl] at hg
    rw [move_trivial _ hg, xmap, Fiber.map_id, Et.pullOneC_id]
  act_mul hg hh := by rw [← Et.pullOneC_comp, ← xmap_comp, move_comp]

/-- Comparison with the literal tensor product. -/
abbrev hEquiv (m : Lvl) :
    (etOne p (X m)).CX ≃ₗ[ℂ] (HSys p).V m :=
  Et.oneCEquiv _ _

lemma act_hEquiv {m n : Lvl} {g} (h : Dom m n g) (x) :
    (HSys p).act h (hEquiv p m x) =
      hEquiv p n ((Et.pullTower p 1 (xmap qbar (move h))).cx x) :=
  Et.pullOneC_oneCEquiv ..

def galRepSmall (m : Lvl) : Representation ℂ GQ ((HSys p).V m) :=
  ((hEquiv p m).conjAlgEquiv ℂ).toMonoidHom.comp (galOneC p (X m))

lemma galRepSmall_hEquiv (m : Lvl) (g) (x) :
    galRepSmall p m g (hEquiv p m x) = hEquiv p m (galOneC p (X m) g x) := by
  change hEquiv p m (galOneC p (X m) g ((hEquiv p m).symm _)) = _
  rw [LinearEquiv.symm_apply_apply]

def galExtra : (HSys p).Extra GQ where
  r := galRepSmall p
  comm {m n _} h σ x := by
    obtain ⟨x,rfl⟩ := (hEquiv p m).surjective x
    change Dom m n _ at h
    rw [act_hEquiv p h, galRepSmall_hEquiv, galRepSmall_hEquiv,
      act_hEquiv p h, galOneC_pull]

/-- The adelic colimit H¹ of generic curves, Tate-twisted. -/
abbrev H : Rep ℂ (GLAd × GQ) := (HSys p).extended (galExtra p)

/-- Inclusion from the finite level. -/
def iH (m : Lvl) : (etOne p (X m)).CX →ₗ[ℂ] H p :=
  (HSys p).incl m ∘ₗ (hEquiv p m).toLinearMap

lemma iH_def (m x) : iH p m x = (HSys p).incl m (hEquiv p m x) := rfl

lemma H_ad (g) : (H p).ρ (g, 1) = (HSys p).colim.ρ g :=
  (HSys p).extended_one_right (galExtra p) g

lemma H_smooth : ((H p).pull (MonoidHom.inl _ _)).IsSmooth := by
  intro x
  exact ((HSys p).smooth x).mono fun g h => by
    change (H p).ρ (g, 1) _ = _
    rw [H_ad]; exact h

lemma exists_iH (x : H p) : ∃ m y, iH p m y = x := by
  obtain ⟨m,x,rfl⟩ := (HSys p).exists_incl x
  obtain ⟨x,rfl⟩ := (hEquiv p m).surjective x
  exact ⟨_,x,rfl⟩

lemma ad_iH {m n : Lvl} {g} (h : Dom m n g) (x) :
    (H p).ρ (g, 1) (iH p m x) =
      iH p n ((Et.pullTower p 1 (xmap qbar (move h))).cx x) := by
  rw [H_ad, iH_def, (HSys p).ρ_incl _ h, act_hEquiv p h]
  rfl

lemma gal_iH (m σ x) :
    (H p).ρ (1, σ) (iH p m x) = iH p m (galOneC p (X m) σ x) := by
  rw [(HSys p).extended_one_left, iH_def, (HSys p).extra_incl]
  exact congrArg _ (galRepSmall_hEquiv ..)

lemma H_continuous [EtCellContinuous.{0}] [EtFinite] (l : H p →ₗ[ℂ] ℂ) (x) :
    Continuous (fun σ => (ιp p).symm (l ((H p).ρ (1, σ) x))) := by
  obtain ⟨m,x,rfl⟩ := exists_iH p x
  simp_rw [gal_iH p m _ x]
  have : IsSFT (toZ (X m)) := ⟨⟩
  exact continuous_galOneC _ _ (l ∘ₗ iH p m) x

variable (q : Nat.Primes) (d : ℕ)

def inertiaLoc : inertia q →* GQ :=
  (loc q).comp (inertia q).subtype

abbrev depthExtra : ((HSys p).depth q d).Extra (inertia q) :=
  ((galExtra p).pull (inertiaLoc q)).depth q d

/-- Colimit at fixed q-depth, displaying the extra inertia action. -/
abbrev Hdepth : Rep ℂ (GLAd.Away {q} × GLq.K q × inertia q) :=
  ((HSys p).depth q d).colimExtra (depthExtra p q d)

def iHdepth (m : DLvl q d) : (etOne p (X m)).CX →ₗ[ℂ] Hdepth p q d :=
  ((HSys p).depth q d).incl m ∘ₗ (hEquiv p m).toLinearMap

lemma exists_iHdepth (x : Hdepth p q d) : ∃ m y, iHdepth p q d m y = x := by
  obtain ⟨m,x,rfl⟩ := ((HSys p).depth q d).exists_incl x
  obtain ⟨x,rfl⟩ := (hEquiv p m).surjective x
  exact ⟨m,x,rfl⟩

/-- Canonical map from fixed-depth to full colimit. -/
def fromHdepth : Hdepth p q d →ₗ[ℂ] H p :=
  ((HSys p).fromDepth q d).toLinearMap

@[simp] lemma fromHdepth_iHdepth (m : DLvl q d) (x) :
    fromHdepth p q d (iHdepth p q d m x) = iH p m x := rfl

lemma fromHdepth_ρ (g k σ x) :
    fromHdepth p q d ((Hdepth p q d).ρ (g, k, σ) x) =
      (H p).ρ (depthEmbed q (g, k), loc q σ) (fromHdepth p q d x) :=
  (HSys p).fromDepth_colimExtra q d ((galExtra p).pull (inertiaLoc q)) g k σ x

/-- Assembly node: finite-level cohomology identifies with K(m)-invariants. -/
class HLevel : Prop where
  full (p : Nat.Primes) : (HSys p).Full

variable [HLevel]

lemma iH_injective (m) : Function.Injective (iH p m) :=
  ((HLevel.full p).inj m).comp (hEquiv p m).injective

lemma iH_range (m) :
    (iH p m).range = ((H p).pull (MonoidHom.inl _ _)).Fixed (K m) := by
  rw [iH, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, (HLevel.full p).range]
  ext x
  rw [Rep.mem_Fixed, Rep.mem_Fixed]
  exact forall₂_congr fun g _ => eq_iff_eq_cancel_right.mpr
    (LinearMap.congr_fun (H_ad p g).symm x)

lemma fromHdepth_injective : Function.Injective (fromHdepth p q d) :=
  (HLevel.full p).fromDepth_injective

lemma fromHdepth_range :
    (fromHdepth p q d).range =
      (((H p).pull (MonoidHom.inl _ _)).pull (GLAd.single q)).Fixed (GLq.Kp q d) := by
  refine ((HLevel.full p).fromDepth_range).trans ?_
  ext x
  rw [Rep.mem_Fixed, Rep.mem_Fixed]
  exact forall₂_congr fun g _ => eq_iff_eq_cancel_right.mpr
    (LinearMap.congr_fun (H_ad p (GLAd.single q g)).symm x)

end OAI.NumberTheory.Transcendence.Modularity.LLC
