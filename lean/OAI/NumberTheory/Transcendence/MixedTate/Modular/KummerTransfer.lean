module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.ReflectionSpec
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.MotivicLayer
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.VolumeTrace

/-! # A motivic tower of traces from the Kummer quotient -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Zeta

open Elliptic Kernel
open Cell hiding castB pullB crossB unitB pullBIso
open DAgm

abbrev tauM := loc.obj (T ℚ)
abbrev tauGen : Orientation tauM 2 1 := basedBT sQ
abbrev sphere := SmFT.pOne ℚ
abbrev here := SmFT.base ℚ

variable {M : ℕ}

/-- DA splitting data. -/
structure KummerSplit (X : Model M) (m : ℕ) where
  π : X.K (m+1) ⟶ X.K m ⊗ sphere
  fst : π ≫ SmFT.fst _ _ = X.init m
  s : ms (X.K m ⊗ sphere) ⟶ ms (X.K (m+1))
  inP : tauM ⟶ ms sphere
  outP : ms sphere ⟶ tauM
  pt : here ⟶ sphere
  inOut : inP ≫ outP = 𝟙 _
  outIn : outP ≫ inP + mf (sphere.toBase ≫ pt) = 𝟙 _
  sπ : s ≫ mf π = 𝟙 _
  πs : mf π ≫ s = (2:ℚ)⁻¹ • (𝟙 _ + mf (X.lastNeg m))

lemma split_exists [Reflection] {X : Model M} (c : KummerChart X) (m : ℕ) :
    Nonempty (KummerSplit X m) := by
  obtain ⟨i,o,h,h'⟩ := pOne_split ℚ
  obtain ⟨s,hs,hs'⟩ := Reflection.kummer c m
  exact ⟨⟨_,c.π_fst m,s,i,o,_,h,eq_sub_iff_add_eq.mp h',hs,hs'⟩⟩

variable {X : Model M} {m : ℕ} {i j k : ℤ}

namespace KummerSplit

variable (p : KummerSplit X m)

local notation "K" => X.K m
local notation "K'" => X.K (m+1)
local notation "J" => K ⊗ sphere

def vP : Hs sphere.toSFT 2 :=
  over p.outP (generator tauGen)

def sndP : K' ⟶ sphere := p.π ≫ SmFT.snd _ _

def v : HK X (m+1) 2 := sp p.sndP.base p.vP

abbrev embed : Hs (J).toSFT i →ₗ[ℂ] HK X (m+1) i := sp p.π.base

def project : HK X (m+1) i →ₗ[ℂ] Hs (J).toSFT i :=
  (over p.s).comp (strip K').symm.toLinearMap

lemma embed_prod (h : i+j=k) (x y) :
    p.embed (prod h x y) = cup h (base X m x) (sp p.sndP.base y) := by
  rw [embed, prod_cup, sp_cup]
  have h' := sm_sp_comp p.π (SmFT.fst ..) x
  rw [p.fst] at h'
  exact congrArg₂ (fun a b => cup h a b) h'.symm (sm_sp_comp p.π (SmFT.snd ..) y).symm

lemma embed_vP (h : i+2=k) (x) :
    p.embed (prod h x p.vP) = cup h (base X m x) p.v :=
  p.embed_prod ..

lemma embed_konst (x : HK X m i) (c : ℂ) :
    p.embed (prod (add_zero i) x (konst _ c)) = base X m (c • x) := by
  rw [embed_prod, sp_konst, cup_konst, map_smul]

lemma project_strip (x : Mv (ms K') i) :
    p.project (strip K' x) = strip (J) (mp p.s x) := by
  change over _ ((strip K').symm _) = _
  rw [LinearEquiv.symm_apply_apply, over_eq]

variable [BettiDescent]

lemma rat_v [HBFinite] : RatH p.v :=
  (invariant_over tauGen p.outP).rat.pull _

lemma project_embed (x : Hs (J).toSFT i) : p.project (p.embed x) = x := by
  obtain ⟨x,rfl⟩ := (strip (J)).surjective x
  rw [embed, ← strip_mp, project_strip, ← mp_comp, p.sπ, mp_id]

lemma embed_project (x : HK X (m+1) i) :
    p.embed (p.project x) = (2:ℂ)⁻¹ • (x + negLast X m x) := by
  obtain ⟨x,rfl⟩ := (strip K').surjective x
  rw [embed, project_strip, ← strip_mp, ← mp_comp, p.πs, mp_smul, mp_add, mp_id,
    map_smul, map_add, strip_mp, Rat.cast_inv, Rat.cast_ofNat]

lemma project_neg (x : HK X (m+1) i) :
    p.project (negLast X m x) = p.project x := by
  rw [← p.project_embed (p.project (negLast X m x)), ← p.project_embed (p.project x),
    embed_project, embed_project, negLast_twice, add_comm _ x]

omit [BettiDescent] in
private lemma at_here (hj : j ≠ 0) (x : Hs here.toSFT j) : x = 0 := by
  have : Subsingleton (Hs here.toSFT j) := hb_base_subsingleton Qc ℂ hj
  exact Subsingleton.elim _ _

omit [BettiDescent] in
private lemma at_here₀ (x : Hs here.toSFT 0) : ∃ c, konst _ c = x :=
  by
    obtain ⟨c,rfl⟩ := (Cell.unitB Qc ℂ).surjective x
    refine ⟨c, plain.injective ?_⟩
    rw [plain_konst]
    exact (singleB_unitB ..).symm

private lemma decomp_p (x : Hs sphere.toSFT j) :
    ∃ a b, x = sp sphere.toBase.base a + over p.outP b := by
  obtain ⟨x,rfl⟩ := (strip sphere).surjective x
  refine ⟨sp p.pt.base (strip sphere x), mp p.inP x, ?_⟩
  rw [add_comm (sp _ _), over_eq, ← mp_comp, ← sm_sp_comp, ← strip_mp, ← map_add,
    ← mp_add, p.outIn, mp_id]

private lemma decomp (gen : Generated) (e : i+2=k) (x : Hs (J).toSFT k) :
    ∃ a b, p.embed x = base X m a + cup e (base X m b) p.v := by
  refine gen.prod_ind (P := fun x => ∃ a b, p.embed x = base X m a + cup e (base X m b) p.v) ⟨0,0,by simp⟩ ?_ ?_ x
  · rintro x y ⟨a,b,h⟩ ⟨c,d,g⟩
    refine ⟨a+c,b+d, ?_⟩
    rw [map_add, h, g, map_add, map_add, map_add, LinearMap.add_apply, add_add_add_comm]
  · intro u v f x y
    obtain ⟨c,d,rfl⟩ := p.decomp_p y
    rw [map_add, map_add]
    have h : ∃ a, p.embed (prod f x (sp sphere.toBase.base c)) = base X m a := by
      by_cases hv : v = 0
      · subst v
        obtain ⟨z,rfl⟩ := at_here₀ c
        obtain rfl : u = k := by omega
        rw [sp_konst, embed_konst]
        exact ⟨_,rfl⟩
      · exact ⟨0, by simp [at_here hv c]⟩
    obtain ⟨a,ha⟩ := h
    rw [ha]
    by_cases hv : v = 2
    · subst v
      obtain rfl : u = i := by omega
      obtain ⟨z,rfl⟩ := (tauGen.gen ℂ).surjective d
      refine ⟨a,z • x, ?_⟩
      have h : tauGen.gen ℂ z = z • generator tauGen := by simp [generator, ← map_smul]
      rw [h, map_smul, ← vP, map_smul, map_smul, embed_vP, map_smul, map_smul]
      rfl
    · have := tauGen.pure ℂ v hv
      exact ⟨a,0, by simp [Subsingleton.elim d 0]⟩

lemma span (gen : Generated) (e : i+2=k) {x : HK X (m+1) k} (hx : negLast X m x = x) :
    ∃ a b, x = base X m a + cup e (base X m b) p.v := by
  have h := p.decomp gen e (p.project x)
  rwa [embed_project, hx, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] at h

/-! ## Tracing -/

open BraidedCategory

def launch : tauM ⊗ ms K ⟶ ms (J) :=
  (β_ _ _).hom ≫ ((𝟙 _) ⊗ₘ p.inP) ≫ (msplit _ _).inv

def wire : tauM ⊗ ms K ⟶ ms K' :=
  p.launch ≫ p.s

def flight : Hs (J).toSFT k →ₗ[ℂ] Mv (tauM ⊗ ms K) k :=
  (mp p.launch).comp (strip (J)).symm.toLinearMap

lemma flight_prod (e : i+j=k) (x y) :
    p.flight (prod e (strip K x) (strip sphere y)) =
      mp (β_ _ _).hom (mcross e x (mp p.inP y)) := by
  change mp p.launch ((strip (J)).symm _) = _
  rw [← over_split, over_eq, LinearEquiv.symm_apply_apply,
    launch, ← mp_comp, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    mp_comp, mp_cross, mp_id]

lemma flight_base (x : HK X m i) :
    p.flight (prod (add_zero i) x (konst _ 1)) = 0 := by
  obtain ⟨x,rfl⟩ := (strip K).surjective x
  obtain ⟨y,hy⟩ := (strip sphere).surjective (konst _ 1)
  have := tauGen.pure ℂ 0 (by decide)
  rw [← hy, flight_prod, Subsingleton.elim (mp p.inP y) 0, map_zero, map_zero]

lemma flight_vP (e : i+2=k) (x) :
    p.flight (prod e (strip K x) p.vP) = mcross (by omega) (generator tauGen) x := by
  rw [vP, over_eq, flight_prod, ← mp_comp, p.inOut, mp_id]
  symm
  rw [mcross, DAgm.crossB_comm, show Cx.sign (2*i) = 1 by simp [Cx.sign], one_smul]

lemma flight_project (x : Mv (ms K') i) :
    p.flight (p.project (strip K' x)) = mp p.wire x := by
  change mp _ ((strip (J)).symm _) = _
  rw [project_strip, LinearEquiv.symm_apply_apply, wire, mp_comp]

variable [KunB]

def tr (e : i+2=k) : HK X (m+1) k →ₗ[ℂ] HK X m i :=
  (strip K).toLinearMap ∘ₗ (slant tauGen _ (by omega)).toLinearMap ∘ₗ p.flight ∘ₗ p.project

omit [BettiDescent] in
lemma tr_eq (e : i+2=k) (x) :
    p.tr e x = strip K (slant tauGen _ (by omega) (p.flight (p.project x))) := rfl

def step [HBFinite] (gen : Generated) : SplitTrace X m where
  v := p.v
  rat := p.rat_v
  span := p.span gen
  tr := p.tr
  neg e x := by rw [tr_eq, project_neg, tr_eq]
  kill e x := by
    have h := p.embed_konst x 1; rw [one_smul] at h
    rw [← h, tr_eq, project_embed, flight_base, map_zero, map_zero]
  top e x := by
    obtain ⟨x,rfl⟩ := (strip K).surjective x
    rw [← embed_vP, tr_eq, project_embed, flight_vP, slant_cross]

lemma tr_strip (e : i+2=k) (x) :
    p.tr e (strip K' x) = strip K (slant tauGen _ (by omega) (mp p.wire x)) := by
  rw [tr_eq, flight_project]

lemma tr_before [HBFinite] (e : i+2=k) {a b : ℤ} (h : a = b + 1) :
    Before a b (p.tr e) := by
  refine (Before.stripTo b K).comp ((Before.slantTo tauGen _ h).comp ?_)
  exact ((Before.mpMap _ _).comp (.stripFrom ..)).comp
    (((Before.stripTo ..).comp (.mpMap ..)).comp (.stripFrom ..))

end KummerSplit

/-! ## The full cable -/

structure Cable (X : Model M) where
  p : ∀ m, KummerSplit X m
  gen : Generated

lemma cable_exists [Reflection] (c : KummerChart X) (gen : Generated) :
    Nonempty (Cable X) :=
  ⟨fun m => (split_exists c m).some, gen⟩

/-- Iteration of tensoring with T. -/
def runT {k : Type} [Field k] : ℕ → Cell (SmFT k) → Cell (SmFT k)
  | 0, A => A
  | m+1, A => T k ⊗ runT m A

variable (X) in
abbrev rootM (m) := loc.obj (runT m (single X.Y'))

namespace Cable

variable (d : Cable X)

def wire : ∀ m, rootM X m ⟶ ms (X.K m)
  | 0 => mf (inv (X.kBase' 0))
  | m+1 => ((𝟙 tauM) ⊗ₘ wire m) ≫ (d.p m).wire

variable [KunB] [BettiDescent]

private lemma slant_kill {P R : Mot} (f : P ⟶ R) (e : 2+i=j)
    (x : Mv (tauM ⊗ R) j) (hx : mp ((𝟙 tauM) ⊗ₘ f) x = 0) :
    mp f (slant tauGen _ e x) = 0 := by
  obtain ⟨y,rfl⟩ := (slant tauGen _ e).symm.surjective x
  rw [slant_symm, mp_cross, mp_id, ← slant_symm, map_eq_zero_iff _ (LinearEquiv.injective _)] at hx
  rwa [LinearEquiv.apply_symm_apply]

variable [HBFinite]

def tower : Tower X := fun m => (d.p m).step d.gen

abbrev tr (m) := d.tower.trace m

lemma tr_succ (m) :
    d.tr (m+1) = (d.tr m).comp ((d.p m).tr (penStep m)) := rfl

lemma tr_before' (m : ℕ) {a b : ℤ} (h : a = b + m) :
    Before a b (d.tr m) := by
  induction m generalizing a with
  | zero =>
    rw [h, Nat.cast_zero, add_zero]
    exact .pull _ _
  | succ m ih =>
    rw [tr_succ]
    exact (ih rfl).comp ((d.p m).tr_before _ (by omega))

lemma tr_before (m) : Before (top m) (m+2) (d.tr m) :=
  d.tr_before' m (by unfold top mid; omega)

lemma tr_kill (m) (x : Mv (ms (X.K m)) (pen m)) (hx : mp (d.wire m) x = 0) :
    d.tr m (strip (X.K m) x) = 0 := by
  induction m with
  | zero =>
    rw [wire] at hx
    erw [tr, Tower.trace_zero, ← strip_mp, hx, map_zero]
    rfl
  | succ m ih =>
    erw [wire, mp_comp] at hx
    rw [tr_succ, LinearMap.comp_apply, KummerSplit.tr_strip]
    exact ih _ (slant_kill _ _ _ hx)

end Cable

end OAI.NumberTheory.Transcendence.MixedTate.Zeta
