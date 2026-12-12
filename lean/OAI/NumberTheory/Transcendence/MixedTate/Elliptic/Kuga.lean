module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.HPlot
public import OAI.NumberTheory.Transcendence.Geo.Point.Power
import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-!
# Open Kuga–Sato schemes and their analytic uniformization

Over a modular curve model `S`, use any fiber power of the elliptic
family (including exponent zero). This file supplies:
* `S.kuga n : SchFT ℚ` (uncompactified)
* `S.kBase n` map to the base `S.Y`, `S.kProj i` to the elliptic total
  space, universal property
* `S.unif` cover map, surjective and local biholomorphic
* deck transformations

Compactifications, when needed, will be obtained separately by
resolution.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology
open UpperHalfPlane MatrixGroups CongruenceSubgroup
open scoped ComplexConjugate
open OAI.NumberTheory.Transcendence.Analytic

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable {M n : ℕ}

/-! ## Algebraic model -/

namespace Model

variable (S : Model M)

/-- Open Kuga–Sato variety. -/
def kuga (n : ℕ) : SchFT ℚ := (S.E.alg.power n).post S.Y.π

/-- Projection to base. -/
def kBase (n : ℕ) : S.kuga n ⟶ S.Y :=
  ⟨(S.E.alg.power n).π, rfl⟩

abbrev family := totalSpace S.Y S.E

def familyBase : S.family ⟶ S.Y :=
  ⟨S.E.alg.π, rfl⟩

def kProj (i : Fin n) : S.kuga n ⟶ S.family :=
  (S.E.alg.powerProj i).post S.Y.π


@[reassoc (attr := simp)]
lemma kProj_familyBase (i : Fin n) : S.kProj i ≫ S.familyBase = S.kBase n :=
  SFT.Hom.ext (S.E.alg.powerProj i).over

@[reassoc (attr := simp)]
lemma kProj_over (i : Fin n) : (S.kProj i).hom ≫ S.E.alg.π = (S.kBase n).hom :=
  (S.E.alg.powerProj i).over

section lift

variable {A : SchFT ℚ}

lemma kuga_ext {f g : A ⟶ S.kuga n} (h : f ≫ S.kBase n = g ≫ S.kBase n)
    (he : ∀ i, f ≫ S.kProj i = g ≫ S.kProj i) : f = g :=
  SFT.Hom.ext (SFT.power_hom_ext (congrArg SFT.Hom.hom h) (fun i => congrArg SFT.Hom.hom (he i)))

variable (y : A ⟶ S.Y) (e : Fin n → (A.X ⟶ S.E.alg.X))
  (he : ∀ i, e i ≫ S.E.alg.π = y.hom)

def kLift : A ⟶ S.kuga n :=
  ⟨SFT.powerLiftHom y.hom e he, ((SFT.powerLiftHom_over_assoc y.hom e he S.Y.π).trans y.over)⟩

@[reassoc (attr := simp)] lemma kLift_base : S.kLift y e he ≫ S.kBase n = y :=
  SFT.Hom.ext (SFT.powerLiftHom_over y.hom e he)

@[reassoc (attr := simp)] lemma kLift_proj (i : Fin n) :
    (S.kLift y e he).hom ≫ (S.kProj i).hom = e i :=
  SFT.powerLiftHom_proj y.hom e he i

end lift


section Points

variable {R : Type} [CommRing R] {q : (Sp ℚ).pt R}

lemma kuga_hom_pt_ext {x y : (S.kuga n).X.pt R}
    (h : (S.kBase n).hom.pt x = (S.kBase n).hom.pt y)
    (he : ∀ i, (S.kProj i).hom.pt x = (S.kProj i).hom.pt y) : x = y :=
  SFT.power_pt_hom_ext h he

lemma kuga_pt_ext {x y : (S.kuga n).pt q} (h : (S.kBase n).pt x = (S.kBase n).pt y)
    (he : ∀ i, (S.kProj i).pt x = (S.kProj i).pt y) : x = y :=
  Subtype.ext (S.kuga_hom_pt_ext (congrArg Subtype.val h)
    (fun i => congrArg Subtype.val (he i)))

def kAbs (y : S.Y.X.pt R) (e : Fin n → S.E.pt y) : (S.kuga n).X.pt R :=
  (SFT.powerPt (fun i => S.E.rawEquiv y (e i))).val

@[simp] lemma kAbs_base (y : S.Y.X.pt R) (e : Fin n → S.E.pt y) :
    (S.kBase n).hom.pt (S.kAbs y e) = y :=
  (SFT.powerPt (fun i => S.E.rawEquiv y (e i))).property

@[simp] lemma kAbs_proj (y : S.Y.X.pt R) (e : Fin n → S.E.pt y) (i : Fin n) :
    (S.kProj i).hom.pt (S.kAbs y e) = (e i).val :=
  SFT.powerPt_hom_proj (fun j => S.E.rawEquiv y (e j)) i


variable (y : S.Y.pt q) (e : Fin n → S.E.pt y.val)

def kPt : (S.kuga n).pt q :=
  ⟨S.kAbs y.val e, by
    rw [← (S.kBase n).over, Scheme.pt.pt_comp, kAbs_base, y.property]⟩

@[simp] lemma kPt_base : (S.kBase n).pt (S.kPt y e) = y :=
  Subtype.ext (S.kAbs_base _ _)

@[simp] lemma kPt_proj_val (i : Fin n) : ((S.kProj i).pt (S.kPt y e)).val = (e i).val :=
  S.kAbs_proj _ _ _

@[simp] lemma kProj_pt_over (x : (S.kuga n).pt q) (i : Fin n) :
    S.familyBase.pt ((S.kProj i).pt x) = (S.kBase n).pt x := by
  rw [← SFT.pt_comp, kProj_familyBase]

end Points

end Model

/-! ## Uniformization -/

/-- Analytic cover. -/
abbrev KCover (n : ℕ) := ℍ × (Fin n → ℂ)

lemma pureDim_kCover (n : ℕ) : PureDim (KCover n) (n+1) := by
  rw [add_comm]
  apply pureDim_upper.prod
  exact pureDim_cn n

namespace Model

variable (S : Model M)

def expTotal (p : ℍ × ℂ) : S.family.pt Qc :=
  totalPt (S.u p.1) (S.exp p.1 p.2)

@[simp] lemma expTotal_val (p : ℍ × ℂ) : (S.expTotal p).val = (S.exp p.1 p.2).val := rfl

@[simp] lemma expTotal_base (p : ℍ × ℂ) : S.familyBase.pt (S.expTotal p) = S.u p.1 :=
  Subtype.ext (S.exp p.1 p.2).property

lemma chart_expTotal (p : ℍ × ℂ) : ChartAt S.expTotal p :=
  S.chart_exp_upper p.1 p.2


/-- Analytic uniformization map. -/
def unif (w : KCover n) : (S.kuga n).pt Qc :=
  S.kPt (S.u w.1) (fun i => S.exp w.1 (w.2 i))

@[simp] lemma unif_base (w : KCover n) : (S.kBase n).pt (S.unif w) = S.u w.1 :=
  S.kPt_base ..

@[simp] lemma unif_proj (w : KCover n) (i : Fin n) :
    (S.kProj i).pt (S.unif w) = S.expTotal (w.1, w.2 i) :=
  Subtype.ext (S.kPt_proj_val ..)

@[simp] lemma unif_hom_base (w : KCover n) :
    (S.kBase n).hom.pt (S.unif w).val = (S.u w.1).val :=
  congrArg Subtype.val (S.unif_base w)

@[simp] lemma unif_hom_proj (w : KCover n) (i : Fin n) :
    (S.kProj i).hom.pt (S.unif w).val = (S.exp w.1 (w.2 i)).val :=
  congrArg Subtype.val (S.unif_proj w i)

lemma surj_unif (n : ℕ) : Function.Surjective (S.unif (n := n)) := by
  intro x
  obtain ⟨z, hz⟩ := S.surj_u ((S.kBase n).pt x)
  have he (i : Fin n) :
      S.E.alg.π.pt ((S.kProj i).pt x).val = (S.u z).val :=
    congrArg Subtype.val ((S.kProj_pt_over x i).trans hz.symm)
  choose t ht using fun i => S.surj_exp z (S.E.mkPt _ (he i))
  refine ⟨(z, t), S.kuga_pt_ext ((S.unif_base _).trans hz) (fun i => ?_)⟩
  rw [unif_proj]
  exact Subtype.ext (congrArg AGp.pt.val (ht i))

end Model

lemma _root_.AlgebraicGeometry.SFT.regAt_power {S : Scheme.{0}} {A : SFT S} {k : Reg}
    {T : Type*} [TopologicalSpace T] [Plots T] {f : T → (A.power n).X.pt ℂ} {t : T}
    (hb : RegAt k (fun x => (A.power n).π.pt (f x)) t)
    (hp : ∀ i, RegAt k (fun x => (A.powerProj i).hom.pt (f x)) t) : RegAt k f t := by
  induction n with
  | zero =>
    change RegAt k (fun x => (𝟙 (A.power 0).X : _ ⟶ _).pt (f x)) t at hb
    simpa using hb
  | succ n ih =>
    change T → (A.prod (A.power n)).X.pt ℂ at f
    apply (SFT.prod_pb A (A.power n)).regAt_pt_iff.mpr
    refine ⟨hp 0, ih ?_ ?_⟩
    · simp only [← Scheme.pt.pt_comp, SFT.Hom.over]
      exact hb
    · intro i
      simp only [← Scheme.pt.pt_comp]
      exact hp i.succ


namespace Model

variable (S : Model M) {k : Reg}

lemma regAt_kuga {T : Type*} [TopologicalSpace T] [Plots T]
    {f : T → (S.kuga n).pt Qc} {t : T}
    (hb : RegAt k (fun x => (S.kBase n).pt (f x)) t)
    (hp : ∀ i, RegAt k (fun x => (S.kProj i).pt (f x)) t) : RegAt k f t :=
  regAt_subtype.mpr (SFT.regAt_power (regAt_subtype.mp hb) (fun i => regAt_subtype.mp (hp i)))

@[fun_prop]
lemma regAt_unif (w : KCover n) : RegAt k S.unif w := by
  apply S.regAt_kuga
  · simp only [unif_base]
    exact (S.chart_u_upper _).regAt.comp regAt_fst
  · intro i
    simp only [unif_proj]
    exact (S.chart_expTotal _).regAt.comp (regAt_fst.prodMk (regAt_snd.apply i))

private lemma pr_reg {X Y : SchFT ℚ} (f : X ⟶ Y) (x : X.pt Qc) : RegAt .hol f.pt x :=
  regAt_subtype.mpr ((f.hom.regAt_pt _).comp regAt_subtype_val)


lemma chart_unif (w : KCover n) : ChartAt S.unif w := by
  obtain ⟨g, hg, hgl, hgr⟩ := (S.chart_u_upper w.1).exists_inverse
  choose e he hel her using fun i => (S.chart_expTotal (w.1, w.2 i)).exists_inverse
  let G (x : (S.kuga n).pt Qc) := g ((S.kBase n).pt x)
  let E (i) (x : (S.kuga n).pt Qc) := e i ((S.kProj i).pt x)
  have hG : RegAt .hol G (S.unif w) := by
    refine RegAt.comp (f := (S.kBase n).pt) ?_ (pr_reg _ _)
    rwa [unif_base]
  have hE (i) : RegAt .hol (E i) (S.unif w) := by
    refine RegAt.comp (f := (S.kProj i).pt) ?_ (pr_reg _ _)
    simpa only [unif_proj] using he i
  apply ChartAt.of_inverse (fun x => (G x, fun i => (E i x).2)) (S.regAt_unif _)
    (hG.prodMk (regAt_pi.mpr (fun i => (hE i).snd)))
  · have h (i) : ∀ᶠ t in 𝓝 w, E i (S.unif t) = (t.1, t.2 i) := by
      simp only [E, unif_proj]
      have hc : ContinuousAt (fun t => (t.1, t.2 i)) w := by fun_prop
      exact hc.tendsto.eventually (hel i)
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually hgl,
      eventually_all.mpr h] with t hb he'
    simp [G, hb, he']
  · have hb : ∀ᶠ x in 𝓝 (S.unif w), S.u (G x) = (S.kBase n).pt x :=
      (pr_reg (S.kBase n) _).continuousAt.tendsto.eventually (by rwa [unif_base])
    have h (i) : ∀ᶠ x in 𝓝 (S.unif w),
        S.expTotal (G x, (E i x).2) = (S.kProj i).pt x := by
      have h₁ : ∀ᶠ x in 𝓝 (S.unif w), S.expTotal (E i x) = (S.kProj i).pt x :=
        (pr_reg (S.kProj i) _).continuousAt.tendsto.eventually
          (by rw [unif_proj]; exact her i)
      have h₂ : Tendsto (fun x => (E i x).1) (𝓝 (S.unif w)) (𝓝 w.1) := by
        have ht : E i (S.unif w) = (w.1, w.2 i) := by
          simpa only [E, unif_proj] using (hel i).self_of_nhds
        simpa only [ht] using (hE i).fst.continuousAt.tendsto
      filter_upwards [h₁, h₂.eventually hgl] with x hi hx
      have hu := congrArg S.familyBase.pt hi
      rw [expTotal_base, kProj_pt_over] at hu
      rw [hu] at hx
      rw [show G x = (E i x).1 from hx]
      exact hi
    filter_upwards [hb, eventually_all.mpr h] with x hb' hx
    exact S.kuga_pt_ext ((S.unif_base _).trans hb') (fun i => (S.unif_proj _ i).trans (hx i))


lemma pureDim_kuga (n : ℕ) : PureDim ((S.kuga n).pt Qc) (n+1) := by
  intro x
  obtain ⟨w, rfl⟩ := S.surj_unif n x
  obtain ⟨e, he, hu⟩ := S.chart_unif w
  rw [← hu]
  exact (e.hasDim_iff he).mpr (pureDim_kCover n w)

lemma connected_kuga (n : ℕ) : ConnectedSpace ((S.kuga n).pt Qc) :=
  (S.surj_unif n).connectedSpace
    (continuous_iff_continuousAt.mpr (fun w => (S.chart_unif w).continuousAt))

lemma unif_conj (w : KCover n) :
    (S.unif w).val.map (conj : ℂ →+* ℂ) =
      (S.unif (J • w.1, fun i => -conj (w.2 i))).val := by
  apply S.kuga_hom_pt_ext
  · simp [S.u_conj]
  · intro i
    simp [S.exp_conj]

end Model

/-! ## Deck transformations -/

/-- Deck map parameters. Translation is applied *after* the modular
action. -/
structure Deck (M n : ℕ) where
  γ : SL(2, ℤ)
  mem : γ ∈ Gamma1 M
  a : Fin n → ℤ
  b : Fin n → ℤ

namespace Deck

def act (d : Deck M n) (w : KCover n) : KCover n :=
  (d.γ • w.1, fun i =>
    w.2 i / denom d.γ w.1 + ((d.a i : ℂ) * (M * ((d.γ • w.1 : ℍ) : ℂ)) + d.b i))

@[simp] lemma fst_act (d : Deck M n) (w : KCover n) :
    (d.act w).1 = d.γ • w.1 := rfl


@[fun_prop]
lemma regAt_act {k : Reg} (d : Deck M n) (w : KCover n) : RegAt k d.act w := by
  unfold act
  apply ((regAt_smul_SL _ _).comp regAt_fst).prodMk
  rw [regAt_pi]
  intro i
  exact ((regAt_snd.apply i).div ((regAt_denom _ _).comp regAt_fst)
    (denom_ne_zero _ _)).add
    ((regAt_const.mul (regAt_const.mul (regAt_upper_coe.comp
      ((regAt_smul_SL _ _).comp regAt_fst)))).add regAt_const)

end Deck

namespace Model

variable (S : Model M)

@[simp] lemma unif_deck (d : Deck M n) (w : KCover n) : S.unif (d.act w) = S.unif w := by
  apply S.kuga_pt_ext
  · simp only [unif_base, Deck.fst_act]
    exact (S.u_eq_iff.mpr ⟨_, d.mem, rfl⟩).symm
  · intro i
    rw [unif_proj, unif_proj]
    apply Subtype.ext
    simp only [expTotal_val, Deck.act]
    rw [map_add, S.ker_exp.mpr ⟨_, _, rfl⟩, add_zero]
    exact S.exp_smul d.mem _ _


lemma unif_eq_iff {w v : KCover n} :
    S.unif w = S.unif v ↔ ∃ d : Deck M n, d.act w = v := by
  constructor
  · rcases v with ⟨z, t⟩
    intro h
    have hu : S.u w.1 = S.u z := by simpa using congrArg (S.kBase n).pt h
    obtain ⟨γ, hg, rfl⟩ := S.u_eq_iff.mp hu
    have he (i) :
        S.exp (γ • w.1) (t i - w.2 i / denom γ w.1) = 0 := by
      rw [map_sub, sub_eq_zero]
      apply AGp.pt.ext
      rw [S.exp_smul hg]
      simpa only [unif_proj, expTotal_val] using
        congrArg Subtype.val (congrArg (S.kProj i).pt h.symm)
    choose a b ht using fun i => S.ker_exp.mp (he i)
    exact ⟨⟨γ, hg, a, b⟩, Prod.ext rfl (funext (fun i => (sub_eq_iff_eq_add'.mp (ht i)).symm))⟩
  · rintro ⟨d, rfl⟩
    exact (S.unif_deck d w).symm

end Model

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
