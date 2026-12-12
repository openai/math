module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformNode
public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
import OAI.NumberTheory.Transcendence.Arith.Local.Adic
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Point.Model

import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda

/-!
# Uniform monodromy, projective case

Apply our uniform theorem to models over the ring of integers in the
*algebraic closure* of ℚ_ℓ. The motion comes from small elements of inertia.
Orders vary over all powers of primes distinct from ℓ. Obtain uniform
unipotence on the cohomology of the geometric generic fiber.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform

open CategoryTheory Limits AlgebraicGeometry Arith.Local
open Filter Topology

namespace Local

variable (ℓ : Nat.Primes)

/-- Triples: inertia element, prime ≠ ℓ and exponent ≥ 1. -/
public structure Index where
  σ : GQp ℓ
  inertia : σ ∈ inertia ℓ
  p : Nat.Primes
  ne : p ≠ ℓ
  a : ℕ
  pos : 1 ≤ a

@[expose] public def small : Filter (Index ℓ) := comap Index.σ (𝓝 1)

variable {ℓ}

public abbrev order (g : Index ℓ) := g.p.val ^ g.a

abbrev O (ℓ : Nat.Primes) := integers (Qpbar ℓ)

abbrev B (ℓ : Nat.Primes) := Sp (O ℓ)

def ringAct (g : Index ℓ) : O ℓ →+* O ℓ :=
  MulSemiringAction.toRingHom _ _ g.σ

def specAct (g : Index ℓ) := Sp.map (ringAct g)

variable (ℓ)

def setup : Setup (B ℓ) where
  G := Index ℓ
  lim := small ℓ
  σ := specAct
  n := order
  nz g := ⟨pow_ne_zero _ g.p.2.ne_zero⟩
  motion := Classical.choice (Motion.exists_of_ring _ ringAct fun x =>
    (tendsto_comap.eventually (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x.val) 1)).mono
      fun _ e => Subtype.ext e)

open IsLocalRing

local instance : StrictHenselian (O ℓ) := ⟨inferInstanceAs (IsSepClosed (res (Qpbar ℓ)))⟩

lemma prime : (setup ℓ).PrimeOrders := by
  intro (g : Index ℓ)
  have hu : IsUnit (g.p.val : O ℓ) := by
    apply (isUnit_map_iff (residue (O ℓ)) _).mp
    rw [map_natCast]
    exact isUnit_iff_ne_zero.mpr (fun h => g.ne (Subtype.ext
      (((Nat.prime_dvd_prime_iff_eq ℓ.2 g.p.2).mp
        ((CharP.cast_eq_zero_iff (res (Qpbar ℓ)) ℓ.val g.p.val).mp h)).symm)))
  obtain ⟨z⟩ := KummerRoot.nonempty_of_strict hu
  exact ⟨_,_,g.p.2, g.pos,rfl,⟨z.map (Scheme.ΓSpecIso (CommRingCat.of (O ℓ))).inv.hom⟩⟩

def closed : (B ℓ).GeomPt :=
  ⟨⟨res (Qpbar ℓ)⟩, Sp.map (residue (O ℓ))⟩

lemma focus (g : Index ℓ) : (setup ℓ).Focus (𝟙 _) g (closed ℓ) := by
  refine ⟨?_,?_⟩
  · suffices e : (Sp.map (residue (O ℓ))) default = closedPoint (O ℓ) from
      e.symm ▸ isStrictCenter_closedPoint _
    refine (congrArg _ (Subsingleton.elim _ (closedPoint (res (Qpbar ℓ))))).trans ?_
    have : IsLocalHom (CommRingCat.ofHom (residue (O ℓ))).hom :=
      inferInstanceAs (IsLocalHom (residue (O ℓ)))
    exact Spec_closedPoint (f := CommRingCat.ofHom (residue (O ℓ)))
  · rw [Category.id_comp, Category.comp_id]
    change Sp.map _ ≫ Sp.map (ringAct g) = Sp.map _
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext fun x =>
      (ResidueField.residue_smul _ g.σ x).trans (mem_inertia.mp g.inertia _))

def inc : Sp (Qpbar ℓ) ⟶ B ℓ := Sp.map (O ℓ).subtype

def η : Sp (Qpbar ℓ) ⟶ Gen (B ℓ) :=
  prod.lift (inc ℓ) (Sp.map (algebraMap _ _))

lemma ηj : η ℓ ≫ Gen.j (B ℓ) = inc ℓ := prod.lift_fst ..

lemma dvd_pow {x : O ℓ} (hx : x ≠ 0) : ∃ k : ℕ, x ∣ (ℓ.val : O ℓ)^k := by
  have hx' : x.val ≠ 0 := fun e => hx (Subtype.ext e)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
    (norm_p_lt_one ℓ.val (Qpbar ℓ))).eventually (ge_mem_nhds (norm_pos_iff.mpr hx'))
  obtain ⟨k,hk⟩ := h.exists
  have hm : (ℓ.val : Qpbar ℓ)^k / x.val ∈ O ℓ := by
    rw [mem_integers, norm_div, div_le_one (norm_pos_iff.mpr hx'), norm_pow]
    exact hk
  exact ⟨k, ⟨_,hm⟩, Subtype.ext (by
    change (O ℓ).subtype (_ ^ k) = x.val * (_ / x.val)
    rw [map_pow, map_natCast]
    exact (mul_div_cancel₀ _ hx').symm)⟩

open scoped nonZeroDivisors

instance : IsIso (η ℓ) := by
  apply Scheme.Hom.isIso_of_pt
  intro A _
  let j := Gen.j (B ℓ)
  have val (x : (Sp (Qpbar ℓ)).pt A) :
      (j.pt ((η ℓ).pt x)).toRingHom = x.toRingHom.comp (algebraMap (O ℓ) _) := by
    have e : j.pt ((η ℓ).pt x) = (inc ℓ).pt x := Scheme.pt.ext (by
      change (_ ≫ _) ≫ _ = _
      rw [Category.assoc,ηj]
      rfl)
    rw [e, inc, Sp.map_pt, Sp.toRingHom_pt]; rfl
  constructor
  · intro x y h
    exact Sp.ptEquiv.injective (IsLocalization.ringHom_ext (O ℓ)⁰
      (show x.toRingHom.comp _ = _ by rw [← val, h, val]; rfl))
  · intro z
    let a := (j.pt z).toRingHom
    let q := ((prod.snd : Gen (B ℓ) ⟶ Sp ℚ).pt z).toRingHom
    have hu (x : (O ℓ)⁰) : IsUnit (a x) := by
      obtain ⟨k,hx⟩ := dvd_pow ℓ (nonZeroDivisors.ne_zero x.prop)
      have hd := map_dvd a hx
      rw [map_pow,map_natCast,← map_natCast q,← map_pow] at hd
      exact isUnit_of_dvd_unit hd (((isUnit_iff_ne_zero.mpr
        (Nat.cast_ne_zero (R := ℚ) |>.mpr ℓ.2.ne_zero)).pow _).map q)
    refine ⟨Sp.pt (IsLocalization.lift hu),j.pt_injective (Sp.ptEquiv.injective ?_)⟩
    change (j.pt _).toRingHom = a
    rw [val,Sp.toRingHom_pt]
    exact RingHom.ext (IsLocalization.lift_eq hu)

lemma η_act (g : Index ℓ) :
    Sp.map g.σ.toRingHom ≫ η ℓ = η ℓ ≫ Gen.map (specAct g) := by
  rw [← cancel_mono (Gen.j _), Category.assoc, ηj, Category.assoc, Gen.map_j,
    ← Category.assoc, ηj]
  unfold inc specAct
  rw [← Sp.map_comp, ← Sp.map_comp]; rfl

variable {ℓ}

lemma integral (V : SchFT ℚ) [IsProjective V.π] :
    ∃ (Z : Scheme) (a : V.X ⟶ Z), IsProper (terminal.from Z) ∧ IsFP (terminal.from Z) ∧
      IsPullback a V.π (terminal.from Z) (terminal.from _) := by
  let u := terminal.from (Sp ℚ)
  have : Mono u := ⟨fun _ _ _ => Subsingleton.elim ..⟩
  have : Flat u := by
    let g := Sp.map (algebraMap ℤ ℚ)
    have : Flat g := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat ℚ ℤ⁰))
    rw [Subsingleton.elim u (g ≫ (specZIsTerminal.uniqueUpToIso terminalIsTerminal).hom)]
    infer_instance
  let F := (Functor.const (Discrete Unit)).obj V
  obtain ⟨G,t,h,-⟩ := SFT.exists_projective_model F (fun _ => ‹IsProjective V.π›) u
  let Z := G.obj default
  have : IsLocallyNoetherian (⊤_ Scheme.{0}) :=
    isLocallyNoetherian_of_isOpenImmersion
      (terminalIsTerminal.uniqueUpToIso specZIsTerminal).hom
  have : LocallyOfFinitePresentation Z.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : IsProjective Z.π := h default
  refine ⟨Z.X,(t.app default).hom,?_⟩
  rw [Subsingleton.elim (terminal.from Z.X) Z.π]
  exact ⟨IsProjective.isProper _, .mk, (t.app default).pb⟩

variable {X Y : Scheme.{0}}

def K (n : ℕ) (i : ℤ) (k : ℕ) (s : X ⟶ X) :=
  Killed ((Et.pull (ZMod n) s).H i) k

lemma bc [EtProperBaseChange.{0}] (n : ℕ) [NeZero n]
    {a : X ⟶ Y} {p : Y ⟶ Sp qbar} [IsProper p]
    {ι : Sp (Qpbar ℓ) ⟶ Sp qbar} {q : X ⟶ Sp (Qpbar ℓ)}
    (sq : IsPullback a q p ι)
    {s : X ⟶ X} {t : Y ⟶ Y} (h : s ≫ a = a ≫ t)
    {i : ℤ} {k : ℕ} (hk : K n i k s) : K n i k t := by
  have c : (EtSite.map a).Compare (Et.coeff (ZMod n) Y) :=
    EtProperBaseChange.compare sq (isStrictCenter_field _)
      (isStrictCenter_field default) rfl (Et.coeff_isGE _ _).boundedBelow
      (CxSh.KilledBy.of_scalar.isTorsion (NeZero.pos n))
  have e : (Et.pull (ZMod n) a).Qiso :=
    c.arrow (.const _ (.id _)) rfl (fun _ _ => Function.bijective_id)
  refine Killed.of_injective hk _ (e i).1 fun x => ?_
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    ← Et.pull_comp, ← h, Et.pull_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply]

variable [EtLocalBC.{0}] [EtLineLocalSurj]
    [EtExcision.{0}] [EtHasLineGenerator] [EtIntegralBC.{1}]
    [EtProperBaseChange.{0}] [EtProperBaseChange.{1}]
    [EtCechDescent.{0}] [V.LocalUniformization]

lemma global (p : X ⟶ B ℓ) [IsProper p] [IsFP p] (i : ℤ) :
    ∃ k, ∀ᶠ g in small ℓ, Good (order g) i k ((setup ℓ).act p g) := by
  by_cases hi : i < 0
  · exact ⟨0, Eventually.of_forall fun _ _ => (((Et.coeff_isGE _ _).Rsections).H i hi).allEq ..⟩
  obtain ⟨r,rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi)
  exact Setup.global_uniform (S := setup ℓ) (p := p)
    (fun _ _ => Setup.works (η ℓ) (ηj ℓ) (prime ℓ) _) (closed ℓ)
    (Eventually.of_forall (focus ℓ))

variable (ι : qbar →+* Qpbar ℓ)

lemma model {Z : Scheme} [IsProper (terminal.from Z)] [IsFP (terminal.from Z)]
    {a : Y ⟶ Z} {q : Y ⟶ Sp qbar}
    (sq : IsPullback a q (terminal.from Z) (terminal.from _))
    (s : Index ℓ → (Y ⟶ Y)) (ha : ∀ g, s g ≫ a = a)
    (hq : ∀ g, s g ≫ q = q ≫ Sp.map (resQ ι g.σ).toRingHom)
    (i : ℤ) :
    ∃ k, ∀ᶠ g in small ℓ, K (order g) i k (s g) := by
  let X := Z ⨯ B ℓ
  let p : X ⟶ B ℓ := prod.snd
  let b : X ⟶ Z := prod.fst
  have h : IsPullback b p (terminal.from _) (terminal.from _) := .of_hasBinaryProduct' ..
  have : IsFP p := MorphismProperty.of_isPullback h inferInstance
  have : IsProper p := MorphismProperty.of_isPullback h inferInstance
  have : IsProper q := MorphismProperty.of_isPullback sq inferInstance
  let c := Gen.map p ≫ inv (η ℓ)
  have big : IsPullback (Gen.j X ≫ b) c (terminal.from _) (terminal.from _) := by
    have pb : IsPullback (Gen.j X) c p (inc ℓ) := by
      exact (Gen.pb p).flip.of_iso (.refl _) (.refl _) (asIso (η ℓ)).symm (.refl _)
        (by simp) (by simp [c]) (by simp) (by simp [← ηj])
    rw [Subsingleton.elim (terminal.from (Sp (Qpbar ℓ))) (inc ℓ ≫ terminal.from _)]
    exact pb.paste_horiz h
  obtain ⟨f,fa,fq⟩ := sq.exists_lift (Gen.j X ≫ b) (c ≫ Sp.map ι) (Subsingleton.elim ..)
  have pb : IsPullback f c q (Sp.map ι) :=
    .of_right (by rw [fa, Subsingleton.elim (_ ≫ _) (terminal.from _)]; exact big) fq sq
  obtain ⟨k,hk⟩ := global p i
  refine ⟨k,?_⟩
  filter_upwards [hk,(setup ℓ).motion.absolute p b, (setup ℓ).motion.base p] with g hk hb hp
  change _ = _ ≫ specAct g at hp
  have : NeZero (order g) := (setup ℓ).nz g
  refine bc (order g) pb (sq.hom_ext ?_ ?_) hk
  · rw [Category.assoc,fa,Gen.map_j_assoc,hb,Category.assoc,ha,fa]
  · have hc : Gen.map ((setup ℓ).act p g) ≫ c = c ≫ Sp.map g.σ.toRingHom := by
      rw [← cancel_mono (η ℓ), Category.assoc c (Sp.map _),η_act]
      simp only [c,Category.assoc,IsIso.inv_hom_id,IsIso.inv_hom_id_assoc,Category.comp_id]
      rw [← Gen.map_comp,hp,Gen.map_comp]
    rw [Category.assoc,fq,← Category.assoc,hc,Category.assoc,Category.assoc f,hq,← Category.assoc f,fq,
      Category.assoc c (Sp.map _),← Sp.map_comp,← Sp.map_comp,comp_resQ]

end Local

open Local

public class ProjectiveInertia : Prop where
  bound {ℓ : Nat.Primes} (ι : qbar →+* Qpbar ℓ)
    (V : SchFT ℚ) [IsProjective V.π]
    {Y : Scheme} {a : Y ⟶ V.X} {q : Y ⟶ Sp qbar} {j : Sp qbar ⟶ Sp ℚ}
    (sq : IsPullback a q V.π j)
    (s : Index ℓ → (Y ⟶ Y)) (ha : ∀ g, s g ≫ a = a)
    (hq : ∀ g, s g ≫ q = q ≫ Sp.map (resQ ι g.σ).toRingHom)
    (i : ℤ) :
    ∃ k, ∀ᶠ g in small ℓ, Killed ((Et.pull (ZMod (order g)) (s g)).H i) k

public theorem ProjectiveInertia.assemblyStep [EtLocalBC.{0}] [EtLineLocalSurj]
    [EtExcision.{0}] [EtHasLineGenerator] [EtIntegralBC.{1}]
    [EtProperBaseChange.{0}] [EtProperBaseChange.{1}]
    [EtCechDescent.{0}] [V.LocalUniformization] : ProjectiveInertia where
  bound ι V _ _ _ _ _ sq s ha hq i := by
    obtain ⟨Z,t,_,_,sq'⟩ := integral V
    have h := sq.paste_horiz sq'
    rw [Subsingleton.elim (_ ≫ terminal.from _) (terminal.from _)] at h
    exact model ι h s (fun g => by rw [← Category.assoc,ha]) hq i

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform
