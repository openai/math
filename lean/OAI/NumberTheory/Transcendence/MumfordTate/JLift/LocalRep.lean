module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.LiftPackage
import OAI.NumberTheory.Transcendence.MumfordTate.J.BoundaryBasic

/-!
# Canonical local lift
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift

open J Groups
open Matrix hiding mul_inv_rev

local notation "gm" => GeneralLinearGroup.map

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n} {c : Cover G}

open Deep Arith.Local J.Tame

variable {p : Nat.Primes} {K : IntermediateField ℚ ℂ}
  {ρ : GK K →* GL n ℚ_[p]} {μ' : Cochar (Fin c.m) qbar}

local notation "incQ" => (algebraMap ℚ_[p] (Qpbar p))
local notation "incD" => (algebraMap ℚ_[p] (BD p))
local notation "incB" => (algebraMap (Qpbar p) (BD p))

lemma incB_incQ (x : GL n ℚ_[p]) : gm incB (gm incQ x) = gm incD x :=
  Units.ext <| Matrix.ext fun _ _ =>
    (IsScalarTower.algebraMap_apply ℚ_[p] (Qpbar p) (BD p) _).symm

lemma glAct_rat (g : GQp p) (x : GL n ℚ_[p]) : glAct g (gm incD x) = gm incD x :=
  Units.ext <| Matrix.ext fun _ _ => (BD.act g).commutes _

lemma glAct_alg (g : GQp p) (x : GL n (Qpbar p)) :
    glAct g (gm incB x) = gm incB (gm g.toRingHom x) := act_base g x

lemma glAct_mul (g h : GQp p) (x : GL n (BD p)) :
    glAct (g*h) x = glAct g (glAct h x) :=
  Units.ext <| Matrix.ext fun _ _ => BD.act_mul g h _

lemma glAct_one (x : GL n (BD p)) : glAct (p := p) 1 x = x :=
  Units.ext <| Matrix.ext fun _ _ => BD.act_one _

namespace LiftPackage

variable (W : LiftPackage c ρ μ') (ι : qbar →+* Qpbar p)
include W

lemma homD : c.IsHom (BD p) := homBD W.good p
lemma homQ : c.IsHom ℚ_[p] := W.homD.of_injective _ (incD).injective
lemma isoB : c.Isogeny (Qpbar p) := W.good.isogeny _

lemma algZ : Set.SurjOn (gm incB) (c.Z (Qpbar p)) (c.Z (BD p)) := by
  let ι : qbar →+* Qpbar p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  intro z hz
  have hc := W.homD.map_mem_Z (pEmbed p ι) hz
  obtain ⟨x,hx,e⟩ := (W.good.bijOn_Z (algebraMap qbar ℂ)).surjOn hc
  exact ⟨_, (W.good.bijOn_Z ι).mapsTo hx, GLmap_injective _ (pEmbed p ι).injective
    ((pEmbed_gl x).trans e)⟩

lemma fixed_Z (g : localGal K ι) {z} (hz : z ∈ c.Z (BD p)) :
    glAct g.val z = z := by
  obtain ⟨y,hy,rfl⟩ := W.algZ hz
  obtain ⟨x,hx,rfl⟩ := (W.good.bijOn_Z ι).surjOn hy
  rw [glAct_alg, Fixed.map (W.fixedZ hx) g.val (resK K ι g)
    (ι' := ι) (fun a => (resQ_apply ..).symm)]

lemma algebraic {σ} {x} (hx : x ∈ c.fiber (gm incD (ρ σ))) :
    ∃ y ∈ c.fiber (gm incQ (ρ σ)), gm incB y = x := by
  obtain ⟨w,hw⟩ : (c.fiber (ρ σ)).Nonempty := W.star σ
  obtain ⟨z,hz,e⟩ := W.algZ (W.homD.inv_mul_Z (W.homQ.map_fiber incD hw) hx)
  exact ⟨_, W.isoB.mul_Z_fiber (W.homQ.map_fiber incQ hw) hz, by
    rw [map_mul,incB_incQ,e,mul_inv_cancel_left]⟩

lemma fixed_fiber (g : localGal K ι) {σ} {x} (hx : x ∈ c.fiber (gm incD (ρ σ))) :
    glAct g.val x = x := by
  obtain ⟨w,hw⟩ : (c.fiber (ρ σ)).Nonempty := W.star σ
  have h := W.fixed_Z ι g (W.homD.inv_mul_Z (W.homQ.map_fiber incD hw) hx)
  rw [map_mul,map_inv,glAct_rat] at h
  exact mul_left_cancel h

def sD (g : localGal K ι) : GL (Fin c.m) (BD p) :=
  W.X ι * (glAct g.val (W.X ι))⁻¹

lemma sD_fiber (g : localGal K ι) :
    W.sD ι g ∈ c.fiber (gm incD (ρ (resK K ι g))) := by
  have hm := W.mem ι
  have ha := c.H.map_mem (BD.act g.val).toRingHom hm
  have hb := W.homD.source.inv_mem ha
  refine ⟨W.homD.source.mul_mem hm hb, ?_⟩
  rw [sD, glAct, W.homD.q_mul hm hb, W.homD.q_inv ha, W.homD.q_map _ hm]
  exact (eq_mul_inv_iff_mul_eq.mpr (W.equivariant g.val (resK K ι g)
      (fun a => (resQ_apply ..).symm))).symm

lemma sD_mul (g h : localGal K ι) : W.sD ι (g*h) = W.sD ι g * W.sD ι h := by
  rw [← W.fixed_fiber ι g (W.sD_fiber ι h)]
  unfold sD
  rw [map_mul,map_inv,mul_assoc,inv_mul_cancel_left, Subgroup.coe_mul,glAct_mul]

lemma exists_s :
    ∃ s : localGal K ι →* GL (Fin c.m) (Qpbar p), ∀ g,
      s g ∈ c.fiber (gm incQ (ρ (resK K ι g))) ∧ gm incB (s g) = W.sD ι g := by
  choose f hf e using (fun g => W.algebraic (W.sD_fiber ι g))
  have mul (g h) : f (g*h) = f g * f h :=
    GLmap_injective _ (incB).injective (by rw [map_mul,e,e,e,sD_mul])
  exact ⟨MonoidHom.mk' f mul,fun g => ⟨hf g,e g⟩⟩

def s : localGal K ι →* GL (Fin c.m) (Qpbar p) := (W.exists_s ι).choose

lemma s_fiber (g) : W.s ι g ∈ c.fiber (gm incQ (ρ (resK K ι g))) :=
  ((W.exists_s ι).choose_spec g).1

lemma map_s (g) : gm incB (W.s ι g) = W.sD ι g :=
  ((W.exists_s ι).choose_spec g).2

lemma period_s (g : localGal K ι) : gm incB (W.s ι g) * glAct g.val (W.X ι) = W.X ι := by
  rw [map_s,sD,inv_mul_cancel_right]

lemma equivariant_sD {ι ι' : qbar →+* Qpbar p} (h : GQp p) (σ : GK K)
    (he : ∀ a, h (ι a) = ι' ((σ : GQ) a)) {x} (hx : x ∈ c.fiber (ρ σ))
    (g : localGal K ι) (g' : localGal K ι') (hg : h * g.val * h⁻¹ = g'.val) :
    gm incD x * glAct h (W.sD ι g) * (gm incD x)⁻¹ = W.sD ι' g' := by
  let Y := gm incD x * glAct h (W.X ι)
  have hy : Y ∈ c.fiber (c.q (W.X ι')) := by
    have ha := W.homQ.map_fiber incD hx
    have hb := c.H.map_mem (BD.act h).toRingHom (W.mem ι)
    refine ⟨W.homD.source.mul_mem ha.1 hb, ?_⟩
    unfold Y glAct; rw [W.homD.q_mul ha.1 hb,ha.2,W.homD.q_map _ (W.mem ι)]
    exact W.equivariant h σ he
  have e := W.fixed_Z ι' g' (W.homD.inv_mul_Z hy ⟨W.mem _,rfl⟩)
  have es : W.sD ι' g' = Y * (glAct g'.val Y)⁻¹ := by
    generalize hz : Y⁻¹ * W.X ι' = z at e
    rw [sD, show W.X ι' = Y*z by rw [← hz,mul_inv_cancel_left], map_mul,e,
      mul_inv_rev,mul_assoc,mul_inv_cancel_left]
  rw [es,sD]
  have hm : g'.val * h = h * g.val := by rw [← hg, inv_mul_cancel_right]
  simp only [Y, map_mul, map_inv, glAct_rat, ← glAct_mul, hm, mul_inv_rev, mul_assoc]

lemma fixed_mu (g : localGal K ι) :
    (μ'.map ι).map g.val.toRingHom = μ'.map ι :=
  Prod.ext rfl (Fixed.map W.fixedMu g.val (resK K ι g)
    (ι := ι) (ι' := ι) (fun _ => (resQ_apply ..).symm))

local notation "inc" => (AlgHom.toRingHom (BD.inc p))
local notation "pos" => (algebraMap (Qpbar p) (BDPlus p))

lemma hodge_tate :
    ∃ A : GL (Fin c.m) ℂ_[p], ∀ g : localGal K ι,
      gm (algebraMap (Qpbar p) ℂ_[p]) (W.s ι g) * gm (galCp p g.val) A =
      A * gm (algebraMap (Qpbar p) ℂ_[p]) ((μ'.map ι).hom (chiQ p g.val)⁻¹) := by
  obtain ⟨B,e⟩ := W.pos ι
  unfold Cochar.base at e
  refine ⟨gm (BDPlus.θ p).toRingHom B, fun g => ?_⟩
  have eq : gm pos (W.s ι g) * gm (BDPlus.act g.val).toRingHom B =
      B * gm pos ((μ'.map ι).hom (chiQ p g.val)⁻¹) := by
    apply GLmap_injective inc (BD.inj p)
    have sq : gm inc (gm (BDPlus.act g.val).toRingHom B) =
        glAct g.val (gm inc B) :=
      Units.ext <| Matrix.ext fun _ _ => (BD.act_inc ..).symm
    rw [map_mul,map_mul,into_base,into_base,sq,e,map_mul, ← mul_assoc,period_s]
    have base : ((μ'.map ι).map incB).map (BD.act g.val).toRingHom =
        ((μ'.map ι).map g.val.toRingHom).map incB :=
      Prod.ext rfl (act_base ..)
    rw [glAct, Cochar.map_hom,map_inv,act_tUnit, mul_inv_rev,
      base,W.fixed_mu ι g,map_mul, Cochar.map_hom,map_inv _ (chiQ p g.val),mul_assoc]
  replace eq := congrArg (gm (BDPlus.θ p).toRingHom) eq
  have base (x : GL (Fin c.m) (Qpbar p)) :
      gm (BDPlus.θ p).toRingHom (gm pos x) =
        gm (algebraMap (Qpbar p) ℂ_[p]) x :=
    Units.ext <| Matrix.ext fun _ _ => (BDPlus.θ p).commutes _
  have sq : gm (BDPlus.θ p).toRingHom (gm (BDPlus.act g.val).toRingHom B) =
      gm (galCp p g.val) (gm (BDPlus.θ p).toRingHom B) :=
    Units.ext <| Matrix.ext fun _ _ => BDPlus.θ_act ..
  rw [map_mul,map_mul,base,base,sq] at eq
  exact eq

end LiftPackage

open Topology

lemma continuous_cochar {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (χ : Cochar n R) : Continuous χ.hom := by
  have h : Continuous (fun x : Rˣ => (weightDiag χ.1 x).val) := by
    apply continuous_matrix
    intro i j
    simp only [weightDiag_val, diagonal_apply]
    split_ifs <;> fun_prop
  have d : Continuous (weightDiag (R := R) χ.1) :=
    Units.continuous_iff.mpr ⟨h,(h.comp continuous_inv).congr (fun x => congrArg Units.val
      (map_inv (weightDiag _) x))⟩
  exact ((continuous_const (y := χ.2)).mul d |>.mul
    (continuous_const (y := χ.2⁻¹))).congr fun x => (weightedBasisHom_apply ..).symm

lemma continuous_chiQ (p : Nat.Primes) : Continuous (chiQ p) := by
  have h : Continuous (Zp_Qpbar p).toMonoidHom :=
    (continuous_algebraMap ℚ_[p] (Qpbar p)).comp continuous_subtype_val
  exact (Units.continuous_map h).comp (continuous_cyc p)

lemma continuous_galCp (x : GL n ℂ_[p]) : Continuous (fun g => gm (galCp p g) x) := by
  rw [continuous_GL_iff]
  intro i
  simp only [glEntries_map, Function.comp_apply]
  exact continuous_id.smul continuous_const

lemma continuous_of_map {R S : Type} [CommRing R] [CommRing S]
    [TopologicalSpace R] [TopologicalSpace S] {f : R →+* S} (hf : IsInducing f)
    {X : Type} [TopologicalSpace X] {g : X → GL n R}
    (h : Continuous (fun x => gm f (g x))) : Continuous g := by
  rw [continuous_GL_iff] at h ⊢
  intro i
  rw [hf.continuous_iff]
  simpa only [glEntries_map, Function.comp_def] using h i

theorem LiftPackage.continuous_s (W : LiftPackage c ρ μ') (ι : qbar →+* Qpbar p) :
    Continuous (W.s ι) := by
  obtain ⟨A,h⟩ := W.hodge_tate ι
  have iso : Isometry (algebraMap (Qpbar p) ℂ_[p]) := algebraMap_isometry _ _
  apply continuous_of_map iso.isEmbedding.isInducing
  have chi := ((continuous_GLmap _ iso.continuous).comp
    (continuous_cochar (μ'.map ι))).comp (continuous_chiQ p).inv
  exact ((((continuous_const (y := A)).mul chi).mul
    (continuous_galCp A).inv).comp continuous_subtype_val).congr fun g =>
      (eq_mul_inv_iff_mul_eq.mpr (h g)).symm

theorem isClosed_range_GLmap {R S : Type} [CommRing R] [CommRing S]
    [TopologicalSpace R] [TopologicalSpace S] (f : R →+* S) (hf : IsClosedEmbedding f) :
    IsClosed ((GeneralLinearGroup.map (n := n) f).range : Set (GL n S)) := by
  have e (x : GL n S) : x ∈ (gm f).range ↔ ∀ i, glEntries x i ∈ Set.range f := by
    refine ⟨?_, exists_GL_map _ hf.injective x⟩
    rintro ⟨y,rfl⟩ i
    rw [glEntries_map]
    exact ⟨_,rfl⟩
  rw [show ((GeneralLinearGroup.map (n := n) f).range : Set (GL n S)) = {x | ∀ i, glEntries x i ∈ Set.range f} from Set.ext e, Set.ofPred_forall]
  exact isClosed_iInter fun i => hf.isClosed_range.preimage
    ((continuous_GL_iff _).mp continuous_id i)

open Filter

namespace LiftPackage
variable (W : LiftPackage c ρ μ') (ι : qbar →+* Qpbar p)

theorem eventually_rational :
    ∀ᶠ g in 𝓝 1, W.s ι g ∈ (gm incQ).range := by
  let R : Subgroup (GL (Fin c.m) (Qpbar p)) := (gm incQ).range
  have closed : IsClosed (R : Set (GL (Fin c.m) (Qpbar p))) :=
    isClosed_range_GLmap _ (algebraMap_isometry _ _).isClosedEmbedding
  have := W.isoB.finite.to_subtype
  have h : ∀ᶠ g in 𝓝 1, ∀ z : c.Z (Qpbar p), W.s ι g * z.val ∈ R → z.val ∈ R := by
    refine eventually_all.mpr fun z => ?_
    by_cases hz : z.val ∈ R
    · exact Eventually.of_forall fun _ _ => hz
    · have hn : ∀ᶠ g in 𝓝 1, W.s ι g * z.val ∉ R :=
        (closed.isOpen_compl.preimage ((W.continuous_s ι).mul continuous_const)).mem_nhds
          (show W.s ι 1 * z.val ∉ R by simpa)
      exact hn.mono fun _ e he => (e he).elim
  filter_upwards [h] with g hg
  obtain ⟨x,hx⟩ : (c.fiber (ρ (resK K ι g))).Nonempty := W.star _
  let z : c.Z (Qpbar p) :=
    ⟨_, W.isoB.inv_mul_Z (W.s_fiber ι g) (W.homQ.map_fiber incQ hx)⟩
  have m : W.s ι g * z.val ∈ R := ⟨x,(mul_inv_cancel_left ..).symm⟩
  exact (R.mul_mem_cancel_right (hg z m)).mp m

theorem eventually_agree {r} (hr : GlobalLift c ρ r) :
    ∀ᶠ g in 𝓝 1, gm incQ (r (resK K ι g)) = W.s ι g := by
  let f g := (W.s ι g)⁻¹ * gm incQ (r (resK K ι g))
  have hf : Continuous f :=
    (W.continuous_s ι).inv.mul
      (((continuous_GLmap _ (continuous_algebraMap ..)).comp hr.continuous).comp
        (continuous_resK K ι))
  have hz g : f g ∈ c.Z (Qpbar p) :=
    W.isoB.inv_mul_Z (W.s_fiber ι g)
      (W.homQ.map_fiber incQ ⟨hr.mem _,hr.projects _⟩)
  have hopen := (W.isoB.finite.sdiff (t := {1})).isClosed.isOpen_compl
  have e : f 1 ∈ (c.Z (Qpbar p) \ {1})ᶜ := by simp [f]
  filter_upwards [hf.continuousAt.eventually (hopen.eventually_mem e)] with g hg
  have he : f g = 1 := by_contra fun h => hg ⟨hz g,h⟩
  exact (inv_mul_eq_one.mp he).symm

theorem rational_lift {H : Subgroup (GQp p)} (hH : H ≤ localGal K ι)
    (h : ∀ g : H, W.s ι (Subgroup.inclusion hH g) ∈ (gm incQ).range) :
    ∃ f : H →* GL (Fin c.m) ℚ_[p], Continuous f ∧
      ∀ g, gm incQ (f g) = W.s ι (Subgroup.inclusion hH g) := by
  choose f hf using h
  have mul (g g') : f (g*g') = f g * f g' :=
    GLmap_injective _ (incQ).injective (by rw [map_mul,hf,hf,hf,map_mul,map_mul])
  refine ⟨MonoidHom.mk' f mul, ?_, hf⟩
  exact continuous_of_map (algebraMap_isometry _ _).isEmbedding.isInducing
    (((W.continuous_s ι).comp (show Continuous (Subgroup.inclusion hH) from
      continuous_subtype_val.subtype_mk _)).congr fun g => (hf g).symm)

lemma period_of_agree (g : localGal K ι) {x : GL (Fin c.m) ℚ_[p]}
    (hx : gm incQ x = W.s ι g) :
    gm incD x * glAct g.val (W.X ι) = W.X ι := by
  rw [← incB_incQ,hx,period_s]

end LiftPackage

end OAI.NumberTheory.Transcendence.MumfordTate.JLift
