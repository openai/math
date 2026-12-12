module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.LocalSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.J.BoundaryDefs
import OAI.NumberTheory.Transcendence.MumfordTate.JLift.StrictLift

/-!
# Filtered periods in the covering group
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

abbrev glAct (g : GQp p) : GL n (BD p) →* GL n (BD p) :=
  gm (BD.act g).toRingHom

/-- A family of filtered periods upstairs. We require equivariance
of their projections. -/
structure LiftPackage (c : Cover G) (ρ : GK K →* GL n ℚ_[p])
    (μ' : Cochar (Fin c.m) qbar) where
  good : c.GenericGood
  star σ : ρ σ ∈ c.star ℚ_[p]
  fixedZ {z} : z ∈ c.Z qbar → ∀ σ : GK K, gm σ.val.toRingHom z = z
  fixedMu (σ : GK K) : gm σ.val.toRingHom μ'.2 = μ'.2
  e (ι : qbar →+* Qpbar p) : BasisTate p
  X (ι : qbar →+* Qpbar p) : GL (Fin c.m) (BD p)
  mem ι : X ι ∈ c.H.pts (BD p)
  pos ι : Positive (X ι * ((μ'.map ι).base (BD p)).hom (tUnit (e ι))⁻¹)
  equivariant {ι ι' : qbar →+* Qpbar p} (g : GQp p) (σ : GK K) :
    (∀ a, g (ι a) = ι' ((σ : GQ) a)) →
    gm incD (ρ σ) * glAct g (c.q (X ι)) = c.q (X ι')

lemma homBD (h : c.GenericGood) (p : Nat.Primes) : c.IsHom (BD p) := by
  let ι : qbar →+* Qpbar p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  exact h.good.iso.toIsHom.of_injective _ (pEmbed p ι).injective

lemma lift_pos (h : c.GenericGood) (x : GL n (BD p))
    (hx : x ∈ G.pts (BD p)) (pos : Positive x) :
    ∃ y ∈ c.fiber x, Positive y := by
  obtain ⟨x,rfl⟩ := pos
  let ι : qbar →+* Qpbar p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  let : Algebra qbar (BDPlus p) :=
    ((algebraMap (Qpbar p) (BDPlus p)).comp ι).toAlgebra
  let f : BDPlus p →ₐ[qbar] ℂ :=
    { (pEmbed p ι).comp (BD.inc p).toRingHom with
      commutes' := by
        intro a
        change (pEmbed p ι) (BD.inc p (algebraMap _ _ (ι a))) = _
        rw [AlgHom.commutes, pEmbed_alg]
        rfl }
  have hf : Function.Injective f := (pEmbed p ι).injective.comp (BD.inj p)
  obtain ⟨y,hy,e⟩ := lift_strict (BDPlus.trait (FontaineBase.root p _)) hf h
    ((G.map_mem_iff _ (BD.inj p)).mp hx)
  exact ⟨_, ⟨c.H.map_mem (BD.inc p).toRingHom hy, by
    rw [(h.good.iso.toIsHom.of_injective _ hf).q_map _ hy, e]⟩, y, rfl⟩

variable {F : IntermediateField ℚ ℂ} {X : Sys F n} {ρ₀ : GK F →* GL n ZHat}
  {μ : Cochar n qbar} {z : GL n qbar}

lemma lift_Z (hX : TameSetup X ρ₀ G μ z) (h : c.GenericGood)
    (hl : c.IsLift μ μ') (ι : qbar →+* Qpbar p) (e : BasisTate p) :
    ∃ y ∈ c.fiber (Z X z ι), Positive (y * ((μ'.map ι).base (BD p)).hom (tUnit e)⁻¹) := by
  obtain ⟨y,⟨hy,eq⟩,pos⟩ :=
    lift_pos h _ (hX.A_mem (ι := ι) e) (hX.positive_A e)
  have hom := homBD h p
  have ht : ((μ'.map ι).map incB).hom (tUnit e) ∈
      c.fiber (((μ.map ι).map incB).hom (tUnit e)) := by
    have mem : ((μ'.map ι).map incB).hom (tUnit e) ∈ c.H.pts (BD p) := by
      rw [← c.H.map_mem_iff _ (pEmbed p ι).injective, Cochar.map_hom, pEmbed_cochar]
      exact hl.mem _
    refine ⟨mem, GLmap_injective _ (pEmbed p ι).injective ?_⟩
    rw [← hom.q_map _ mem, Cochar.map_hom, Cochar.map_hom, pEmbed_cochar, pEmbed_cochar, hl.q_eq]
  refine ⟨_, ⟨hom.source.mul_mem hy ht.1, ?_⟩, ?_⟩
  · rw [hom.q_mul hy ht.1, eq, ht.2, A, map_inv, inv_mul_cancel_right]
  · dsimp [Cochar.base]
    rw [map_inv, mul_inv_cancel_right]
    exact pos

def Fixed (K : IntermediateField ℚ ℂ) (x : GL n qbar) : Prop :=
  ∀ σ : GK K, gm σ.val.toRingHom x = x

lemma Fixed.map {x : GL n qbar} (hx : Fixed K x)
    {ι ι' : qbar →+* Qpbar p} (g : GQp p) (σ : GK K)
    (h : ∀ a, g (ι a) = ι' ((σ : GQ) a)) :
    gm g.toRingHom (gm ι x) = gm ι' x := by
  calc
    _ = gm ι' (gm σ.val.toRingHom x) := Units.ext <| Matrix.ext fun _ _ => h _
    _ = _ := by rw [hx σ]

abbrev coord (ρ₀ : GK F →* GL n ZHat) (hK : F ≤ K) (p : Nat.Primes) :
    GK K →* GL n ℚ_[p] :=
  (rationalize p).comp (localRep (ρ₀.comp (Subgroup.inclusion (GK_antitone hK))) p)

lemma equiv_Z (hX : TameSetup X ρ₀ G μ z) (hK : F ≤ K) (hz : Fixed K z)
    {ι ι' : qbar →+* Qpbar p} (g : GQp p) (σ : GK K)
    (h : ∀ a, g (ι a) = ι' ((σ : GQ) a)) :
    gm incD (coord ρ₀ hK p σ) * glAct g (Z X z ι) = Z X z ι' := by
  let τ := Subgroup.inclusion (GK_antitone hK) σ
  have eq : g.toRingHom.comp ι = ι'.comp τ.val.toRingHom := RingHom.ext h
  have rep : coord ρ₀ hK p σ = X.rhoAdic p τ := hX.localRep_eq p τ
  rw [rep, Z, glAct, map_mul, map_inv, act_base, hz.map g σ h,
    ← hX.dr.post, eq, hX.dr.pre, mul_inv_rev, mul_assoc (_⁻¹), mul_inv_cancel_left]
  rfl

structure FixesLiftData (c : Cover G) (μ' : Cochar (Fin c.m) qbar) (z : GL n qbar)
    (K : IntermediateField ℚ ℂ) : Prop where
  tors : Fixed K z
  kernel : ∀ y ∈ c.Z qbar, Fixed K y
  basis : Fixed K μ'.2

lemma mk_package (hX : TameSetup X ρ₀ G μ z) (h : c.GenericGood)
    (hl : c.IsLift μ μ') (hK : F ≤ K) (fixes : FixesLiftData c μ' z K)
    (star : ∀ σ, coord ρ₀ hK p σ ∈ c.star ℚ_[p])
    (e : (qbar →+* Qpbar p) → BasisTate p) :
    ∃ W : LiftPackage c (coord ρ₀ hK p) μ',
      W.e = e ∧ ∀ ι, c.q (W.X ι) = Z X z ι := by
  choose y hy pos using (fun ι => lift_Z hX h hl ι (e ι))
  have eq ι := (hy ι).2
  refine ⟨⟨h,star,fixes.kernel _,fixes.basis,e,y,fun ι => (hy ι).1,pos,?_⟩, rfl, eq⟩
  intros
  rw [eq, eq]
  exact equiv_Z hX hK fixes.tors _ _ ‹_›

open Filter Topology

lemma eventually_fixed (x : GL n qbar) :
    ∀ᶠ σ : GQ in 𝓝 1, gm σ.toRingHom x = x := by
  suffices ∀ᶠ σ : GQ in 𝓝 1, ∀ i j, σ (x.val i j) = x.val i j from
    this.mono fun _ h => Units.ext (Matrix.ext h)
  exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (stabilizer_isOpen_of_isIntegral _).mem_nhds (by exact one_mem _)

lemma exists_fixesLiftData (h : c.GenericGood) (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ' : Cochar (Fin c.m) qbar) (z : GL n qbar) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L), F ≤ L ∧
      ∀ K, L ≤ K → FixesLiftData c μ' z K := by
  have := (h.isogeny qbar).finite.to_subtype
  obtain ⟨L,hL,-,hF,e⟩ := exists_galois_GK_subset F
    (((eventually_fixed z).and (eventually_all.mpr
      (fun y : c.Z qbar => eventually_fixed y.val))).and (eventually_fixed μ'.2))
  exact ⟨L,hL,hF,fun _ le => ⟨fun σ => (e (GK_antitone le σ.prop)).1.1,
    fun y hy σ => (e (GK_antitone le σ.prop)).1.2 ⟨y,hy⟩, fun σ => (e (GK_antitone le σ.prop)).2⟩⟩

end OAI.NumberTheory.Transcendence.MumfordTate.JLift
