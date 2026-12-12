module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.RepPeriods
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.LocalRep
import OAI.NumberTheory.Transcendence.Arith.Local.Place

/-!
# Potential semistability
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

open Topology Filter

lemma localGal_small (K : IntermediateField ℚ ℂ) [NumberField K]
    {p : ℕ} [Fact p.Prime] {s : Set (GQp p)} (hs : s ∈ 𝓝 1) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L), K ≤ L ∧
      ∀ ι : qbar →+* Qpbar p, (localGal L ι : Set (GQp p)) ⊆ s := by
  let j : qbar →+* Qpbar p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  rw [(isClosedEmbedding_resQ j).isInducing.nhds_eq_comap, map_one] at hs
  obtain ⟨_,ht,le⟩ := hs
  obtain ⟨L,hL,hg,hK,e⟩ := exists_galois_GK_subset K ht
  refine ⟨L,hL,hK,fun ι g hx => le (e ?_)⟩
  obtain ⟨σ,eq⟩ := exists_gq_comp ι j
  rw [← eq,resQ_pre]
  exact (normal_GK L).conj_mem' _ ((mem_localGal L ι).mp hx) _

lemma finite_control (K : IntermediateField ℚ ℂ) [NumberField K]
    (U : (qbar →+* Qpbar p) → Set (GQp p)) (h : ∀ ι, U ι ∈ 𝓝 1) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L), K ≤ L ∧
      ∀ ι, ∃ j, ∃ σ : GK K, j.comp σ.val.toRingHom = ι ∧
        (localGal L ι : Set (GQp p)) ⊆ U j := by
  let i : qbar →+* Qpbar p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  let j (a : GQ ⧸ GK K) := i.comp a.out.toRingHom
  obtain ⟨L,hL,hK,le⟩ := localGal_small K
    (iInter_mem.mpr (fun a => h (j a)))
  refine ⟨L,hL,hK,fun ι => ?_⟩
  obtain ⟨τ,rfl⟩ := exists_gq_comp i ι
  let a : GQ ⧸ GK K := τ
  refine ⟨j a, ⟨a.out⁻¹ * τ, QuotientGroup.eq.mp (Quotient.out_eq a)⟩,
    RingHom.ext (fun x => congrArg i (a.out.apply_symm_apply (τ x))),
    (le _).trans (Set.iInter_subset _ a)⟩

lemma periodForm {B : Subalgebra ℚ_[p] (BD p)} {H : Subgroup (GQp p)}
    {r : H → GL n ℚ_[p]} : BTrivial B r ↔ ∃ x, GLIn B x ∧
      ∀ g : H, gm incD (r g) * glAct g.val x = x :=
  Iff.rfl

lemma BTrivial.change {B : Subalgebra ℚ_[p] (BD p)}
    {H K : Subgroup (GQp p)} {r : H → GL n ℚ_[p]} (h : BTrivial B r)
    (le : K ≤ H) {r' : K → GL n ℚ_[p]} (a : GL n ℚ_[p])
    (eq : ∀ g, r' g = a⁻¹ * r (Subgroup.inclusion le g) * a) : BTrivial B r' := by
  rw [periodForm] at h ⊢
  obtain ⟨x,hx,hp⟩ := h
  have ha : GLIn B (gm incD a) :=
    ⟨fun _ _ => B.algebraMap_mem _,fun _ _ => B.algebraMap_mem _⟩
  refine ⟨_, ha.inv.mul hx, fun g => ?_⟩
  rw [eq,map_mul,map_mul,map_mul,map_inv,map_inv,glAct_rat,
    mul_assoc,mul_inv_cancel_left,mul_assoc]
  have e : gm incD (r (Subgroup.inclusion le g)) * glAct g.val x = x :=
    hp (Subgroup.inclusion le g)
  rw [e]

lemma change_embedding {B : Subalgebra ℚ_[p] (BD p)}
    {ι j : qbar →+* Qpbar p} {σ : GK K}
    (e : j.comp σ.val.toRingHom = ι)
    {U : Subgroup (GQp p)}
    {uj : U ≤ localGal K j}
    (ht : BTrivial B (fun g => ρ (resK K j (Subgroup.inclusion uj g))))
    {L : IntermediateField ℚ ℂ} (h : K ≤ L)
    (le : localGal L ι ≤ U) :
    BTrivial B (fun g => ρ (Subgroup.inclusion (GK_antitone h) (resK L ι g))) := by
  refine BTrivial.change ht le (ρ σ) (fun g => ?_)
  have eq : Subgroup.inclusion (GK_antitone h) (resK L ι g) =
      σ⁻¹ * resK K j (Subgroup.inclusion uj (Subgroup.inclusion le g)) * σ := by
    apply Subtype.ext
    rw [Subgroup.coe_inclusion,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,
      coe_resK,coe_resK,Subgroup.coe_inclusion,Subgroup.coe_inclusion]
    rw [show resQ ι = resQ (j.comp _) from congrArg resQ e.symm, resQ_pre]
  simp only [eq,map_mul,map_inv]

lemma globalize [NumberField K] {B : Subalgebra ℚ_[p] (BD p)}
    (mem : ∀ g, ρ g ∈ G.pts ℚ_[p])
    (pot : ∀ j, ∃ (U : Subgroup (GQp p)) (le : U ≤ localGal K j),
      IsOpen (U : Set (GQp p)) ∧ PeriodProperty G B
        (fun g => ρ (resK K j (Subgroup.inclusion le g)))) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K ≤ L),
      AtAll G B (ρ.comp (Subgroup.inclusion (GK_antitone h))) := by
  choose U le op ht using pot
  obtain ⟨L,hL,h,ctrl⟩ := finite_control (p := p) K (fun j => (U j : Set (GQp p)))
    (fun j => (op j).mem_nhds (U j).one_mem)
  refine ⟨L,hL,h,fun ι _ _ _ f => ?_⟩
  obtain ⟨j,σ,e,hU⟩ := ctrl ι
  exact change_embedding (ρ := f.onRep mem) (uj := le j) e (ht j _ f) h hU

namespace LiftPackage
variable [NumberField K] (W : LiftPackage c ρ μ') (ι : qbar →+* Qpbar p)

/-- Restrict to a small enough local Galois group. -/
lemma shrink {P : localGal K ι → Prop} (h : ∀ᶠ g in 𝓝 1, P g) :
    ∃ (H : Subgroup (GQp p)) (le : H ≤ localGal K ι),
      IsOpen (H : Set (GQp p)) ∧ ∀ g : H, P (Subgroup.inclusion le g) := by
  rw [nhds_subtype] at h
  obtain ⟨_,o,e⟩ := h
  obtain ⟨L,_,le,small⟩ := localGal_small K o
  exact ⟨localGal L ι,localGal_antitone ι le,isOpen_localGal L ι,
    fun g => e (small ι g.prop)⟩

lemma enlarge_st (pmt : PotentialMonodromy) :
    GLIn (enlarge (BS p)) (W.X ι) := by
  obtain ⟨H,le,o,h⟩ := shrink ι (W.eventually_rational ι)
  obtain ⟨r,cr,eq⟩ := W.rational_lift ι le h
  have hp : IsPeriod r (W.X ι) := fun g => W.period_of_agree ι (Subgroup.inclusion le g) (eq g)
  obtain ⟨U,u,op,ht⟩ := pmt p o r cr ⟨_,⟨fun _ _ => trivial,fun _ _ => trivial⟩,hp⟩
  exact (IsPeriod.hull_of_trivial (fun g => hp (Subgroup.inclusion u g)) op ht).mono
    fixedHull_le

include W

lemma potential_of_package (pmt : PotentialMonodromy) (fixed : BCFixed) :
    Potential c ρ := by
  intro r hr
  refine globalize hr.mem (fun j => ?_)
  obtain ⟨H,le,o,h⟩ := shrink j (W.eventually_agree j hr)
  let r0 := (r.comp (resK K j)).comp (Subgroup.inclusion le)
  have cr0 : Continuous r0 :=
    (hr.continuous.comp (continuous_resK K j)).comp
      (show Continuous (Subgroup.inclusion le) from continuous_subtype_val.subtype_mk _)
  have hp : IsPeriod r0 (W.X j) := fun g => W.period_of_agree j (Subgroup.inclusion le g) (h g)
  obtain ⟨U,u,op,ht⟩ := pmt p o r0 cr0 ⟨_,⟨fun _ _ => trivial,fun _ _ => trivial⟩,hp⟩
  refine ⟨U,u.trans le,op, of_standard_period (.st fixed) .st op (fun _ => hr.mem _)
    (W.mem _) (fun g => hp (Subgroup.inclusion u g)) ht⟩

end LiftPackage

end OAI.NumberTheory.Transcendence.MumfordTate.JLift
