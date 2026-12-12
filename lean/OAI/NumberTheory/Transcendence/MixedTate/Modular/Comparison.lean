module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Velocity
public import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Formula
import OAI.NumberTheory.Transcendence.Groups.RSys.Polarization
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# Comparing packets

Given packets with μ-model witnesses and good geometric properties over ℚ
and Qbar (here: genericity and polarization), we get full freedom of
movements on their regulator vectors. Also, we can compare any geometric
packet over Qbar to one of these covering the same orbit and weight.
This uses movements at both ground fields.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

open Groups Matrix Movement

lemma wt_lt (m : ℕ) : wt m < -2 := by unfold wt; omega
lemma wt_ne (m : ℕ) : wt m ≠ 0 := by unfold wt; omega
lemma wt_odd (m : ℕ) : Odd (wt m) := ⟨-(m : ℤ) - 2, by unfold wt; omega⟩
lemma wt_injective : Function.Injective wt := by
  intro n m h; unfold wt at h; omega

variable {O : Orbit} {m : ℕ}
variable {arith : RSys.Pred ⊥ HT} {geom : RSys.Pred qbar HT}

namespace Packet

variable (p : Packet O m)

def VQ : RSys ⊥ HT O.Ax := p.V.restrict ⊥ id

def EQ : RSys ⊥ HT O.ExtAx := p.VQ.centeredExtension p.u

lemma pureWeightQ : p.VQ.PureWeight id (wt m) := p.pureWeight

structure Seed (arith : RSys.Pred ⊥ HT) (geom : RSys.Pred qbar HT) (p : Packet O m) : Prop where
  arith : arith p.EQ
  geom : geom p.E
  polar : ∃ i t, p.VQ.Polarizable i t
  witness : ∃ W : PureWitness O m p.VQ, W.MuModel

lemma irrational [Rankin.LValues] : ¬ IsRationalPoint ℚ p.u := by
  intro h
  have e : p.u ∘ Sum.inr = 0 := by
    refine funext fun f => neg_eq_self.mp ((p.conj_minus f).symm.trans ?_)
    exact congrFun (h conjGal (.rat _)) (.inr f)
  obtain ⟨A,-,ha⟩ := p.regulator
  let f : O := Classical.ofNonempty
  rw [e, mulVec_zero] at ha
  exact mul_ne_zero (zpow_ne_zero _ tau_ne_zero)
    (Rankin.LValues.ne_zero f.val _ (by omega)) (congrFun ha.symm f)

variable {p}
lemma Seed.simple [NoMix] [GaloisTheory] (h : Seed arith geom p) : Simple p.VQ := by
  intro S hS
  obtain ⟨W,hW⟩ := h.witness
  obtain ⟨_,_,hp⟩ := h.polar
  obtain ⟨F,hF,-,rfl⟩ := hp.projector hS
  by_cases e : F = 0
  · left
    simp [e]
  right
  have hu := PureWitness.end_isUnit hW hF e
  exact LinearMap.range_eq_top.mpr (mbij_gl hu.unit).surjective

lemma Seed.apart [NoMix] {O' : Orbit} {m' : ℕ} {q : Packet O' m'}
    (h : Seed arith geom p) (h' : Seed arith geom q)
    (hne : O ≠ O') (hm : m = m') (F) (hF : p.VQ.IsHom q.VQ F) :
    F = 0 := by
  subst m'
  obtain ⟨_,hW⟩ := h.witness
  obtain ⟨_,hW'⟩ := h'.witness
  exact PureWitness.hom_zero hW hW' hne hF

section

variable [NoMix] [GaloisTheory] [Rankin.LValues]

lemma Seed.free (ha : arith.IsHGeneric id) (h : Seed arith geom p) : Free ⊤ p.u := by
  obtain ⟨_,hA⟩ := ha.movement_action (wt_ne m)
  exact free_top (hA p.pureWeightQ h.arith) h.simple p.irrational

lemma Seed.free_family (ha : arith.IsHGeneric id)
    {ι : Type} {o : ι → Orbit} {k : ι → ℕ}
    {p : ∀ i, Packet (o i) (k i)}
    (h : ∀ i, Seed arith geom (p i))
    (hk : ∀ i, k i = m)
    (ho : Function.Injective o)
    (x : ∀ i, (o i).Ax → ℂ) :
    ∃ φ, ∀ i, ev (p i).u φ = x i := by
  obtain ⟨a,hA⟩ := ha.movement_action (wt_ne m)
  exact simultaneous (a := a) _ _
    (fun i => hA (hk i ▸ (p i).pureWeightQ) (h i).arith)
    (fun i => (h i).simple)
    (fun i j ne => (h i).apart (h j) (ho.ne ne) ((hk i).trans (hk j).symm))
    (fun i => (p i).irrational) x

end

variable (p)

def regulatorMat : GL O ℂ := p.regulator.choose
lemma regulatorMat_rat : IsRationalPoint qbar p.regulatorMat := p.regulator.choose_spec.1

lemma derivative_minus (D : CDer) :
    p.regulatorMat.val *ᵥ ((D ∘ p.u) ∘ Sum.inr) =
      D ∘ (tau ^ wt m • O.L m) := by
  rw [← p.regulator.choose_spec.2]
  funext i
  rw [Function.comp_apply, mulVec, mulVec, dotProduct, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have r := isRationalPoint_matrix_iff.mp (isRationalPoint_gl_iff.mp p.regulatorMat_rat) i j
  obtain ⟨z,hz⟩ := isRationalPoint_iff.mp r
  have e : D (p.regulator.choose.val i j) = 0 := hz ▸ D.eq_zero_qbar z.property
  rw [D.leibniz, e, smul_zero, add_zero]
  rfl

variable {p} {q : Packet O m}

lemma ev_minus_zero (hg : geom.IsHGeneric id) (hp : geom p.E) (hq : geom q.E)
    {φ : Move} (h : ev q.u φ = 0) :
    ev p.u φ ∘ Sum.inr = 0 := by
  obtain ⟨D,-,hD⟩ := hg.realizesMove (wt_ne m) φ
  apply (mbij_gl p.regulatorMat).injective
  rw [← hD.hit p.pureWeight hp, p.derivative_minus, ← q.derivative_minus,
    hD.hit q.pureWeight hq, h, mulVec_zero]
  exact mulVec_zero _

lemma ev_zero_of_ev_zero (hg : geom.IsHGeneric id) (hp : geom p.E) (hq : geom q.E)
    (W : PureWitness O m p.VQ) {φ : Move} (h : ev q.u φ = 0) :
    ev p.u φ = 0 := by
  refine W.detect_minus (ev_minus_zero hg hp hq h) ?_
  obtain ⟨a,hA⟩ := hg.movement_action (wt_ne m)
  let t : RSys.Gen qbar HT := .inl PureWitness.distinguish
  change ((p.V.gen t).val *ᵥ _) ∘ _ = _
  rw [← hA p.pureWeight hp]
  exact ev_minus_zero hg hp hq (by rw [hA q.pureWeight hq, h, mulVec_zero])

/-- Isomorphism of packets over Qbar, given by a kernel map F. -/
structure IsIso (p q : Packet O m) (F : GL O.Ax ℂ) : Prop where
  hom : p.V.IsHom q.V F.val
  shift : IsRationalPoint ℚ (q.u - F.val *ᵥ p.u)

namespace IsIso

variable {F : GL O.Ax ℂ}

lemma extension (h : p.IsIso q F) :
    p.E.IsHom q.E (glAffine F (q.u - F.val *ᵥ p.u)).val :=
  RSys.hom_centeredExtension h.hom h.shift

lemma refl (p : Packet O m) : p.IsIso p 1 :=
  ⟨p.V.isHom_id, by simp⟩

lemma symm (h : p.IsIso q F) : q.IsIso p F⁻¹ := by
  refine ⟨h.hom.inv, ?_⟩
  have u := (h.hom.inv.rat.mulVec h.shift).neg
  rwa [mulVec_sub, mulVec_mulVec, Units.inv_mul, one_mulVec, neg_sub] at u

lemma trans (h : p.IsIso q F) {r : Packet O m} {G : GL O.Ax ℂ}
    (h' : q.IsIso r G) : p.IsIso r (G * F) := by
  refine ⟨h'.hom.comp h.hom, ?_⟩
  have u := h'.shift.add (h'.hom.rat.mulVec h.shift)
  rw [mulVec_sub, mulVec_mulVec, sub_add_sub_cancel] at u
  exact u

lemma movement (h : p.IsIso q F) (φ : Move) : ev q.u φ = F.val *ᵥ ev p.u φ := by
  have sm {x : ℂ} (hx : IsRationalPoint ℚ x) (y : ℂ) : φ.val (x*y) = x * φ.val y := by
    obtain ⟨z,rfl⟩ := isRationalPoint_iff.mp hx
    rw [← Algebra.smul_def, map_smul, Algebra.smul_def]
  funext i
  have e := sm (isRationalPoint_pi_iff.mp h.shift i) 1
  rw [mul_one, show φ.val 1 = 0 from φ.prop, mul_zero,
    Pi.sub_apply, map_sub, sub_eq_zero] at e
  rw [ev_apply, e, mulVec, mulVec, dotProduct, dotProduct, map_sum]
  exact Finset.sum_congr rfl fun j _ => sm (isRationalPoint_matrix_iff.mp h.hom.rat i j) _

lemma free (h : p.IsIso q F) (hp : Free ⊤ p.u) : Free ⊤ q.u := by
  intro y
  obtain ⟨x,rfl⟩ := (mbij_gl F).surjective y
  obtain ⟨φ,hφ,rfl⟩ := hp x
  exact ⟨φ,hφ,h.movement φ⟩

lemma unique (h : p.IsIso q F) (hp : Free ⊤ p.u) {G : GL O.Ax ℂ}
    (h' : p.IsIso q G) : F = G := by
  refine Units.ext (Matrix.mulVec_injective (funext fun x => ?_))
  obtain ⟨φ,-,rfl⟩ := hp x
  rw [← h.movement, ← h'.movement]

lemma plus_change (h : p.IsIso q F) :
    Sum.elim q.plus 0 = F.val *ᵥ Sum.elim p.plus 0 + (q.u - F.val *ᵥ p.u) := by
  have a (r : Packet O m) :
      (2 : ℂ) • Sum.elim r.plus 0 = r.u + twist conjGal r.u := by
    funext i
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    cases i with
    | inl f =>
      change 2 * r.plus f = r.plus f + (starRingEnd ℂ) (r.plus f)
      rw [r.conj_plus, two_mul]
    | inr f =>
      change 2 * 0 = r.minus f + (starRingEnd ℂ) (r.minus f)
      rw [r.conj_minus, mul_zero, add_neg_cancel]
  have e := h.shift conjGal (.rat _)
  rw [twist_sub, twist_matrix_mulVec, h.hom.rat conjGal (.rat _), sub_eq_iff_eq_add] at e
  apply smul_right_injective _ (two_ne_zero (α := ℂ))
  beta_reduce
  rw [a, e, smul_add, ← mulVec_smul, a, mulVec_add, two_smul ℂ]
  abel

lemma plus_mem (h : p.IsIso q F) {K : IntermediateField ℚ ℂ} (hp : ∀ f, p.plus f ∈ K)
    (f : O) : q.plus f ∈ K := by
  have mem {x} (hx : IsRationalPoint ℚ x) : x ∈ K := by
    obtain ⟨z,rfl⟩ := isRationalPoint_iff.mp hx
    exact K.algebraMap_mem z
  change Sum.elim q.plus (0 : O → ℂ) (.inl f) ∈ K
  rw [h.plus_change, Pi.add_apply]
  refine add_mem (sum_mem fun i _ =>
    mul_mem (mem (isRationalPoint_matrix_iff.mp h.hom.rat _ _)) ?_)
    (mem (isRationalPoint_pi_iff.mp h.shift _))
  cases i
  · exact hp _
  · exact zero_mem _

end IsIso

lemma Seed.compare [NoMix] [GaloisTheory] [Rankin.LValues]
    (ha : arith.IsHGeneric id) (hg : geom.IsHGeneric id)
    (h : Seed arith geom p) (hq : geom q.E) :
    ∃ F, p.IsIso q F := by
  obtain ⟨W,-⟩ := h.witness
  obtain ⟨a,hA⟩ := hg.movement_action (wt_ne m)
  obtain ⟨F,hm,hs,-⟩ := transfer_iso (hA p.pureWeight h.geom)
    (hA q.pureWeight hq) (h.free ha)
    (fun _ => ev_zero_of_ev_zero hg h.geom hq W)
  exact ⟨F,hm,hs⟩

end Packet

/-- Hypotheses on the classes arith (over ℚ) and geom (over Qbar):
genericity, existence of seeds, and a few inputs on modular forms. -/
structure Environment (arith : RSys.Pred ⊥ HT) (geom : RSys.Pred qbar HT) : Prop where
  noMix : NoMix
  galois : GaloisTheory
  lValues : Rankin.LValues
  seeds (O : Orbit) (m : ℕ) : ∃ p : Packet O m, Packet.Seed arith geom p
  arith : arith.IsHGeneric id
  geom : geom.IsHGeneric id

namespace Environment

variable (h : Environment arith geom)
include h

lemma compare {p q : Packet O m} (hp : geom p.E) (hq : geom q.E) :
    ∃ F, p.IsIso q F := by
  have := h.noMix; have := h.galois; have := h.lValues
  obtain ⟨_,hs⟩ := h.seeds O m
  obtain ⟨_,h₁⟩ := hs.compare h.arith h.geom hp
  obtain ⟨_,h₂⟩ := hs.compare h.arith h.geom hq
  exact ⟨_, h₁.symm.trans h₂⟩

lemma free {p : Packet O m} (hp : geom p.E) : Free ⊤ p.u := by
  have := h.noMix; have := h.galois; have := h.lValues
  obtain ⟨_,hs⟩ := h.seeds O m
  obtain ⟨_,hi⟩ := h.compare hs.geom hp
  exact hi.free (hs.free h.arith)

lemma free_family {ι : Type} {o : ι → Orbit} {k : ι → ℕ}
    {p : ∀ i, Packet (o i) (k i)}
    (hp : ∀ i, geom (p i).E)
    (hk : ∀ i, k i = m)
    (ho : Function.Injective o)
    (x : ∀ i, (o i).Ax → ℂ) :
    ∃ φ, ∀ i, ev (p i).u φ = x i := by
  have := h.noMix; have := h.galois; have := h.lValues
  choose s hs using fun i => h.seeds (o i) (k i)
  choose F hF using fun i => h.compare (hs i).geom (hp i)
  choose y hy using fun i => (mbij_gl (F i)).surjective (x i)
  obtain ⟨φ,hφ⟩ := Packet.Seed.free_family h.arith hs hk ho y
  exact ⟨φ, fun i => by rw [(hF i).movement, hφ, hy]⟩

omit h in
private lemma sum_functional :
    ∃ f : (ℕ → ℂ) →ₗ[ℂ] ℂ, ∀ i x, f (fun j => if i = j then x else 0) = x := by
  obtain ⟨g,hg⟩ := (Finsupp.lcoeFun (α := ℕ) (R := ℂ) (M := ℂ)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  refine ⟨(Finsupp.linearCombination ℂ (fun _ => (1 : ℂ))).comp g, fun i x => ?_⟩
  have e : (fun j => if i = j then x else 0) =
      Finsupp.lcoeFun (R := ℂ) (Finsupp.single i x) :=
    funext fun j => (Finsupp.single_apply ..).symm
  rw [e, LinearMap.comp_apply, ← LinearMap.comp_apply g, hg]
  simp

/-- Starting from a subfield annihilated by velocity cuts of our weights,
obtain arbitrary translation velocities on any geometric packets,
one per orbit and weight, by derivations annihilating that subfield. -/
lemma assign {K : IntermediateField qbar ℂ}
    (hK : ∀ m D, RSys.IsVelocityCut geom (wt m) D → K ≤ D.constField)
    {ι : Type} {o : ι → Orbit} {k : ι → ℕ} {p : ∀ i, Packet (o i) (k i)}
    (hp : ∀ i, geom (p i).E)
    (hi : Function.Injective fun i => (o i, k i))
    (x : ∀ i, (o i).Ax → ℂ) :
    ∃ D : CDer, K ≤ D.constField ∧
      ∀ i, (p i).E.velocity D = infinitesimalTranslation (-(x i)) := by
  choose φ hφ using fun m => h.free_family (fun i : {i // k i = m} => hp i.val)
    (fun i => i.property)
    (fun i j e => Subtype.ext (hi (Prod.ext e (i.property.trans j.property.symm))))
    (fun i => x i.val)
  choose D hc hD using fun m => h.geom.realizesMove (wt_ne m) (φ m)
  have e (m i) :
      (p i).E.velocity (D m) =
        if k i = m then infinitesimalTranslation (-x i) else 0 := by
    rw [Packet.E, hD m (p i).pureWeight (hp i)]
    by_cases hm : k i = m
    · rw [ite_eq_left (congrArg wt hm), ite_eq_left hm,
        show ev _ _ = _ from hφ m ⟨i,hm⟩]
    · rw [ite_eq_right (wt_injective.ne hm), ite_eq_right hm, neg_zero, infinitesimalTranslation_zero]
  obtain ⟨f,hf⟩ := sum_functional
  refine ⟨CDer.combine f D, ?_, fun i => ?_⟩
  · intro z hz
    have a : (fun i => D i z) = 0 := funext fun m => hK m _ (hc m) hz
    rw [CDer.mem_constField, CDer.combine_apply, a, map_zero]
  ext a b
  rw [RSys.velocity_combine]
  refine Eq.trans (congrArg f (funext fun m => ?_)) (hf (k i) _)
  rw [e]
  split <;> rfl

lemma independent {K : IntermediateField qbar ℂ}
    (hK : ∀ m D, RSys.IsVelocityCut geom (wt m) D → K ≤ D.constField)
    (ht : tau ∈ K)
    {c : Choice} (hc : ∀ i, geom (c.pkt i).E) :
    AlgebraicIndependent K c.coords := by
  refine CDer.algebraicIndependent ?_
  intro v
  choose y hy using fun i =>
    (mbij_gl (c.pkt i).regulatorMat).surjective
      (tau ^ wt i.val.2 • fun f => v (.inr ⟨i,f⟩))
  let x (i : c.S) := Sum.elim (fun f => v (.inl ⟨i,f⟩)) (y i)
  obtain ⟨D,hk,hD⟩ := h.assign hK hc Subtype.val_injective x
  have e (i) : D ∘ (c.pkt i).u = x i := RSys.translation_derivative (hD i)
  refine ⟨D,hk,?_⟩
  rintro (⟨i,f⟩|⟨i,f⟩)
  · exact congrFun (e i) (.inl f)
  have m := (c.pkt i).derivative_minus D
  rw [e, show x i ∘ Sum.inr = y i from rfl, hy] at m
  have a := congrFun m.symm f
  rw [Function.comp_apply, Pi.smul_apply, smul_eq_mul, D.leibniz,
    show D (tau ^ wt i.val.2) = 0 from hk (zpow_mem ht _), smul_zero, add_zero] at a
  exact mul_left_cancel₀ (zpow_ne_zero (wt i.val.2) tau_ne_zero) a

end Environment
end OAI.NumberTheory.Transcendence.MixedTate.Modular
