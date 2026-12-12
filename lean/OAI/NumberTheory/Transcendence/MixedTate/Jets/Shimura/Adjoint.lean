module
import Mathlib.Topology.Algebra.Group.OpenMapping
public import Mathlib.Topology.Algebra.Group.Units
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Cayley
import Mathlib.Topology.Baire.LocallyCompactRegular
public import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura.AdjointSpec
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.DatumRepolarize
public import OAI.NumberTheory.Transcendence.Groups.Structure.Reductive

/-!
# Adjoint groups of Shimura data

For connected reductive groups, the Cartan and nontriviality conditions descend through
central projections. The nontriviality condition can be tested on the direct factors of
an adjoint group. We also compare the resulting adjoint data and obtain local analytic
retractions for the Siegel slices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura

open Groups Matrix Exponential.Siegel Set
open scoped Matrix.Norms.Elementwise commutatorElement

attribute [local instance 100] LieRing.ofAssociativeRing

variable {l m n : Type} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} {H : Subgroup (GL m ℂ)}
  {K : Subgroup (GL l ℂ)} {x y : HMap n} {g : ℕ}

lemma subgroupCenter_eq_bot_of_adjoint (d : QRed G) (p : CentralProj G H) (hp : IsAdjointProjection p) :
    subgroupCenter H = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  obtain ⟨b, hb, rfl⟩ := p.surj (mem_subgroupCenter.mp ha).1
  exact p.ker_center_iff.mp hp _ (p.center_reflect d hb ha)

lemma commutator_eq_self_of_center_eq_bot (d : QRed G) (hz : subgroupCenter G = ⊥) : ⁅G,G⁆ = G := by
  refine le_antisymm G.commutator_le_self ?_
  intro a ha
  obtain ⟨z, hz', b, hb, rfl⟩ := d.mul_center ha
  rw [show z = 1 from hz.le hz', one_mul]
  exact hb

variable {N : Subgroup (GL n ℂ)}

lemma commute_of_mem_fixedCentralizer {a b} (ha : a ∈ N) (hb : b ∈ fixedCentralizer G N) :
    Commute a b :=
  Subgroup.mem_centralizer_iff.mp hb.2 a ha

structure RationalNormalSubgroup (G N : Subgroup (GL n ℂ)) : Prop where
  le : N ≤ G
  closed : ZClosed (N : Set (GL n ℂ))
  rational : DefinedOver ℚ (N : Set (GL n ℂ))
  normalizes : G ≤ Subgroup.normalizer (N : Set (GL n ℂ))

namespace RationalNormalSubgroup

lemma exists_mul_mem_fixedCentralizer (h : RationalNormalSubgroup G N) (d : QRed G) {a} (ha : a ∈ G) :
    ∃ b ∈ N, ∃ c ∈ fixedCentralizer G N, b * c = a := by
  have hr := reductive_normal d.closed d.reductive h.closed h.le h.normalizes
  obtain ⟨c,hc,b,hb,rfl⟩ := mul_fixedCentralizer d.closed d.connected hr
    (h.le.trans Subgroup.le_normalizer) ha
  replace hc := zIdentityComponent_le _ hc
  replace hb := Subgroup.le_normalizer_iff_commutator_le_left.mp h.normalizes hb
  exact ⟨b,hb,c,hc,commute_of_mem_fixedCentralizer hb hc⟩

lemma fixedCentralizer_normal (h : RationalNormalSubgroup G N) (d : QRed G) :
    RationalNormalSubgroup G (fixedCentralizer G N) := by
  refine ⟨inf_le_left, closed_fixedCentralizer d.closed _, d.rational.inf h.rational.centralizer, ?_⟩
  intro a ha
  obtain ⟨b,hb,c,hc,rfl⟩ := h.exists_mul_mem_fixedCentralizer d ha
  refine mul_mem (Subgroup.centralizer_le_normalizer _ ?_) (Subgroup.le_normalizer hc)
  exact Subgroup.mem_centralizer_iff.mpr fun _ hw => (commute_of_mem_fixedCentralizer hb hw).symm

lemma trans (h : RationalNormalSubgroup G N) (d : QRed G) {M} (h' : RationalNormalSubgroup N M) : RationalNormalSubgroup G M := by
  refine ⟨h'.le.trans h.le, h'.closed, h'.rational, ?_⟩
  intro a ha
  obtain ⟨b,hb,c,hc,rfl⟩ := h.exists_mul_mem_fixedCentralizer d ha
  refine mul_mem (h'.normalizes hb) (Subgroup.centralizer_le_normalizer _ ?_)
  exact Subgroup.mem_centralizer_iff.mpr fun _ hw => commute_of_mem_fixedCentralizer (h'.le hw) hc

lemma eq_one_of_mem_fixedCentralizer (h : RationalNormalSubgroup G N) (d : QRed G) (hz : subgroupCenter G = ⊥) {a}
    (ha : a ∈ N) (ha' : a ∈ fixedCentralizer G N) : a = 1 := by
  refine hz.le (mem_subgroupCenter.mpr ⟨h.le ha, ?_⟩)
  intro u hu
  obtain ⟨b,hb,c,hc,rfl⟩ := h.exists_mul_mem_fixedCentralizer d hu
  exact (commute_of_mem_fixedCentralizer hb ha').mul_left (commute_of_mem_fixedCentralizer ha hc).symm

lemma exists_directFactorProjection (h : RationalNormalSubgroup G N) (d : QRed G) (hz : subgroupCenter G = ⊥) :
    ∃ f : G →* GL n ℂ, IsDirectFactorProjection f ∧ f.range = N ∧
      ∀ a : G, a.val ∈ fixedCentralizer G N → f a = 1 := by
  let M := fixedCentralizer G N
  have m := h.fixedCentralizer_normal d
  let : Affine G := d.closed.affine
  let : Affine N := h.closed.affine
  let : Affine M := m.closed.affine
  let q : N × M →* G :=
    { toFun := fun u => ⟨u.1.val * u.2.val, mul_mem (h.le u.1.property) (m.le u.2.property)⟩
      map_one' := Subtype.ext (one_mul _)
      map_mul' := fun a b => Subtype.ext
        ((commute_of_mem_fixedCentralizer b.1.property a.2.property).mul_mul_mul_comm ..) }
  have hq : Regular q :=
    (regular_fst.subtype_val.mul regular_snd.subtype_val).subtype_mk _
  have surj : Function.Surjective q := by
    intro a
    obtain ⟨b,hb,c,hc,e⟩ := h.exists_mul_mem_fixedCentralizer d a.property
    exact ⟨(⟨b,hb⟩,⟨c,hc⟩),Subtype.ext e⟩
  let p := N.subtype.comp (MonoidHom.fst N M)
  have ker : q.ker ≤ p.ker := by
    intro a ha
    have he : a.1.val * a.2.val = 1 := congrArg Subtype.val (q.mem_ker.mp ha)
    apply h.eq_one_of_mem_fixedCentralizer d hz a.1.property
    rw [eq_inv_of_mul_eq_one_left he]
    exact inv_mem a.2.property
  obtain ⟨f,hf,e⟩ := hq.exists_factor surj regular_fst.subtype_val ker
  have eq (a : G) {b c} (hb : b ∈ N) (hc : c ∈ M) (he : b * c = a.val) : f a = b := by
    rw [← show q (⟨b,hb⟩,⟨c,hc⟩) = a from Subtype.ext he]
    exact DFunLike.congr_fun e _
  have hr : f.range = N := by
    apply le_antisymm
    · rintro _ ⟨a,rfl⟩
      obtain ⟨b,hb,c,hc,he⟩ := h.exists_mul_mem_fixedCentralizer d a.property
      rwa [eq a hb hc he]
    · intro a ha
      exact ⟨⟨a,h.le ha⟩,eq _ ha M.one_mem (mul_one _)⟩
  refine ⟨f, ⟨hf, ?_, hr.le.trans h.le, fun _ ha => eq _ (hr.le ha) M.one_mem (mul_one _), ?_⟩,
    hr, fun _ ha => eq _ N.one_mem ha (one_mul _)⟩
  · intro σ hσ a ha ha'
    obtain ⟨b,hb,c,hc,he⟩ := h.exists_mul_mem_fixedCentralizer d ha
    rw [eq _ hb hc he]
    refine (eq _ (h.rational σ hσ hb) (m.rational σ hσ hc) ?_).symm
    rw [← twist_mul, he]
  · intro z hz' a ha
    apply commute_of_mem_fixedCentralizer (hr.le hz')
    obtain ⟨b,hb,c,hc,he⟩ := h.exists_mul_mem_fixedCentralizer d a.property
    rw [← he, ← eq a hb hc he, f.mem_ker.mp ha, one_mul]
    exact hc

lemma exists_simple_normal_le (h : RationalNormalSubgroup G N) (d : QRed G) (hN : N ≠ ⊥) :
    ∃ M ≤ N, RationalNormalSubgroup G M ∧ IsQSimple M := by
  let I := { M // M ≤ N ∧ RationalNormalSubgroup G M ∧ M ≠ ⊥ }
  let : Nonempty I := ⟨N, le_rfl, h, hN⟩
  obtain ⟨⟨M, hle, m, hne⟩, hmin⟩ := exists_minimal_zClosed (fun i : I => i.property.2.1.closed)
  refine ⟨M, hle, m, hne, ?_⟩
  intro K hK hc hr _ hn
  refine or_iff_not_imp_left.mpr fun hne => le_antisymm hK ?_
  exact hmin ⟨K, hK.trans hle, m.trans d ⟨hK,hc,hr,hn⟩,hne⟩ hK

end RationalNormalSubgroup

lemma noTrivial_of_sv3 (d : QRed G) (hz : subgroupCenter G = ⊥)
    (hx : SV3 G x) : NoTrivial G x := by
  intro N hN hc hr hn hmem
  have n : RationalNormalSubgroup G N := ⟨hN,hc,hr,hn⟩
  by_cases h : fixedCentralizer G N = ⊥
  · intro a ha
    obtain ⟨b,hb,c,hc,rfl⟩ := n.exists_mul_mem_fixedCentralizer d (G.commutator_le_self ha)
    rwa [show c = 1 from h.le hc, mul_one]
  obtain ⟨M,hle,m,hs⟩ := (n.fixedCentralizer_normal d).exists_simple_normal_le d h
  obtain ⟨f,hf,r,e⟩ := m.exists_directFactorProjection d hz
  refine False.elim (hx f hf (r.symm ▸ hs) ?_)
  intro s
  rw [extendGL, dite_eq_left (hN (hmem s))]
  refine e _ ⟨hN (hmem s), ?_⟩
  exact Subgroup.mem_centralizer_iff.mpr fun _ hy =>
    (commute_of_mem_fixedCentralizer (hmem s) (hle hy)).symm

lemma IsDirectFactorProjection.qRed_range_and_ker (d : QRed G) {f : G →* GL n ℂ} (h : IsDirectFactorProjection f) :
    QRed f.range ∧ QRed (f.ker.map G.subtype) := by
  let p := f.codRestrict G (fun a => h.sub ⟨a,rfl⟩)
  let q := fun a : G => (f a)⁻¹ * a.val
  have ker (a : G) : (p a)⁻¹ * a ∈ f.ker := by
    rw [f.mem_ker, map_mul, map_inv, h.fixes _ ⟨a,rfl⟩]
    exact inv_mul_cancel _
  have mul (a b : G) : q (a * b) = q a * q b := by
    have c : Commute (f b) (q a) := h.centralizes _ ⟨_,rfl⟩ _ (ker a)
    rw [show q b = (f b)⁻¹ * b.val from rfl, ← mul_assoc,
      c.symm.inv_right.eq]
    simp [q, mul_assoc]
  let r : G →* GL n ℂ := ⟨⟨q, by simp [q]⟩, mul⟩
  have eq : r.range = f.ker.map G.subtype := by
    apply le_antisymm
    · rintro _ ⟨a,rfl⟩
      exact ⟨_, ker a, rfl⟩
    · rintro _ ⟨a,ha,rfl⟩
      exact ⟨a, show q a = a.val by simp [q, f.mem_ker.mp ha]⟩
  rw [← eq]
  refine ⟨d.range h.regular h.rat, d.range (h.regular.inv.mul regular_id.subtype_val) ?_⟩
  intro σ hσ a ha ha'
  change twist σ ((f _)⁻¹ * a) = _
  rw [twist_mul, twist_inv, h.rat σ hσ a ha ha']
  rfl

lemma noTrivial_iff_all_directFactors (d : QRed G) (hz : subgroupCenter G = ⊥) (hx : HodgeMap G x) :
    NoTrivial G x ↔ ∀ f : G →* GL n ℂ, IsDirectFactorProjection f → f.range ≠ ⊥ →
      ¬ (∀ s, extendGL f (x s) = 1) := by
  refine ⟨?_, fun h => noTrivial_of_sv3 d hz fun f hf hs => h f hf hs.1⟩
  intro nt f h hs ht
  have dq := (h.qRed_range_and_ker d).2
  have le : G ≤ f.ker.map G.subtype := by
    apply (commutator_eq_self_of_center_eq_bot d hz).ge.trans (nt _ ?_ dq.closed dq.rational ?_ ?_)
    · rintro _ ⟨a,-,rfl⟩
      exact a.property
    · intro a ha
      refine Subgroup.le_normalizer_map _ ⟨⟨a,ha⟩,?_,rfl⟩
      rw [Subgroup.normalizer_eq_top]
      trivial
    · intro s
      refine ⟨⟨_, hx.mem s⟩, f.mem_ker.mpr ?_, rfl⟩
      simpa [extendGL, hx.mem s] using ht s
  apply hs
  rw [eq_bot_iff]
  rintro _ ⟨a,rfl⟩
  obtain ⟨b, hb, he⟩ := le a.property
  rw [← show b = a from Subtype.ext he]
  exact f.mem_ker.mp hb

lemma noTrivial_iff_sv3 (d : QRed G) (hz : subgroupCenter G = ⊥) (hx : HodgeMap G x) :
    NoTrivial G x ↔ SV3 G x :=
  ⟨fun h f hf hs => (noTrivial_iff_all_directFactors d hz hx).mp h f hf hs.1, noTrivial_of_sv3 d hz⟩

lemma noTrivial_iff_push (d : QRed G) (hx : HodgeMap G x) (p : CentralProj G H) :
    NoTrivial G x ↔ NoTrivial H (p.push x) := by
  constructor
  · intro nt N _ hc hr hn hm a ha
    obtain ⟨b,hb,rfl⟩ := p.der_image.ge ha
    apply (p.comap_mem (G.commutator_le_self hb)).mp
    refine nt _ (relComap_le _ _) (p.regular.relComap_closed d.closed hc)
      (p.comap_rat d hr) ?_ (fun s => (p.comap_mem (hx.mem s)).mpr (hm s)) hb
    intro a ha
    exact Subgroup.le_normalizer_map _ ⟨⟨a,ha⟩, Subgroup.le_normalizer_comap _
      (hn (p.range.le ⟨_,rfl⟩)),rfl⟩
  · intro nt N hN hc hr hn hm
    have le : ⁅H,H⁆ ≤ relMap p.hom N := by
      apply nt
      · rintro _ ⟨a,-,rfl⟩
        exact p.range.le ⟨_,rfl⟩
      · rw [← range_comp_inclusion _ hN]
        exact (p.map_regular hN).zClosed_range_subgroup hc
      · rw [← range_comp_inclusion _ hN]
        exact (p.map_rat hN).definedOver_range hr
      · intro a ha
        obtain ⟨b,rfl⟩ := p.range.ge ha
        exact Subgroup.le_normalizer_map _
          ⟨b, Subgroup.le_normalizer_comap G.subtype (hn b.property),rfl⟩
      · exact fun s => (p.image_rel hN).le ⟨_, hm s, rfl⟩
    rw [Subgroup.commutator_le]
    intro a ha b hb
    obtain ⟨z,hz,w,hw,rfl⟩ := d.mul_center ha
    obtain ⟨c,hc,e⟩ := (p.image_rel hN).ge (le (p.der_mem hw))
    rw [← (mem_subgroupCenter.mp hz).2 _ (G.commutator_le_self hw)]
    have hcen : (c⁻¹ * w) * z ∈ subgroupCenter G :=
      mul_mem (p.inv_mul_center (hN hc) (G.commutator_le_self hw) e) hz
    rw [show w * z = c * (c⁻¹ * w * z) by group]
    generalize c⁻¹ * w * z = t at hcen ⊢
    have : ⁅c * t, b⁆ = ⁅c, b⁆ := by
      rw [commutatorElement_def, commutatorElement_def, mul_assoc c t,
        ← (mem_subgroupCenter.mp hcen).2 _ hb]
      group
    rw [this]
    exact Subgroup.commutator_le.mp (Subgroup.le_normalizer_iff_commutator_le_left.mp hn)
      c hc b hb

lemma sameAdjoint_iff_isDatumIso {l' : Type} [Fintype l'] [DecidableEq l']
    {L : Subgroup (GL l' ℂ)} (d : QRed G) (hx : HodgeMap G x) {z : HMap l}
    (e : QRed K) (hz : HodgeMap K z) (p : CentralProj G H) (hp : IsAdjointProjection p)
    (q : CentralProj K L) (hq : IsAdjointProjection q) :
    SameAdjoint G x K z ↔ IsDatumIso H (p.push x) L (q.push z) := by
  have dh := p.target d
  have el := q.target e
  constructor
  · rintro ⟨M, hl, hr, ho⟩
    obtain ⟨a, ea⟩ := p.factor M.left d (hp.le.trans hl.ge)
    obtain ⟨b, eb⟩ := M.left.factor p d (hl.le.trans hp.ge)
    obtain ⟨c, ec⟩ := q.factor M.right e (hq.le.trans hr.ge)
    obtain ⟨r, er⟩ := M.right.factor q e (hr.le.trans hq.ge)
    have ab u (hu : u ∈ M.adj) : a.proj (b.proj u) = u := by
      obtain ⟨v,hv,rfl⟩ := M.left.surj hu
      rw [eb _ hv, ea _ hv]
    have cr u (hu : u ∈ M.adj) : c.proj (r.proj u) = u := by
      obtain ⟨v,hv,rfl⟩ := M.right.surj hu
      rw [er _ hv, ec _ hv]
    refine ⟨a.trans r dh, c.trans b el, ?_, ?_, ?_⟩
    · intro u hu
      rw [c.trans_proj _ _ ((a.trans ..).mem hu), a.trans_proj _ _ hu, cr _ (a.mem hu)]
      obtain ⟨v,hv,rfl⟩ := p.surj hu
      rw [ea _ hv, eb _ hv]
    · intro u hu
      rw [a.trans_proj _ _ ((c.trans ..).mem hu), c.trans_proj _ _ hu, ab _ (c.mem hu)]
      obtain ⟨v,hv,rfl⟩ := q.surj hu
      rw [ec _ hv, er _ hv]
    · have leq : (a.trans r dh).push (p.push x) = r.push (M.left.push x) := by
        funext s
        simp only [CentralProj.push, Function.comp_apply, a.trans_proj _ _ (p.mem (hx.mem s)),
          ea _ (hx.mem s)]
      rw [leq, ← show r.push (M.right.push z) = q.push z from funext fun s => er _ (hz.mem s)]
      exact r.realOrbit_push (M.right.hodge e hz).mem ho
  · rintro ⟨r,-,-,-,ho⟩
    have eq : IsAdjointProjection (p.trans r d) := by
      rw [IsAdjointProjection, CentralProj.ker_center_iff]
      intro a ha
      rw [p.trans_proj _ _ (mem_subgroupCenter.mp ha).1, p.ker_center_iff.mp hp _ ha, r.proj_one]
    have he : (p.trans r d).push x = r.push (p.push x) :=
      funext fun s => p.trans_proj _ _ (hx.mem s)
    rw [← he] at ho
    exact ⟨⟨_,L,el,p.trans r d,q⟩, eq,hq,ho⟩

section Proper

open Topology
open scoped Pointwise

lemma isProperMap_of_compact_ker {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Group X] [Group Y] [IsTopologicalGroup X] [IsTopologicalGroup Y]
    [SigmaCompactSpace X] [T2Space Y] [BaireSpace Y]
    (f : X →* Y) (hs : Function.Surjective f) (hf : Continuous f)
    (hk : IsCompact (f.ker : Set X)) : IsProperMap f := by
  have eq (s : Set X) : f ⁻¹' (f '' s) = s * (f.ker : Set X) := by
    ext x
    constructor
    · rintro ⟨y,hy,e⟩
      exact ⟨y,hy,y⁻¹ * x,f.mem_ker.mpr (by rw [map_mul,map_inv,e,inv_mul_cancel]),
        mul_inv_cancel_left ..⟩
    · rintro ⟨y,hy,z,hz,rfl⟩
      exact ⟨y,hy, by rw [map_mul,f.mem_ker.mp hz,mul_one]⟩
  have hq := (f.isOpenMap_of_sigmaCompact hs hf).isQuotientMap hf hs
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨hf,fun s h => hq.isClosed_preimage.mp ?_, ?_⟩
  · rw [eq]
    exact h.mul_right_of_isCompact hk
  · intro y
    obtain ⟨x,rfl⟩ := hs y
    rw [← image_singleton, eq]
    exact isCompact_singleton.mul hk

lemma sigmaCompactSpace_gl : SigmaCompactSpace (GL n ℂ) :=
  have : SigmaCompactSpace (Matrix n n ℂ) :=
    inferInstanceAs (SigmaCompactSpace (n → n → ℂ))
  have : SigmaCompactSpace (Matrix n n ℂ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  Units.isClosedEmbedding_embedProduct.sigmaCompactSpace

lemma isProperMap_of_regular_finite_ker (hG : ZClosed (G : Set (GL n ℂ))) {f : G →* GL m ℂ}
    (hf : Regular f) (hk : (f.ker : Set G).Finite) : IsProperMap f := by
  have : LocallyCompactSpace (Matrix m m ℂ) :=
    inferInstanceAs (LocallyCompactSpace (m → m → ℂ))
  have : SigmaCompactSpace (GL n ℂ) := sigmaCompactSpace_gl
  have : SigmaCompactSpace G := hG.isClosed_euclidean.sigmaCompactSpace
  have hr := (hf.zClosed_range_subgroup hG).isClosed_euclidean
  have : LocallyCompactSpace f.range := hr.locallyCompactSpace
  have hp := isProperMap_of_compact_ker f.rangeRestrict f.rangeRestrict_surjective
    (hf.continuous_euclidean.subtype_mk _)
    (by rw [MonoidHom.ker_rangeRestrict]; exact hk.isCompact)
  exact hr.isClosedEmbedding_subtypeVal.isProperMap.comp hp

lemma finite_ker_on_derived (d : QRed G) {f : G →* GL m ℂ}
    (hf : f.ker ≤ Subgroup.center G) :
    ((f.comp (Subgroup.inclusion G.commutator_le_self)).ker :
        Set (↥⁅G,G⁆)).Finite := by
  refine (d.finite_center_der.preimage Subtype.val_injective.injOn).subset ?_
  rw [← subgroupCenter_subgroupOf] at hf
  intro a ha
  exact ⟨hf (show Subgroup.inclusion G.commutator_le_self a ∈ f.ker from ha), a.property⟩

lemma isProperMap_on_derived (d : QRed G) {f : G →* GL m ℂ}
    (hf : Regular f) (hk : f.ker ≤ Subgroup.center G) :
    IsProperMap (f.comp (Subgroup.inclusion G.commutator_le_self)) :=
  isProperMap_of_regular_finite_ker d.der.closed (hf.comp (regular_inclusion G.commutator_le_self)) (finite_ker_on_derived d hk)

lemma isCompact_fixedPoints_iff {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Group X] [Group Y] [IsTopologicalGroup X] [T2Space X]
    (f : X →* Y) (hp : IsProperMap f) (hk : (f.ker : Set X).Finite)
    (p : X →* X) (hc : Continuous p) (q : Y → Y) (he : ∀ x, f (p x) = q (f x)) :
    IsCompact {x | p x = x} ↔ IsCompact {y | y ∈ range f ∧ q y = y} := by
  constructor
  · intro h
    let U (t : X) := {x | p x = t * x}
    have hu (t) : IsCompact (U t) := by
      rcases (U t).eq_empty_or_nonempty with ht | ⟨x, (hx : p x = t * x)⟩
      · rw [ht]; exact isCompact_empty
      have : U t = (x * ·) '' {x | p x = x} := by
        ext a
        constructor
        · intro (ha : p a = t * a)
          refine ⟨x⁻¹ * a, ?_, mul_inv_cancel_left ..⟩
          rw [mem_ofPred, map_mul, map_inv, hx, ha]
          group
        · rintro ⟨b,(hb : p b = b),rfl⟩
          change p (x * b) = _
          rw [map_mul, hx, hb, mul_assoc]
      rw [this]
      exact h.image (continuous_const.mul continuous_id)
    have : {y | y ∈ range f ∧ q y = y} = ⋃ t ∈ (f.ker : Set X), f '' U t := by
      ext y
      rw [mem_iUnion₂]
      constructor
      · rintro ⟨⟨x,rfl⟩,hx⟩
        exact ⟨p x * x⁻¹, f.mem_ker.mpr (by rw [map_mul,map_inv,he,hx,mul_inv_cancel]),
          x, (inv_mul_cancel_right ..).symm,rfl⟩
      · rintro ⟨t,ht,x,(hx : p x = t * x),rfl⟩
        exact ⟨mem_range_self _, by rw [← he, hx, map_mul, f.mem_ker.mp ht, one_mul]⟩
    rw [this]
    exact hk.isCompact_biUnion (fun t _ => (hu t).image hp.continuous)
  · intro h
    refine (hp.isCompact_preimage h).of_isClosed_subset (isClosed_eq hc continuous_id) ?_
    exact fun a ha => ⟨mem_range_self _, (he a).symm.trans (congrArg f ha)⟩

end Proper

lemma continuous_twist_conj : Continuous (twist cc : GL n ℂ → GL n ℂ) := by
  have h : Continuous (fun a : GL n ℂ => (twist cc a).val) :=
    continuous_matrix (fun i j => Complex.continuous_conj.comp (Units.continuous_val.matrix_elem i j))
  rw [Units.continuous_iff]
  refine ⟨h,?_⟩
  simp only [← twist_inv]
  exact h.comp continuous_inv

lemma cartan_iff_push (d : QRed G) (hx : HodgeMap G x) (p : CentralProj G H) :
    Cartan G x ↔ Cartan H (p.push x) := by
  let a := x deligneI
  have ha : a ∈ G := hx.mem deligneI
  apply and_congr
  · change a * a ∈ _ ↔ p.proj a * p.proj a ∈ _
    rw [← p.proj_mul ha ha]
    exact ⟨p.center, p.center_reflect d (G.mul_mem ha ha)⟩
  let f := p.hom.comp (Subgroup.inclusion G.commutator_le_self)
  have eq (u) : f u = p.proj u.val :=
    (p.proj_coe (Subgroup.inclusion G.commutator_le_self u)).symm
  let w (u) := a * twist cc u * a⁻¹
  let q (u) := p.proj a * twist cc u * (p.proj a)⁻¹
  have hw {u} (hu : u ∈ ⁅G,G⁆) : w u ∈ ⁅G,G⁆ :=
    (Subgroup.mem_normalizer_iff.mp (Subgroup.normalizer_commutator_ge_left G G ha) _).mp
      (d.der.rational cc (.rat cc) hu)
  let r : ↥⁅G,G⁆ →* ↥⁅G,G⁆ :=
    { toFun := fun u => ⟨w u.val, hw u.property⟩
      map_one' := Subtype.ext (by simp [w])
      map_mul' := fun _ _ => Subtype.ext (by simp [w, twist_mul, mul_assoc]) }
  have hc : Continuous r :=
    ((continuous_const.mul (continuous_twist_conj.comp continuous_subtype_val)).mul continuous_const).subtype_mk _
  have he (u) : f (r u) = q (f u) := by
    rw [eq,eq]
    have hu := G.commutator_le_self u.property
    exact (p.conj_proj ha (d.rational cc (.rat cc) hu)).trans
      (by rw [p.proj_twist d hu])
  have hr : range f = (↑⁅H,H⁆ : Set (GL m ℂ)) := by
    rw [← p.der_image]
    ext b
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨_, u.property, (eq u).symm⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,hu⟩,eq _⟩
  have him : Subtype.val '' {x | r x = x} = {u | u ∈ ⁅G,G⁆ ∧ w u = u} := by
    ext u
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property, congrArg Subtype.val hx⟩
    · rintro ⟨hu,he⟩
      exact ⟨⟨u,hu⟩,Subtype.ext he,rfl⟩
  have := isCompact_fixedPoints_iff f (isProperMap_on_derived d p.regular p.central)
    (finite_ker_on_derived d p.central) r hc q he
  erw [Topology.IsInducing.subtypeVal.isCompact_iff, him, hr] at this
  exact this

lemma cartan_iff_sv2 (d : QRed G) (hz : subgroupCenter G = ⊥) :
    Cartan G x ↔ SV2 G x := by
  unfold Cartan SV2
  rw [hz, commutator_eq_self_of_center_eq_bot d hz]
  rfl

lemma adjoint_group_axioms (d : QRed G)
    (hg : ∀ {m : Type} [Fintype m] [DecidableEq m] {H : Subgroup (GL m ℂ)}
      (p : CentralProj G H) {x : HMap n}, Datum G x → Grades H (p.push x)) :
    ReductiveGroupTheory G where
  adjoint := by
    obtain ⟨m,f,e,H,d',p,hp⟩ := d.adjoint
    exact ⟨m,f,e,H,p,d',hp⟩
  projection p hp _ hx := by
    have dz := subgroupCenter_eq_bot_of_adjoint d p hp
    have dh := p.target d
    have hy := p.hodge d hx
    refine
      { qred := dh
        center := by rw [← subgroupCenter_subgroupOf,dz]; simp
        sv2 := (cartan_iff_push d hx p).trans (cartan_iff_sv2 dh dz)
        sv3 := (noTrivial_iff_push d hx p).trans (noTrivial_iff_sv3 dh dz hy)
        datum := fun D => ⟨dh,hy,hg p D,
          (cartan_iff_push d hx p).mp D.cartan, (noTrivial_iff_push d hx p).mp D.noTrivial⟩
        iso_iff := fun e h q hq => sameAdjoint_iff_isDatumIso d hx e h p hp q hq }
  direct _ h := h.qRed_range_and_ker d
  universal p _ hf hr h := by
    obtain ⟨q,hq,hq',eq⟩ := p.factor_hom d hf hr h
    exact ⟨q,hq,hq',fun a => by rw [extendGL,dite_eq_left (p.range.le ⟨a,rfl⟩)]; exact eq a⟩
  embed f hf hr hi := by
    have hc := hf.zClosed_range_subgroup d.closed
    refine ⟨hc,hr.definedOver_range d.rational,?_⟩
    let : Affine G := d.closed.affine
    let : Affine f.range := hc.affine
    let e := MulEquiv.ofBijective f.rangeRestrict
      ⟨fun _ _ h => hi (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
    have he : Regular e := hf.subtype_mk _
    have eq (a) : (e.symm (f.rangeRestrict a)).val = a.val :=
      congrArg Subtype.val (e.symm_apply_apply a)
    refine ⟨_,he.symm_mulEquiv.subtype_val,?_,eq⟩
    intro σ hσ b hb hb'
    obtain ⟨a,rfl⟩ := hb
    let a' : G := ⟨_,d.rational σ hσ a.property⟩
    change twist σ (e.symm (f.rangeRestrict a)).val = _
    rw [eq, show (⟨_,hb'⟩ : f.range) = f.rangeRestrict a' from
      Subtype.ext (hr σ hσ _ _ _)]
    exact (eq a').symm

theorem all_factors_no_trivial : AllFactorsNontrivial := by
  intro n m _ _ _ _ G x d hx H p hp
  exact (noTrivial_iff_push d hx p).trans
    (noTrivial_iff_all_directFactors (p.target d) (subgroupCenter_eq_bot_of_adjoint d p hp) (p.hodge d hx))

theorem analytic_retraction : LocalAnalyticRetraction := by
  intro g D x hx
  obtain ⟨_,⟨p⟩⟩ := loc_param ⟨_,hx⟩
  exact (p.charted (fun _ h => h.1)).retract hx.1 hx

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura
