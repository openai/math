module

public import OAI.NumberTheory.Transcendence.Groups.Structure.Levi

/-!
# Conjugacy of maximal tori; centralizers

The generic centralizer of a torus is the centralizer of a generic
element of the torus. Conjugation of that centralizer sweeps out an
open set. Comparing two such opens yields conjugacy. Using the same
trick on a prescribed component of a centralizer, we prove that in a
connected group all centralizers of tori are connected. We deduce that
every semisimple element lies in a maximal torus.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieTheory.assemblyStep

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {G S T : Subgroup (GL n ℂ)}

lemma ZIrreducible.nonempty_inter' {X : Type} [Preaffine X]
    (h : ZIrreducible (univ : Set X)) {u v : Set X}
    (hu : ZOpen u) (hne : u.Nonempty) (hv : ZOpen v) (hne' : v.Nonempty) :
    (u ∩ v).Nonempty := by
  simpa using h.nonempty_inter hu hv (by simpa using hne) (by simpa using hne')

lemma ZIrreducible.exists_simultaneous {X ι : Type} [Preaffine X]
    (h : ZIrreducible (univ : Set X)) {s : Set ι} (hs : s.Finite)
    {P : X → ι → Prop} (ho : ∀ i ∈ s, ZOpen {x | P x i}) (hP : ∀ i ∈ s, ∃ x, P x i)
    {u : Set X} (hu : ZOpen u) (hne : u.Nonempty) :
    ∃ x ∈ u, ∀ i ∈ s, P x i := by
  induction s, hs using Finite.induction_on generalizing u with
  | empty => simpa [Set.Nonempty] using hne
  | @insert a s _ _ ih =>
    simp only [forall_mem_insert] at ho hP ⊢
    obtain ⟨x,⟨hxu,hxa⟩,hxs⟩ := ih ho.2 hP.2 (hu.inter ho.1)
      (h.nonempty_inter' hu hne ho.1 hP.1)
    exact ⟨x,hxu,hxa,hxs⟩

lemma IsTorus.avoid {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ht : IsTorus T) {ρ : Representation ℂ T V} (hr : CoeffRegular ρ)
    (L : Module.End ℂ V) (hc : ∀ t v, L (ρ t v) = ρ t (L v))
    {u : Set T} (hu : ZOpen u) (hne : u.Nonempty) :
    ∃ t ∈ u, ∀ v, L v = ρ t v → ∀ t', ρ t' v = v := by
  let sf := finite_charWeight ρ
  have hf := (sf.sdiff (t := {1})).prod L.finite_hasEigenvalue
  have hir := ht.connected.univ_subgroup.zIrreducible_univ
  let P (t : T) (i : (T →* ℂˣ) × ℂ) := (i.1 t : ℂ) ≠ i.2
  obtain ⟨t,hm,h⟩ := hir.exists_simultaneous hf (P := P)
    (fun i hi => ((hr.regular_weight hi.1.1).units_val.zClosed_eq regular_const).compl)
    (by
      intro i hi
      unfold P
      by_contra! h
      apply hi.1.2
      exact mem_singleton_iff.mpr (MonoidHom.ext fun t => Units.ext ((h t).trans
        (by simpa using (h 1).symm))))
    hu hne
  refine ⟨t,hm,?_⟩
  intro v hv t'
  have hs := ht.diagonalizable.split hr
  have e := hs.sum_proj sf.toFinset id Function.injective_id.injOn
    (by simpa only [image_id, Finite.coe_toFinset, mem_ofPred_eq] using (fun _ => id)) v
  rw [← e, map_sum]
  refine Finset.sum_congr rfl ?_
  intro χ hχ
  change ρ t' (weightProj ρ χ v) = _
  by_cases hz : weightProj ρ χ v = 0
  · simp [hz]
  have hw := mem_charWeight.mp (hs.proj_mem χ v)
  have he : L.HasEigenvector (χ t : ℂ) (weightProj ρ χ v) := by
    apply Module.End.hasEigenvector_iff.mpr
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hz⟩
    rw [map_weightProj L hc, hv, ← map_weightProj (ρ t) _ χ, hw]
    intro g w
    exact DFunLike.congr_fun ((ht.diagonalizable.commute t g).map ρ).eq w
  by_cases e : χ = 1
  · rw [hw]
    simp [e]
  exact False.elim (h (χ,χ t)
    ⟨⟨sf.mem_toFinset.mp hχ, e⟩, Module.End.hasEigenvalue_of_hasEigenvector he⟩ rfl)

def generalTest (T : Subgroup (GL n ℂ)) (z : GL n ℂ) : Prop :=
  ∀ x, z.val * x * (z⁻¹).val = x → ∀ t, ambientAd T t x = x

lemma generalTest.centralizes {z g : GL n ℂ} (h : generalTest T z) (hc : Commute z g) :
    g ∈ Subgroup.centralizer (T : Set (GL n ℂ)) := by
  have e : z * g * z⁻¹ = g := by rw [hc.eq, mul_inv_cancel_right]
  intro t ht
  have e' : t * g * t⁻¹ = g := Units.ext (by
    simpa only [Units.val_mul, ambientAd_apply] using h g.val
      (by simpa using congrArg Units.val e) ⟨t,ht⟩)
  exact (mul_inv_eq_iff_eq_mul).mp e'

def adjGL : Representation ℂ (GL n ℂ) (Matrix n n ℂ) :=
  (ambientAd ⊤).comp ((MonoidHom.id _).codRestrict _ fun _ => Subgroup.mem_top _)

lemma IsTorus.exists_general (ht : IsTorus T) {z : GL n ℂ}
    (hz : z ∈ Subgroup.centralizer (T : Set (GL n ℂ)))
    {u : Set T} (hu : ZOpen u) (hne : u.Nonempty) :
    ∃ t ∈ u, generalTest T (z * t.val) := by
  obtain ⟨t,hmt,h⟩ := ht.avoid (coeffRegular_ambientAd T) (adjGL z⁻¹)
    (fun t v => DFunLike.congr_fun (((Commute.symm (hz t.val t.property)).inv_left.map adjGL).eq) v)
    hu hne
  refine ⟨t,hmt, fun x hx => h x ?_⟩
  change (adjGL (z * t.val)) x = x at hx
  nth_rw 1 [← hx]
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_left]
  rfl

lemma isSS_mul {x y : GL n ℂ} (hx : IsSS x.val) (hy : IsSS y.val)
    (hc : Commute x y) : IsSS (x * y).val := by
  have h := diagonalizable_zSubgroupClosure (s := {x,y}) (by simp [hx,hy])
    (by simp [Commute.refl, hc, hc.symm])
  exact h.isSS (mul_mem (subset_zSubgroupClosure _ (by simp))
    (subset_zSubgroupClosure _ (by simp)))

/-- A subset whose conjugates collectively contain a nonempty open set. -/
def Sweeping (G : Subgroup (GL n ℂ)) (s : Set (GL n ℂ)) : Prop :=
  ∃ u : Set G, ZOpen u ∧ u.Nonempty ∧ ∀ y ∈ u, ∃ g ∈ G, ∃ z ∈ s, g * z * g⁻¹ = y.val

lemma IsTorus.le_fixedCentralizer (ht : IsTorus T) (hle : T ≤ G) : T ≤ fixedCentralizer G T :=
  fun _ hx => ⟨hle hx, fun _ hy => ht.commute hy hx⟩

lemma IsTorus.sweeping_component (ht : IsTorus T) (hG : ZClosed (G : Set (GL n ℂ)))
    (hle : T ≤ G) {x} (hx : x ∈ fixedCentralizer G T) :
    Sweeping G {y | y ∈ fixedCentralizer G T ∧
      x⁻¹ * y ∈ zIdentityComponent (fixedCentralizer G T)} := by
  let C := fixedCentralizer G T
  have hC := closed_fixedCentralizer hG T
  have hs := hC.ssPart_mem hx
  obtain ⟨t,-,hgen⟩ := ht.exists_general hs.2 zOpen_univ univ_nonempty
  let z : C := ⟨_, C.mul_mem hs (ht.le_fixedCentralizer hle t.property)⟩
  have hz : IsSS z.val.val := isSS_mul (isSS_ssPart x) (ht.diagonalizable.isSS t.property)
    (Commute.symm (hs.2 _ t.property))
  have ho := (zOpen_zIdentityComponent C).preimage
    ((regular_const (y := (⟨x,hx⟩ : C)⁻¹)).mul regular_id')
  have hm : x⁻¹ * z.val ∈ zIdentityComponent C := by
    have e : x⁻¹ * ssPart x = (uPart x)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [mul_assoc, ssPart_mul_uPart, inv_mul_cancel])
    change x⁻¹ * (ssPart x * t.val) ∈ _
    rw [← mul_assoc, e]
    exact mul_mem (inv_mem (hC.unip_mem_component (hC.uPart_mem hx) (isUnip_uPart _)))
      (ht.connected.le_zIdentityComponent (ht.le_fixedCentralizer hle) t.property)
  obtain ⟨u,hu,hne,h⟩ := exists_zOpen_conj hG hC inf_le_left z hz
    (fun a ha he => (mem_lieOf_fixedCentralizer hG).mpr ⟨ha,hgen a he⟩) ho hm
  refine ⟨u,hu,⟨_,hne⟩,fun y hy => ?_⟩
  obtain ⟨g,hg,t,ht,e⟩ := h y hy
  exact ⟨g,hg,t.val,⟨t.property,ht⟩,e⟩

lemma Sweeping.compare {s : Set (GL n ℂ)} (hs : Sweeping G s)
    (hG : ZClosed (G : Set (GL n ℂ))) (hc : ZConnected (G : Set (GL n ℂ)))
    (ht : IsTorus T) (hle : T ≤ G) :
    ∃ g ∈ G, ∃ y ∈ s, (MulAut.conj g y ∈ zIdentityComponent (fixedCentralizer G T)) ∧
      generalTest T (MulAut.conj g y) := by
  obtain ⟨u,hu,hu',hs⟩ := hs
  obtain ⟨v,hv,hv',hw⟩ := ht.sweeping_component hG hle (one_mem _)
  obtain ⟨a,hau,hav⟩ := hc.univ_subgroup.zIrreducible_univ.nonempty_inter' hu hu' hv hv'
  obtain ⟨g,hg,z,⟨hz,hz'⟩,e⟩ := hw a hav
  rw [inv_one, one_mul] at hz'
  let f (t : T) := (⟨g,hg⟩ : G) * (⟨z,hz.1⟩ * Subgroup.inclusion hle t) * ⟨g,hg⟩⁻¹
  have hf : Regular f :=
    (regular_const.mul (regular_const.mul (regular_subgroup_inclusion hle))).mul regular_const
  have e1 : f 1 = a := Subtype.ext (by simpa [f] using e)
  obtain ⟨t,hm,ht'⟩ := ht.exists_general hz.2 (hu.preimage hf) ⟨1, mem_preimage.mpr (e1.symm ▸ hau)⟩
  obtain ⟨g',hg',y,hy,e'⟩ := hs _ hm
  have e'' : MulAut.conj (g⁻¹ * g') y = z * t.val := by
    change MulAut.conj g' y = MulAut.conj g (z * t.val) at e'
    rw [map_mul, MulAut.mul_apply, e', map_inv]
    exact (MulAut.conj g).symm_apply_apply _
  refine ⟨_,G.mul_mem (G.inv_mem hg) hg',y,hy,?_⟩
  rw [e'']
  exact ⟨mul_mem hz' (ht.connected.le_zIdentityComponent
    (ht.le_fixedCentralizer hle) t.property), ht'⟩

lemma IsTorus.map' (ht : IsTorus T) (f : GL n ℂ →* GL m ℂ) (hf : Regular f) :
    IsTorus (T.map f) := by
  simpa [MonoidHom.range_comp] using ht.range (f.comp T.subtype) (hf.comp regular_id'.subtype_val)

namespace IsMaxTorus

lemma component (ht : IsMaxTorus G T) : IsMaxTorus (zIdentityComponent G) T :=
  ⟨ht.toIsTorus, ht.connected.le_zIdentityComponent ht.le,
    fun S hs h h' => ht.maximal S hs h (h'.trans (zIdentityComponent_le G))⟩

lemma contains (ht : IsMaxTorus G T) (hs : IsTorus S)
    (hle : S ≤ fixedCentralizer G T) : S ≤ T := by
  have e := ht.maximal _ (ht.toIsTorus.sup (fun t ht s hs => (hle hs).2 t ht) hs)
    le_sup_left (sup_le ht.le (hle.trans inf_le_left))
  exact le_sup_right.trans e.le

lemma compare (ht : IsMaxTorus G T) (hG : ZClosed (G : Set (GL n ℂ)))
    (hc : ZConnected (G : Set (GL n ℂ))) (hs : IsTorus S) (hle : S ≤ G)
    {x} (hx : x ∈ fixedCentralizer G S) :
    (∃ g ∈ G, S.map (MulAut.conj g).toMonoidHom ≤ T) ∧
    x ∈ zIdentityComponent (fixedCentralizer G S) := by
  obtain ⟨g,hg,y,⟨hy,hy'⟩,hgy,hw⟩ :=
    (hs.sweeping_component hG hle hx).compare hG hc ht.toIsTorus ht.le
  let e := MulAut.conj g
  have he : Regular e.toMonoidHom := regular_const.mulAut_conj regular_id'
  have hle' : S.map e.toMonoidHom ≤ T := by
    apply ht.contains (hs.map' _ he)
    rintro _ ⟨s,hs',rfl⟩
    exact ⟨G.mul_mem (mul_mem hg (hle hs')) (inv_mem hg),
      hw.centralizes ((Commute.symm (hy.2 s hs')).map e)⟩
  refine ⟨⟨g,hg,hle'⟩, ?_⟩
  have hp : Regular e.symm.toMonoidHom :=
    (regular_const.mul regular_id').mul regular_const
  have hh : (fixedCentralizer G T).map e.symm.toMonoidHom ≤ fixedCentralizer G S := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨?_,fun s hs => ?_⟩
    · exact G.mul_mem (mul_mem (inv_mem hg) hz.1) hg
    · apply e.injective
      change e (s * e.symm z) = e (e.symm z * s)
      rw [map_mul, map_mul, e.apply_symm_apply]
      exact hz.2 _ (hle' ⟨s,hs,rfl⟩)
  have hm := zIdentityComponent_mono hh
    (hp.map_zIdentityComponent_le _ ⟨_,hgy,e.symm_apply_apply y⟩)
  simpa using mul_mem hm (inv_mem hy')

lemma conjugate (ht : IsMaxTorus G T) (hG : ZClosed (G : Set (GL n ℂ)))
    (hs : IsMaxTorus G S) : ∃ g ∈ G, S.map (MulAut.conj g).toMonoidHom = T := by
  obtain ⟨g,hg,h⟩ := (ht.component.compare hG.zIdentityComponent
    (zConnected_zIdentityComponent _) hs.toIsTorus hs.component.le (one_mem _)).1
  have hg := zIdentityComponent_le _ hg
  refine ⟨g,hg,le_antisymm h ?_⟩
  let e := MulAut.conj g
  have hp : Regular e.symm.toMonoidHom := (regular_const.mul regular_id').mul regular_const
  have he : T.map e.symm.toMonoidHom = S := by
    apply hs.maximal _ (ht.toIsTorus.map' _ hp)
    · intro s hs
      exact ⟨_, h ⟨s,hs,rfl⟩, e.symm_apply_apply s⟩
    · rintro _ ⟨t,ht',rfl⟩
      exact mul_mem (mul_mem (inv_mem hg) (ht.le ht')) hg
  exact fun t ht => ⟨_, he.le ⟨t,ht,rfl⟩, e.apply_symm_apply t⟩

end IsMaxTorus

lemma IsTorus.connected_centralizer (ht : IsTorus T) (hG : ZClosed (G : Set (GL n ℂ)))
    (hc : ZConnected (G : Set (GL n ℂ))) (hle : T ≤ G) :
    ZConnected (fixedCentralizer G T : Set (GL n ℂ)) := by
  obtain ⟨S,hs⟩ := Groups.exists_isMaxTorus G
  exact zConnected_iff_le_zIdentityComponent.mpr fun _ hx =>
    (hs.compare hG hc ht hle hx).2

namespace IsMaxTorus

variable (ht : IsMaxTorus G T) (hG : ZClosed (G : Set (GL n ℂ)))
    (hc : ZConnected (G : Set (GL n ℂ)))
include ht

lemma le_centralizer : T ≤ fixedCentralizer G T :=
  ht.toIsTorus.le_fixedCentralizer ht.le

lemma toralSpan_centralizer :
    toralSpan (fixedCentralizer G T) = (lieOf T).toSubmodule := by
  refine le_antisymm (toralSpan_le.mpr fun f hf hm => ?_)
    (ht.toIsTorus.le_toralSpan ht.le_centralizer)
  have h := ht.contains (.range_cochar f hf) (by rintro _ ⟨t,rfl⟩; exact hm t)
  exact cocharDeriv_mem f hf fun t => h ⟨t,rfl⟩

include hG

lemma lie_centralizer (hr : Reductive G) : lieOf (fixedCentralizer G T) = lieOf T := by
  have hC := closed_fixedCentralizer hG T
  have h := reductive_fixedCentralizer hG hr ht.toIsTorus.reductive
    (ht.le.trans Subgroup.le_normalizer)
  ext x
  change x ∈ (lieOf _).toSubmodule ↔ x ∈ (lieOf _).toSubmodule
  rw [Radical.lie_span hC ((reductive_iff_radical_bot hC).mp h), ht.toralSpan_centralizer]

include hc

lemma self_centralizing (hr : Reductive G) : fixedCentralizer G T = T :=
  le_antisymm (((closed_fixedCentralizer hG _).lieAPI.le_iff_lieOf_le
    (ht.toIsTorus.connected_centralizer hG hc ht.le) ht.closed).mpr
    (ht.lie_centralizer hG hr).le) ht.le_centralizer

lemma sup_centralizer :
    T ⊔ unipotentRadical (fixedCentralizer G T) = fixedCentralizer G T := by
  have hC := closed_fixedCentralizer hG T
  refine le_antisymm (sup_le ht.le_centralizer (unipotentRadical_le _)) ?_
  apply (hC.lieAPI.le_iff_lieOf_le (ht.toIsTorus.connected_centralizer hG hc ht.le)
    (ht.closed.sup_of_le_normalizer (Radical.closed hC)
      (ht.le_centralizer.trans (Radical.normal hC)))).mpr
  change (lieOf _).toSubmodule ≤ (lieOf _).toSubmodule
  rw [← Radical.sup_radical hC, ht.toralSpan_centralizer]
  exact sup_le (lieOf_mono le_sup_left) (lieOf_mono le_sup_right)

lemma ssPart_mem {x} (hx : x ∈ fixedCentralizer G T) : ssPart x ∈ T := by
  have hC := closed_fixedCentralizer hG T
  obtain ⟨t,ht',u,hu,e⟩ := (mem_sup_of_le_normalizer
    (ht.le_centralizer.trans (Radical.normal hC))).mp ((ht.sup_centralizer hG hc).ge hx)
  rw [(jordan_unique (ht.diagonalizable.isSS ht') (Radical.unipotent hC hu)
    ((unipotentRadical_le _ hu).2 t ht') e).1]
  exact ht'

lemma torsion_mem {z} (hz : z ∈ subgroupCenter G) (hf : IsOfFinOrder z) : z ∈ T := by
  have hs : IsSS z.val := IsSS.of_pow (m := orderOf z)
    (by exact_mod_cast hf.orderOf_pos.ne') (by rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]; rfl)
  rw [← hs.ssPart_eq]
  exact ht.ssPart_mem hG hc ⟨hz.1, fun _ h => hz.2 _ (ht.le h)⟩

lemma conjugate_ss {x} (hx : x ∈ G) (hs : IsSS x.val) : ∃ g ∈ G, g * x * g⁻¹ ∈ T := by
  let C := G ⊓ Subgroup.centralizer ({x} : Set (GL n ℂ))
  let z : C := ⟨x, hx, by rintro _ rfl; rfl⟩
  have h : Sweeping G (C : Set (GL n ℂ)) := by
    obtain ⟨u,hu,hne,h⟩ := exists_zOpen_conj hG (hG.inf (zClosed_centralizer _)) inf_le_left
      z hs (by
        intro a ha he
        rw [hG.lieAPI.lieOf_inf (zClosed_centralizer _), LieSubalgebra.mem_inf,
          mem_lieOf_centralizer]
        exact ⟨ha, by rintro _ rfl; exact he⟩) zOpen_univ (mem_univ _)
    refine ⟨u,hu,⟨_,hne⟩,fun y hy => ?_⟩
    obtain ⟨g,hg,t,-,e⟩ := h y hy
    exact ⟨g,hg,t.val,t.property,e⟩
  obtain ⟨g,hg,y,hy,-,h⟩ := h.compare hG hc ht.toIsTorus ht.le
  have hw : MulAut.conj g x ∈ fixedCentralizer G T :=
    ⟨G.mul_mem (mul_mem hg hx) (inv_mem hg),
      h.centralizes ((Commute.symm (hy.2 x rfl)).map _)⟩
  have hs' : IsSS (MulAut.conj g x).val := hs.conj g
  exact ⟨g,hg,show MulAut.conj g x ∈ T from hs'.ssPart_eq ▸ ht.ssPart_mem hG hc hw⟩

end IsMaxTorus

variable {H U : Subgroup (GL m ℂ)}

lemma IsTorus.image (ht : IsTorus T) (hle : T ≤ G) (f : G →* GL m ℂ) (hf : Regular f) :
    IsTorus (relMap f T) := by
  rw [← range_comp_inclusion f hle]
  exact ht.range _ (hf.comp (regular_subgroup_inclusion hle))

namespace IsMaxTorus

variable (hH : ZClosed (H : Set (GL m ℂ))) (f : H →* GL n ℂ) (hf : Regular f)
include hH hf

lemma image_eq (ht : IsTorus T) (hle : T ≤ f.range) (hu : IsMaxTorus (relComap f T) U) :
    relMap f U = T := by
  have hl := relComap_le f T
  have hc := hf.relComap_closed hH ht.closed
  refine le_antisymm ((relMap_le_iff f (hu.le.trans hl)).mpr hu.le) ?_
  intro t hmt
  have e := hf.relMap_component hl hc
  rw [relMap_relComap_eq f hle, ht.connected.zIdentityComponent_eq] at e
  obtain ⟨x,hx,rfl⟩ := (mem_relMap f).mp (e.ge hmt)
  let s : H := ⟨_,hH.ssPart_mem x.property⟩
  have es : f s = f x :=
    (hH.theory.map_ssPart f hf x).trans (ht.diagonalizable.isSS hmt).ssPart_eq
  obtain ⟨y,hy,h⟩ := hu.component.conjugate_ss hc.zIdentityComponent
    (zConnected_zIdentityComponent _) (hc.zIdentityComponent.ssPart_mem hx) (isSS_ssPart _)
  let g : H := ⟨y,hl (zIdentityComponent_le _ hy)⟩
  refine (mem_relMap f).mpr ⟨g * s * g⁻¹,h,?_⟩
  have hg : f g ∈ T := e.le ((mem_relMap f).mpr ⟨g,hy,rfl⟩)
  rw [map_mul, map_mul, es, map_inv, (ht.commute hg hmt).eq, mul_inv_cancel_right]

lemma image (hu : IsMaxTorus H U) : IsMaxTorus f.range (relMap f U) := by
  refine ⟨hu.toIsTorus.image hu.le f hf, relMap_le_range f U, fun T ht hl hl' => ?_⟩
  exact (image_eq hH f hf ht hl'
    ⟨hu.toIsTorus, (relMap_le_iff f hu.le).mp hl, fun S hs h h' =>
      hu.maximal S hs h (h'.trans (relComap_le f T))⟩).symm

lemma exists_image (ht : IsMaxTorus f.range T) :
    ∃ U, IsMaxTorus H U ∧ relMap f U = T := by
  obtain ⟨U,hu⟩ := exists_isMaxTorus (relComap f T)
  have he := image_eq hH f hf ht.toIsTorus ht.le hu
  refine ⟨U,⟨hu.toIsTorus, hu.le.trans (relComap_le f T), fun S hs hl hl' => ?_⟩,he⟩
  have e := ht.maximal _ (hs.image hl' f hf) (he.ge.trans (relMap_mono f hl)) (relMap_le_range f S)
  exact hu.maximal S hs hl ((relMap_le_iff f hl').mp e.le)

end IsMaxTorus

section
variable {X : Type} [Preaffine X] [ZSeparated X]

lemma ZConnected.subsingleton_finite {s : Set X} (hs : ZConnected s) (hf : s.Finite) :
    s.Subsingleton := by
  let := zariski X
  exact hs.isConnected.isPreconnected.isDiscrete_iff_subsingleton.mp hf.isDiscrete

lemma finite_normal_center [Group X] [RegularMul X] [RegularInv X]
    (hc : ZConnected (univ : Set X)) (N : Subgroup X) [hn : N.Normal] (hf : Finite N) :
    N ≤ Subgroup.center X := by
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro g
  have h := hc.image (regular_id'.mulAut_conj (regular_const (y := x)))
  have hf' : (N : Set X).Finite := hf
  have he : MulAut.conj g x = MulAut.conj 1 x :=
    h.subsingleton_finite (hf'.subset (by rintro _ ⟨a,-,rfl⟩; exact hn.conj_mem _ hx a))
      ⟨g,mem_univ _,rfl⟩ ⟨1,mem_univ _,rfl⟩
  exact mul_inv_eq_iff_eq_mul.mp (by simpa using he)

end

lemma IsMaxTorus.contains_finite (ht : IsMaxTorus G T) (hG : ZClosed (G : Set (GL n ℂ)))
    (hc : ZConnected (G : Set (GL n ℂ))) (N : Subgroup G) [N.Normal] (hf : Finite N)
    {x : G} (hx : x ∈ N) : x.val ∈ T := by
  have hm : x.val ∈ subgroupCenter G := by
    rw [← map_subtype_center]
    exact ⟨x,finite_normal_center hc.univ_subgroup N hf hx, rfl⟩
  exact ht.torsion_mem hG hc hm
    ((G.subtype.comp N.subtype).isOfFinOrder (isOfFinOrder_of_finite (⟨x,hx⟩ : N)))

lemma IsMaxTorus.preimage (ht : IsMaxTorus G T) (hH : ZClosed (H : Set (GL m ℂ)))
    (hc : ZConnected (H : Set (GL m ℂ))) (p : H →* G) (hp : Regular p)
    (hs : Function.Surjective p) (hf : Finite p.ker) :
    IsMaxTorus H (relComap (G.subtype.comp p) T) := by
  let f := G.subtype.comp p
  have e : f.range = G := by
    simp [f, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr hs, ← MonoidHom.range_eq_map]
  obtain ⟨U,hu,rfl⟩ := exists_image hH f hp.subtype_val (e.symm ▸ ht)
  suffices he : relComap f (relMap f U) = U from he.symm ▸ hu
  refine le_antisymm ?_ ((relMap_le_iff f hu.le).mp le_rfl)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,h⟩ := (mem_relMap f).mp hx
  have hm : x * y⁻¹ ∈ p.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, show p y = p x from Subtype.ext h, mul_inv_cancel]
  simpa using mul_mem (hu.contains_finite hH hc _ hf hm) hy

theorem TorusTheory.assemblyStep : TorusTheory where
  split h := h.split
  basis h := h.basis
  through h := h.through
  conjugate hG hs ht := ht.conjugate hG hs
  torsion_mem hG hc ht := ht.torsion_mem hG hc
  centralizer hG hr ht _ hx h := (ht.lie_centralizer hG hr).le
    ((mem_lieOf_fixedCentralizer hG).mpr ⟨hx,fun t => h t t.property⟩)
  sl2 ht := ht.sl2
  preimage hH hc p hp hs hf ht := ht.preimage hH hc p hp hs hf
  crossing hH hc p hp hs hf ht :=
    ht.toIsTorus.crossing ht.le p hp hs hf (ht.preimage hH hc p hp hs hf).toIsTorus

end OAI.NumberTheory.Transcendence.Groups
