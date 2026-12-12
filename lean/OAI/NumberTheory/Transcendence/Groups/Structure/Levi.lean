module

public import OAI.NumberTheory.Transcendence.Groups.Structure.Reductive
import OAI.NumberTheory.Transcendence.Groups.RSys.Rational

/-!
# Levi decomposition

Given a linear algebraic group `G` in characteristic zero, we construct
a Levi subgroup over the same field, and prove geometric conjugacy.

Here is the key induction step. In a faithful representation, let
`U ≤ W` be the first two steps of the invariants filtration under the
unipotent radical `N`. Then `G` acts on the affine space of retractions
of `W` onto `U`; and `N` acts by translations, nontrivially if `N` is nontrivial.
Modulo these translations there is a fixed point by complete reducibility.
Cut down the group by stabilizing a suitable lift of such a fixed point:
there is no loss on the reductive quotient, and one can arrange a rational
cut as this only involves solving linear equations.

We also prove some further results on unipotent groups (Lie algebras of
subgroups and abelianization), and complete the assembly of
`StructureTheory` and `LieTheory`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TangentTheory.assemblyStep

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {K : Type} [Field K] [Algebra K ℂ] {G : Subgroup (GL n ℂ)}

lemma nilExp_mulVec_of_two {x : Matrix n n ℂ} (hx : IsNilpotent x)
    {v} (h : x *ᵥ (x *ᵥ v) = 0) : (nilExp x).val *ᵥ v = v + x *ᵥ v := by
  rw [nilExp_val hx]
  obtain ⟨k,hk⟩ := hx
  have h' : x ^ (k + 1 + 1) = 0 := by rw [pow_succ, pow_succ, hk, zero_mul, zero_mul]
  rw [IsNilpotent.exp_eq_sum h', sum_mulVec, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_eq_zero]
  · simp [add_comm]
  · intro i _
    rw [smul_mulVec, pow_succ, pow_succ, ← mulVec_mulVec, ← mulVec_mulVec, h,
      mulVec_zero, smul_zero]

/-! ## A rational point lemma -/

omit [DecidableEq n] [DecidableEq m] in
/-- A nonempty affine subspace of matrices defined over `K` has a matrix over `K`.
Minimizing support forces a point fixed by field automorphisms. -/
lemma DefinedOver.exists_affine_matrix
    {s : AffineSubspace ℂ (Matrix n m ℂ)}
    (hs : DefinedOver K (s : Set (Matrix n m ℂ)))
    (hne : (s : Set (Matrix n m ℂ)).Nonempty) :
    ∃ x ∈ s, IsRationalPoint K x := by
  let supp (x : Matrix n m ℂ) : Set (n × m) := {ij | x ij.1 ij.2 ≠ 0}
  obtain ⟨x,hx,hmin⟩ := (InvImage.wf supp wellFounded_lt).has_min _ hne
  refine ⟨x,hx,fun σ hσ => ?_⟩
  let y := twist σ x
  have hy {i j} (h : x i j = 0) : y i j = 0 := show σ _ = 0 by rw [h, map_zero]
  ext i j
  by_contra he
  let c := -(x i j) / (y i j - x i j)
  let z := c • (y - x) + x
  have hz : z ∈ s := s.smul_vsub_vadd_mem c (hs σ hσ hx) hx hx
  apply hmin z hz
  show supp z < supp x
  constructor
  · rintro ⟨a,b⟩ (hab : z _ _ ≠ 0) (hz : x _ _ = 0)
    exact hab (by simp [z, hy hz, hz])
  · intro h
    have hij : x i j ≠ 0 := fun e => he ((hy e).trans e.symm)
    have hij' : z i j ≠ 0 := @h (i,j) hij
    exact hij' (by
      change c * (y i j - x i j) + x i j = 0
      dsimp only [c]
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr he), neg_add_cancel])

section

variable (P : Submodule ℂ (n → ℂ))

def matProj : AffineSubspace ℂ (Matrix n n ℂ) :=
  (projAffine P).comap toLin'.toLinearMap.toAffineMap

lemma matProj_nonempty : (matProj P : Set (Matrix n n ℂ)).Nonempty := by
  obtain ⟨p,hp⟩ := projAffine_nonempty P
  obtain ⟨x,rfl⟩ := toLin'.surjective p
  exact ⟨x,hp⟩

lemma mem_matProj {x} : x ∈ matProj P ↔
    (∀ v, x *ᵥ v ∈ P) ∧ ∀ v ∈ P, x *ᵥ v = v := by
  change LinearMap.IsProj P (toLin' x) ↔ _
  exact ⟨fun h => ⟨h.map_mem, h.map_id⟩, fun h => ⟨h.1,h.2⟩⟩

variable {P}

lemma RepStable.mapsTo_matProj (hp : RepStable (tautRep G) P) (g : G) :
    MapsTo (ambientAd G g) (matProj P) (matProj P) := by
  intro x hx
  change toLin' _ ∈ projAffine P
  have he : toLin' (ambientAd G g x) =
      (tautRep G).linHom (tautRep G) g (toLin' x) := by
    refine LinearMap.ext fun v => ?_
    rw [ambientAd_apply, toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec]
    rfl
  rw [he]
  exact hp.mapsTo_projAffine g hx

lemma DefinedOver.matProj (hp : DefinedOver K (P : Set (n → ℂ))) :
    DefinedOver K (matProj P : Set (Matrix n n ℂ)) := by
  intro σ hs x hx
  obtain ⟨hm, hf⟩ := (mem_matProj P).mp hx
  apply (mem_matProj P).mpr
  have he (v) : twist σ x *ᵥ v = twist σ (x *ᵥ twist σ.symm v) := by
    rw [twist_matrix_mulVec, twist_twist_symm]
  constructor
  · intro v
    rw [he]
    exact hp σ hs (hm _)
  · intro v hv
    rw [he, hf _ (hp _ hs.symm hv), twist_twist_symm]

def matKills (P : Submodule ℂ (n → ℂ)) : Submodule ℂ (Matrix n n ℂ) where
  carrier := {x | ∀ v ∈ P, x *ᵥ v = 0}
  zero_mem' _ _ := zero_mulVec _
  add_mem' {x y} hx hy v hv := by rw [add_mulVec, hx v hv, hy v hv, add_zero]
  smul_mem' c _ hx v hv := by rw [smul_mulVec, hx v hv, smul_zero]

omit [DecidableEq n] in
lemma mem_matKills {x} : x ∈ matKills P ↔ ∀ v ∈ P, x *ᵥ v = 0 := Iff.rfl

lemma RepStable.matKills (hp : RepStable (tautRep G) P) :
    RepStable (ambientAd G) (matKills P) := by
  intro g x hx v hv
  rw [ambientAd_apply, ← mulVec_mulVec, ← mulVec_mulVec, mem_matKills.mp hx _
    (show (g.val⁻¹).val *ᵥ v ∈ P from hp g⁻¹ hv), mulVec_zero]

omit [DecidableEq n] in
lemma DefinedOver.matKills (hp : DefinedOver K (P : Set (n → ℂ))) :
    DefinedOver K (matKills P : Set (Matrix n n ℂ)) := by
  intro σ hs x hx v hv
  rw [← twist_twist_symm σ v, ← twist_matrix_mulVec,
    mem_matKills.mp hx _ (hp _ hs.symm hv), twist_zero]

end

lemma twist_ambientAd (σ : GalC) (x : Matrix n n ℂ)
    {g h : G} (he : twist σ g.val = h.val) :
    twist σ (ambientAd G g x) = ambientAd G h (twist σ x) := by
  rw [ambientAd_apply, ambientAd_apply, twist_mul, twist_mul, ← he, ← twist_inv]
  rfl

lemma DefinedOver.fixedMod_ambientAd (h : DefinedOver K (G : Set (GL n ℂ)))
    {P : Submodule ℂ (Matrix n n ℂ)} (hp : DefinedOver K (P : Set (Matrix n n ℂ))) :
    DefinedOver K (fixedMod (ambientAd G) P : Set (Matrix n n ℂ)) := by
  intro σ hs v hv
  apply (mem_fixedMod _ _).mpr
  intro g
  let f : G := ⟨_, h _ hs.symm g.prop⟩
  have he : twist σ f.val = g.val := twist_twist_symm _ _
  rw [← twist_ambientAd σ _ he, ← twist_sub]
  exact hp σ hs ((mem_fixedMod _ _).mp hv f)

namespace LeviCut

variable (G : Subgroup (GL n ℂ))

def U := fixedMod (tautRep (unipotentRadical G)) ⊥
def W := fixedMod (tautRep (unipotentRadical G)) (U G)

def B := matKills (W G)
def translations := (lieOf (unipotentRadical G)).toSubmodule ⊔ B G

def base : AffineSubspace ℂ (Matrix n n ℂ) :=
  matProj (U G) ⊓ (fixedMod (ambientAd G) (translations G)).toAffineSubspace

variable {G} (hG : ZClosed (G : Set (GL n ℂ)))
include hG

lemma stable_U : RepStable (tautRep G) (U G) :=
  repStable_fixedMod (unipotentRadical_le G) (Radical.normal hG) (repStable_bot _)

lemma stable_W : RepStable (tautRep G) (W G) :=
  repStable_fixedMod (unipotentRadical_le G) (Radical.normal hG) (stable_U hG)

lemma stable_translations : RepStable (ambientAd G) (translations G) :=
  (repStable_lieOf_of_normalizer (Radical.normal hG)).sup (stable_W hG).matKills

lemma rational_U (h : DefinedOver K (G : Set (GL n ℂ))) :
    DefinedOver K (U G : Set (n → ℂ)) :=
  (Radical.definedOver hG h).taut_fixedMod definedOver_sub_bot

lemma rational_B (h : DefinedOver K (G : Set (GL n ℂ))) :
    DefinedOver K (B G : Set (Matrix n n ℂ)) :=
  ((Radical.definedOver hG h).taut_fixedMod (rational_U hG h)).matKills

lemma rational_base (h : DefinedOver K (G : Set (GL n ℂ))) :
    DefinedOver K (base G : Set (Matrix n n ℂ)) := by
  have ht : DefinedOver K (translations G : Set (Matrix n n ℂ)) :=
    DefinedOver.sub_sup (S := (lieOf (unipotentRadical G)).toSubmodule)
      (Radical.definedOver hG h).lieOf (rational_B hG h)
  exact (rational_U hG h).matProj.inter (h.fixedMod_ambientAd ht)

lemma ne_translations (hne : unipotentRadical G ≠ ⊥) :
    ¬ translations G ≤ B G := by
  have hne' : U G ≠ ⊤ := by
    intro he
    apply hne
    rw [eq_bot_iff]
    intro g hg
    suffices (⟨g,hg⟩ : unipotentRadical G) = 1 from congrArg Subtype.val this
    apply tautRep_injective
    rw [map_one]
    exact LinearMap.ext fun v => (mem_fixedMod_bot _).mp (he.ge (Submodule.mem_top)) _
  have hp : RepStable (tautRep (unipotentRadical G)) (U G) :=
    (stable_U hG).comp (Subgroup.inclusion (unipotentRadical_le G))
  have hlt : U G < W G :=
    (Radical.unipotent hG).lt_fixedMod (Radical.closed hG) (coeffRegular_taut _) hp hne'
  intro h
  apply hlt.not_ge
  intro v hv
  apply (mem_fixedMod_bot _).mpr
  apply (Radical.closed hG).lieAPI.fixed (Radical.connected hG) (coeffRegular_taut _)
  intro x
  rw [lieDeriv_taut]
  exact mem_matKills.mp (h (Submodule.mem_sup_left x.prop)) v hv

/-- Translation computation modulo `B`, i.e. on `W`. -/
lemma translation {p} (hp : p ∈ matProj (U G)) (g : G)
    (hg : g.val ∈ unipotentRadical G)
    {x} (hx : x ∈ lieOf (unipotentRadical G))
    (he : g.val⁻¹ = nilExp x) :
    ambientAd G g p - p - x ∈ B G := by
  obtain ⟨hp, hp'⟩ := (mem_matProj _).mp hp
  have hg' (v) : g.val.val *ᵥ (p *ᵥ v) = p *ᵥ v :=
    (mem_fixedMod_bot _).mp (hp v) ⟨_, hg⟩
  have hn := (Radical.unipotent hG).lie_nilpotent (Radical.closed hG) hx
  intro v hv
  have hu : x *ᵥ v ∈ U G := lie_mem_of_fixedMod hv hx
  have hz : x *ᵥ (x *ᵥ v) = 0 := lie_mem_of_fixedMod hu hx
  rw [sub_mulVec, sub_mulVec, ambientAd_apply, ← mulVec_mulVec, ← mulVec_mulVec,
    hg', he, nilExp_mulVec_of_two hn hz, mulVec_add, hp' _ hu, add_sub_cancel_left, sub_self]

lemma base_nonempty : (base G : Set (Matrix n n ℂ)).Nonempty := by
  obtain ⟨p,hp⟩ := matProj_nonempty (U G)
  apply exists_fixedMod_of_radical hG (coeffRegular_ambientAd G) (matProj (U G))
    (stable_U hG).mapsTo_matProj (stable_translations hG) hp
  intro g hg
  have hu := Radical.unipotent hG (inv_mem hg)
  have hx := (Radical.closed hG).nilLog_mem (inv_mem hg) hu
  exact Submodule.mem_sup.mpr
    ⟨_, hx, _, translation hG hp g hg hx (nilExp_nilLog hu).symm, add_sub_cancel _ _⟩

lemma surjective {p} (hp : p ∈ matProj (U G)) (z) (hz : z ∈ translations G) :
    ∃ u : G, u.val ∈ unipotentRadical G ∧ ambientAd G u p - p - z ∈ B G := by
  obtain ⟨x,hx,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
  have hn := (Radical.unipotent hG).lie_nilpotent (Radical.closed hG) hx
  have he := inv_mem ((Radical.closed hG).lieAPI.nilExp_mem hn hx)
  let u : G := ⟨_, unipotentRadical_le G he⟩
  exact ⟨u, he, by
    rw [← sub_sub]
    exact sub_mem (translation hG hp u he hx (inv_inv _)) hb⟩

lemma cut (hne : unipotentRadical G ≠ ⊥)
    (h : DefinedOver K (G : Set (GL n ℂ))) :
    ∃ H, IsLeviFull G H ∧ H < G ∧ DefinedOver K (H : Set (GL n ℂ)) := by
  obtain ⟨p,⟨hp,hp'⟩,hr⟩ :=
    (rational_base hG h).exists_affine_matrix (base_nonempty hG)
  obtain ⟨H,hH,hlt,he⟩ := exists_leviFull_mod hG (coeffRegular_ambientAd G)
    (stable_W hG).matKills hp' (surjective hG hp) (ne_translations hG hne)
  refine ⟨H,hH,hlt, fun σ hs x hx => ?_⟩
  let g : G := ⟨x, hH.le hx⟩
  let a : G := ⟨_, h σ hs g.prop⟩
  apply (he a).mpr
  have hm := rational_B hG h σ hs ((he g).mp hx)
  rwa [twist_sub, twist_ambientAd _ _ (h := a) rfl, hr σ hs] at hm

end LeviCut

/-- Rational Levi decomposition and geometric conjugacy into the complement. -/
lemma exists_full_levi (hG : ZClosed (G : Set (GL n ℂ)))
    (h : DefinedOver K (G : Set (GL n ℂ))) :
    ∃ L, IsLeviFull G L ∧ IsLevi G L ∧ DefinedOver K (L : Set (GL n ℂ)) := by
  let S := {L // IsLeviFull G L ∧ DefinedOver K (L : Set (GL n ℂ))}
  have : Nonempty S := ⟨G, .refl hG, h⟩
  obtain ⟨⟨L,hL,hLK⟩, hmin⟩ :=
    exists_minimal_zClosed (fun l : S => l.prop.1.closed)
  refine ⟨L,hL,hL.isLevi hG (reductive_of_radical_bot hL.closed ?_),hLK⟩
  by_contra hne
  obtain ⟨H,hH,hlt,hHK⟩ := LeviCut.cut hL.closed hne hLK
  exact hlt.not_ge (hmin ⟨H,hL.trans hG hH,hHK⟩ hlt.le)

lemma exists_levi (hG : ZClosed (G : Set (GL n ℂ)))
    (h : DefinedOver K (G : Set (GL n ℂ))) :
    ∃ L, IsLevi G L ∧ DefinedOver K (L : Set (GL n ℂ)) := by
  obtain ⟨L,-,hL⟩ := exists_full_levi hG h
  exact ⟨L,hL⟩

lemma IsLevi.full {L} (hL : IsLevi G L)
    (hG : ZClosed (G : Set (GL n ℂ))) : IsLeviFull G L := by
  obtain ⟨L',hf,h',-⟩ := exists_full_levi hG (definedOver_complex _)
  exact hf.of_isLevi hG h'.reductive hL

/-- Levi projection with kernel the unipotent radical. -/
lemma levi_proj (hG : ZClosed (G : Set (GL n ℂ))) {L} (hL : IsLevi G L) :
    ∃ p : G →* L, Regular p ∧
      (∀ g, p (Subgroup.inclusion hL.le g) = g) ∧
      (∀ g : G, p g = 1 ↔ g.val ∈ unipotentRadical G) := by
  have := hG.affine_subgroup
  have := hL.closed.affine_subgroup
  have := Subgroup.normal_subgroupOf_of_le_normalizer (Radical.normal hG)
  let q := QuotientGroup.mk' ((unipotentRadical G).subgroupOf G)
  let i := Subgroup.inclusion hL.le
  let D := (q.comp (i.comp (MonoidHom.snd G L))).eqLocus (q.comp (MonoidHom.fst G L))
  have dm (x : G × L) : x ∈ D ↔ x.2.val⁻¹ * x.1.val ∈ unipotentRadical G :=
    QuotientGroup.eq (a := i x.2) (b := x.1)
  have hz : ZClosed (D : Set (G × L)) := by
    rw [show (D : Set (G × L)) = (fun x => x.2.val⁻¹ * x.1.val) ⁻¹'
      (unipotentRadical G : Set (GL n ℂ)) from Set.ext dm]
    exact (Radical.closed hG).preimage
      (regular_snd.subtype_val.inv.mul regular_fst.subtype_val)
  have := hz.affine_subgroup
  let f := (MonoidHom.fst G L).comp D.subtype
  let s := (MonoidHom.snd G L).comp D.subtype
  have hf : Regular f := regular_fst.comp regular_subtype_val
  have hs : Regular s := regular_snd.comp regular_subtype_val
  have surj : Function.Surjective f := by
    intro g
    obtain ⟨l,hl,u,hu,he⟩ := hL.mul _ g.prop
    have hm : l⁻¹ * g.val ∈ unipotentRadical G := (eq_inv_mul_iff_mul_eq.mpr he) ▸ hu
    exact ⟨⟨(g, ⟨l,hl⟩), (dm _).mpr hm⟩,rfl⟩
  have hx (x : D) : (s x).val⁻¹ * (f x).val ∈ unipotentRadical G := (dm _).mp x.prop
  have hk : f.ker ≤ s.ker := by
    intro x he
    have h := hx x
    rw [show f x = 1 from he, Subgroup.coe_one, mul_one, Subgroup.inv_mem_iff] at h
    exact Subtype.ext (Subgroup.disjoint_def.mp hL.disjoint (s x).prop h)
  obtain ⟨p,hp,ep⟩ := hf.exists_factor surj hs hk
  have hm (g : G) (l : L) : p g = l ↔ l.val⁻¹ * g.val ∈ unipotentRadical G := by
    constructor
    · rintro rfl
      obtain ⟨x,rfl⟩ := surj g
      rw [show p (f x) = s x from DFunLike.congr_fun ep x]
      exact hx x
    · intro h
      exact DFunLike.congr_fun ep ⟨(g,l), (dm _).mpr h⟩
  refine ⟨p,hp, ?_, ?_⟩
  · intro l
    simp [hm]
  · intro g
    simp [hm]

section

variable {L : Subgroup (GL n ℂ)}

lemma IsLevi.conj_isSS (hL : IsLevi G L) (hG : ZClosed (G : Set (GL n ℂ)))
    (x : G) (hx : IsSS x.val.val) :
    ∃ u : G, u.val ∈ unipotentRadical G ∧ (u * x * u⁻¹).val ∈ L := by
  obtain ⟨u,hu,hm⟩ := (hL.full hG).conj_into hx.diagonalizable_closure.reductive
    ((zSubgroupClosure_le_iff hG).mpr (singleton_subset_iff.mpr x.prop))
  exact ⟨⟨u,unipotentRadical_le G hu⟩,hu,
    hm _ (subset_zSubgroupClosure _ (mem_singleton _))⟩

lemma IsLevi.inj_fiber (hL : IsLevi G L)
    {X : Type} [Group X] (f : G →* X) (hu : ∀ g : G, f g = 1 → IsUnip g.val)
    {x y : G} (hx : x.val ∈ L) (hy : y.val ∈ L) (he : f x = f y) : x = y := by
  have hm : relComap f ⊥ ≤ unipotentRadical G := by
    apply le_unipotentRadical (relComap_le _ _)
    · apply relComap_normal
      rw [Subgroup.normalizer_eq_top]; exact le_top
    · rintro _ ⟨g,hg,rfl⟩
      exact hu g hg
  have hk : f (x⁻¹ * y) = 1 := by rw [map_mul, map_inv, he, inv_mul_cancel]
  exact inv_mul_eq_one.mp (Subtype.ext (Subgroup.disjoint_def.mp hL.disjoint
    (mul_mem (inv_mem hx) hy) (hm ((mem_relComap _ _).mpr hk))))

private lemma conj_of_equal_image_reductive (hG : ZClosed (G : Set (GL n ℂ)))
    (f : G →* GL m ℂ) (hf : Regular f) (hu : ∀ g : G, f g = 1 → IsUnip g.val)
    (hr : Reductive f.range)
    {x y : G} (hx : IsSS x.val.val) (hy : IsSS y.val.val) (he : f x = f y) :
    ∃ u : G, f u = 1 ∧ u * x * u⁻¹ = y := by
  rw [reductive_range_iff hG f hf] at hr
  obtain ⟨L,hL,-⟩ := exists_levi hG (definedOver_complex _)
  obtain ⟨s,hs,hs'⟩ := hL.conj_isSS hG x hx
  obtain ⟨t,ht,ht'⟩ := hL.conj_isSS hG y hy
  have he' : s * x * s⁻¹ = t * y * t⁻¹ :=
    hL.inj_fiber f hu hs' ht' (by simp [he, hr _ hs, hr _ ht])
  exact ⟨t⁻¹ * s, hr _ (mul_mem (inv_mem ht) hs), by
    simpa [mul_assoc] using congrArg (fun z => t⁻¹ * z * t) he'⟩

/-- Through a unipotent kernel, semisimple lifts are conjugate by the kernel. -/
lemma conj_of_equal_image (hG : ZClosed (G : Set (GL n ℂ)))
    (f : G →* GL m ℂ) (hf : Regular f) (hu : ∀ g : G, f g = 1 → IsUnip g.val)
    {x y : G} (hx : IsSS x.val.val) (hy : IsSS y.val.val) (he : f x = f y) :
    ∃ u : G, f u = 1 ∧ u * x * u⁻¹ = y := by
  let K := zSubgroupClosure ({f x} : Set (GL m ℂ))
  have hk : Reductive K :=
    (hG.map_isSS f hf hx).diagonalizable_closure.reductive
  let H := relComap f K
  let i := Subgroup.inclusion (relComap_le f K)
  have := hG.affine_subgroup
  have hr : Reductive (f.comp i).range := by
    rw [range_comp_inclusion, relMap_relComap_eq f
      ((zSubgroupClosure_le_iff hf.zClosed_monoidHom_range).mpr
        (singleton_subset_iff.mpr ⟨x,rfl⟩))]
    exact hk
  have hm : f x ∈ K := subset_zSubgroupClosure _ (mem_singleton _)
  let x' : H := ⟨x.val, (mem_relComap f x).mpr hm⟩
  let y' : H := ⟨y.val, (mem_relComap f y).mpr (he ▸ hm)⟩
  obtain ⟨u,hu',he'⟩ := conj_of_equal_image_reductive
    (hf.relComap_closed hG (zClosed_zSubgroupClosure _)) (f.comp i)
    (hf.comp (regular_subgroup_inclusion _)) (fun g => hu (i g)) hr
    (x := x') (y := y') hx hy he
  exact ⟨i u, hu', congrArg i he'⟩

end

theorem StructureTheory.assemblyStep : StructureTheory where
  theory hG :=
    { ssPart_mem := hG.ssPart_mem
      uPart_mem := hG.uPart_mem
      mem_component := hG.unip_mem_component
      map_isSS := hG.map_isSS
      map_isUnip := hG.map_isUnip
      orbit_closed := orbit_closed_of_ss hG
      radical_closed := Radical.closed hG
      radical_normal := Radical.normal hG
      radical_unipotent := Radical.unipotent hG
      radical_definedOver := Radical.definedOver hG
      radical_range := Radical.radical_range hG
      radical_normal_subgroup := Radical.normal_subgroup hG
      radical_component := Radical.component hG
      reductive_iff := reductive_iff_radical_bot hG
      reductive_iff_taut := reductive_iff_taut hG
      reductive_of_complement := reductive_of_complement hG
      finite_of_trace := finite_of_trace hG
      exists_levi := exists_levi hG
      conj_into_levi := fun hL _ h hr => (hL.full hG).conj_into hr h
      conj_of_equal_image := conj_of_equal_image hG }

/-! ## Further Lie results -/

lemma Unipotent.eq_of_sup_commutator (hu : Unipotent G)
    (hG : ZClosed (G : Set (GL n ℂ))) (L : LieSubalgebra ℂ (Matrix n n ℂ))
    (h : L.toSubmodule ⊔ (lieOf ⁅G,G⁆).toSubmodule = (lieOf G).toSubmodule) :
    L = lieOf G := by
  let C := LieModule.lowerCentralSeries ℂ (lieOf G) (Matrix n n ℂ)
  have hle : L.toSubmodule ≤ (lieOf G).toSubmodule := le_sup_left.trans h.le
  have aux (k) : (lieOf G).toSubmodule ≤ L.toSubmodule ⊔ (C k).toSubmodule := by
    induction k with
    | zero =>
      exact le_trans (by intro x _; trivial) le_sup_right
    | succ k ih =>
      refine h.ge.trans (sup_le le_sup_left ?_)
      rw [lieOf_commutator_self_le_iff hG (hu.connected hG)]
      have hc (x y) (hx : x ∈ lieOf G) (hy : y ∈ C k) : ⁅x,y⁆ ∈ C (k+1) := by
        unfold C
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (x := (⟨x,hx⟩ : lieOf G))
          (LieSubmodule.mem_top _) hy
      intro x hx y hy
      obtain ⟨u,hu,a,ha,rfl⟩ := Submodule.mem_sup.mp (ih hx)
      obtain ⟨v,hv,b,hb,rfl⟩ := Submodule.mem_sup.mp (ih hy)
      rw [lie_add, add_lie, add_assoc, ← lie_skew a v]
      exact Submodule.add_mem_sup (L.lie_mem hu hv)
        (add_mem (neg_mem (hc _ _ (hle hv) ha)) (hc _ _ hx hb))
  have : LieModule.IsNilpotent (lieOf G) (Matrix n n ℂ) := by
    rw [LieModule.isNilpotent_iff_forall (R := ℂ)]
    intro x
    exact LieAlgebra.ad_nilpotent_of_nilpotent (R := ℂ) (hu.lie_nilpotent hG x.prop)
  obtain ⟨k,hk⟩ := LieModule.IsNilpotent.nilpotent ℂ (lieOf G) (Matrix n n ℂ)
  have he : (C k).toSubmodule = ⊥ := by unfold C; rw [hk]; rfl
  exact LieSubalgebra.toSubmodule_injective
    (le_antisymm hle (by simpa [he] using aux k))

open Multiplicative ZTangent

lemma additiveDeriv_mul {f g : Multiplicative ℂ → GL n ℂ}
    (hf : Regular f) (hg : Regular g) (hf' : f 1 = 1) (hg' : g 1 = 1) :
    additiveDeriv (fun t => f t * g t) = additiveDeriv f + additiveDeriv g := by
  simp only [additiveDeriv, Units.val_mul]
  rw [deriv_mul _ hf.units_val.vMatrix hg.units_val.vMatrix, hf', hg',
    Units.val_one, mul_one, one_mul]

lemma triple_pow_mem {X : Type*} [Group X] {G : Subgroup X} {g h k}
    (hg : g ∈ G) (hh : h ∈ G) (hk : k ∈ G) (he : g * h * k = 1) (d : ℕ) :
    g ^ d * h ^ d * k ^ d ∈ ⁅G,G⁆ := by
  let x : G := ⟨g, hg⟩
  let y : G := ⟨h, hh⟩
  let z : G := ⟨k, hk⟩
  rw [← Subgroup.map_subtype_commutator]
  refine ⟨x ^ d * y ^ d * z ^ d, ?_, rfl⟩
  rw [← Abelianization.ker_of, SetLike.mem_coe, MonoidHom.mem_ker]
  simp only [map_mul, map_pow]
  rw [← mul_pow, ← mul_pow, ← map_mul, ← map_mul,
    show x * y * z = 1 from Subtype.ext he, map_one, one_pow]

lemma nilLog_triple_mem (hc : ZClosed (SetLike.coe ⁅G,G⁆))
    {g h k} (hg : g ∈ G) (hh : h ∈ G) (hk : k ∈ G)
    (ug : IsUnip g) (uh : IsUnip h) (uk : IsUnip k)
    (he : g * h * k = 1) :
    nilLog g + nilLog h + nilLog k ∈ lieOf ⁅G,G⁆ := by
  have ha := regular_nilExpHom (isNilpotent_nilLog ug)
  have hb := regular_nilExpHom (isNilpotent_nilLog uh)
  have hd := regular_nilExpHom (isNilpotent_nilLog uk)
  have hr := (ha.mul hb).mul hd
  rw [← additiveDeriv_nilExpHom (isNilpotent_nilLog ug),
    ← additiveDeriv_nilExpHom (isNilpotent_nilLog uh),
    ← additiveDeriv_nilExpHom (isNilpotent_nilLog uk),
    ← additiveDeriv_mul ha hb (map_one _) (map_one _),
    ← additiveDeriv_mul (ha.mul hb) hd (by simp) (map_one _)]
  refine deriv_mem_lieOf hr (fun t => ?_) (by simp) additiveDir
  refine (hr.comp' regular_ofAdd).mapsTo_of_nat hc (fun d => ?_) (toAdd t)
  simp only [ofAdd_natCast, map_pow, nilExpHom_ofAdd_one, nilExp_nilLog ug,
    nilExp_nilLog uh, nilExp_nilLog uk]
  exact triple_pow_mem hg hh hk he d

lemma Unipotent.nilLog_mul_sub_mem (hu : Unipotent G)
    (hG : ZClosed (G : Set (GL n ℂ))) {g h} (hg : g ∈ G) (hh : h ∈ G) :
    nilLog (g * h) - (nilLog g + nilLog h) ∈ lieOf ⁅G,G⁆ := by
  rw [sub_eq_add_neg, neg_add_rev, ← add_assoc,
    ← nilLog_inv (hu hg), ← nilLog_inv (hu hh)]
  exact nilLog_triple_mem (hG.commutator (hu.connected hG) G)
    (mul_mem hg hh) (inv_mem hh) (inv_mem hg)
    (hu (mul_mem hg hh)) (hu (inv_mem hh)) (hu (inv_mem hg)) (by group)

theorem LieTheory.assemblyStep : LieTheory where
  toTangentTheory := TangentTheory.assemblyStep
  toStructureTheory := StructureTheory.assemblyStep
  more hG :=
    { closed := hG
      closed_commutator := fun hc => hG.commutator hc _
      connected_commutator := fun hc => hc.commutator _
      lieOf_commutator := lieOf_commutator_self hG
      subgroup_of_lie := fun hu L h =>
        ⟨lieSubgroup L, lieSubgroup_le L hG h, zClosed_lieSubgroup L,
          lieOf_lieSubgroup_of_nilpotent L (fun _ hx => hu.lie_nilpotent hG (h hx))⟩
      connected_of_unipotent := fun hu => hu.connected hG
      lie_nilpotent := fun hu => hu.lie_nilpotent hG
      nilLog_mul_sub_mem := fun hu => hu.nilLog_mul_sub_mem hG
      eq_of_lie_sup_commutator := fun hu => hu.eq_of_sup_commutator hG
      levi_proj := levi_proj hG
      diagonalizable_center := diagonalizable_center hG
      isSS_of_mem_center := isSS_of_mem_center hG
      mul_center_commutator := mul_center_commutator hG
      reductive_lie_span := fun hr =>
        Radical.lie_span hG (Radical.bot_of_reductive hG hr)
      trace_ext := fun hr => Radical.trace_ext hG (Radical.bot_of_reductive hG hr)
      lie_span := lie_span hG }

end OAI.NumberTheory.Transcendence.Groups
