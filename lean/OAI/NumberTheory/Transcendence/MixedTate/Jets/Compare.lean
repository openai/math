module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.LevelDatum
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.DatumCentral
public import OAI.NumberTheory.Transcendence.Groups.Arith.Isogeny

/-!
# Level comparison along an adapter

Compare actions of an arithmetic group with those of the integral
points of the derived symplectic datum. In the common adjoint group
both have arithmetic image, yielding the required commensurability of
permutation groups (on a component).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open Matrix Groups Exponential.Siegel

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable {G : Subgroup (GL n ℂ)} {H : Subgroup (GL m ℂ)} {x : HMap n} {g : ℕ}

/-- Integral points of the derived. -/
def derInt (G : Subgroup (GL n ℂ)) : Subgroup G :=
  (subpoints ⁅G,G⁆ ℤ).map (Subgroup.inclusion G.commutator_le_self)

lemma derInt_mem {x : G} :
    x ∈ derInt G ↔ x.val ∈ ⁅G,G⁆ ∧ x ∈ subpoints G ℤ := by
  refine ⟨?_, fun ⟨h,hx⟩ => ⟨⟨_,h⟩, hx, rfl⟩⟩
  rintro ⟨x,h,rfl⟩; exact ⟨x.prop,h⟩

lemma derInt_le (G : Subgroup (GL n ℂ)) :
    derInt G ≤ subpoints G ℤ :=
  fun _ hx => (derInt_mem.mp hx).2

namespace CentralProj

variable [Arith.Hermite]

lemma comm_derInt (p : CentralProj G H)
    (d : QRed G) (hp : p.hom.ker = Subgroup.center G) :
    ((derInt G).map p.cod).Commensurable (subpoints H ℤ) := by
  refine VLe.commensurable ?_ ?_
  · exact (vle_map_integral d.rational (p.regular.subtype_mk _) p.rat).trans_le'
      (Subgroup.map_mono (derInt_le G))
  rw [derInt, Subgroup.map_map]
  let f := p.cod.comp (Subgroup.inclusion G.commutator_le_self)
  refine vle_integral_map (f := f) d.der.rational (p.target d).rational
    d.der.closed (p.target d).closed ((p.map_regular _).subtype_mk _) (p.map_rat _) ?_ ?_
  · intro b
    obtain ⟨a,ha,hab⟩ := (p.image_eq_of_der d hp G.commutator_le_self le_rfl).ge b.prop
    rw [p.proj_of_mem (G.commutator_le_self ha)] at hab
    exact ⟨⟨_,ha⟩, Subtype.ext hab⟩
  · refine (d.finite_center_der.preimage Subtype.val_injective.injOn |>.subset
      (show (SetLike.coe f.ker) ⊆ _ from ?_)).to_subtype
    intro a ha
    refine ⟨p.kernel (G.commutator_le_self a.prop) ?_, a.prop⟩
    rw [p.proj_of_mem (G.commutator_le_self a.prop)]
    exact congrArg Subtype.val (MonoidHom.mem_ker.mp ha)

lemma comm_arithmetic (p : CentralProj G H)
    (d : QRed G) (hp : p.hom.ker = Subgroup.center G) {Γ : Subgroup G} (ha : Arithmetic Γ) :
    (Γ.map p.cod).Commensurable (subpoints H ℤ) :=
  (ha.vle_map d.rational (p.regular.subtype_mk _) p.rat).commensurable
    ((p.comm_derInt d hp).vle'.trans
      ((ha.commensurable.vle'.trans_le' (derInt_le G)).map p.cod))

end CentralProj

variable {X : Type}

def hLevel (F : X → HMap n) (Γ : Subgroup G) : Subgroup (Equiv.Perm X) where
  carrier := {e | ∃ a ∈ Γ, ∀ τ, conjH a.val (F τ) = F (e τ)}
  one_mem' := ⟨1, Γ.one_mem, fun _ => conjH_one _⟩
  mul_mem' := by
    rintro e f ⟨a, ha, he⟩ ⟨b, hb, hf⟩
    exact ⟨_, Γ.mul_mem ha hb, fun τ => by rw [Subgroup.coe_mul, conjH_mul, hf, he]; rfl⟩
  inv_mem' := by
    rintro e ⟨a, ha, he⟩
    refine ⟨_, Γ.inv_mem ha, fun τ => ?_⟩
    obtain ⟨τ, rfl⟩ := e.surjective τ
    rw [Subgroup.coe_inv, ← he, conjH_inv_cancel, show e⁻¹ (e τ) = τ from e.left_inv τ]

lemma vle_hLevel {Y : Type} [Group Y] (p : G →* Y) (q : H →* Y)
    {Γ : Subgroup G} {Δ : Subgroup H}
    (hv : VLe (Γ.map p) (Δ.map q)) {F : X → HMap n} {F' : X → HMap m}
    (h : ∀ a b, p a = q b → ∀ τ u, conjH a.val (F τ) = F u → conjH b.val (F' τ) = F' u) :
    VLe (hLevel F Γ) (hLevel F' Δ) := by
  choose a ha he using show ∀ e : hLevel F Γ, ∃ a ∈ Γ, ∀ τ, conjH a.val (F τ) = F (e.val τ)
    from fun e => e.prop
  let l (e : hLevel F Γ) : Γ.map p := ⟨p (a e), a e, ha e, rfl⟩
  have := hv.finite
  refine VLe.of_finite_range
    (fun e => (l e : Γ.map p ⧸ (Δ.map q).subgroupOf _)) (Set.toFinite _) ?_
  intro e f hef
  have hm : p ((a e)⁻¹ * a f) ∈ Δ.map q := by
    rw [map_mul, map_inv]
    have hq := QuotientGroup.eq.mp hef
    exact hq
  obtain ⟨b,hb,hab⟩ := hm
  refine ⟨b,hb, fun τ => h _ _ hab.symm _ _ ?_⟩
  rw [Subgroup.coe_mul, Subgroup.coe_inv, conjH_mul, he]
  have z := he e (e.val⁻¹ (f.val τ))
  rw [show e.val (e.val⁻¹ _) = _ from e.val.right_inv _] at z
  rw [← z, conjH_inv_cancel]
  rfl

def symLevel (H : Subgroup (GL (Idx g) ℂ)) : Level (lieLoc H) :=
  hLevel (fun τ => symH τ.val) (derInt H)

lemma Adapter.comm_symLevel [Arith.Hermite] [Domains]
    (A : Adapter G x g) {Γ : Subgroup G} (ha : Arithmetic Γ) :
    (A.level Γ).Commensurable (symLevel A.H) := by
  obtain ⟨M,hl,hr,he⟩ := A.M.exactify A.datum.qred A.sym.qred
  let B : Adapter G x g :=
    { A with
      M := M
      fits := funext fun s => he _ (A.datum.hodge.mem s) _ (A.sym.mem s) (congrFun A.fits s)
      ident_fits := fun t => funext fun s =>
        he _ ((A.datum_at t).hodge.mem s) _ ((A.sym_at t).mem s) (congrFun (A.ident_fits t) s) }
  have h := (M.left.comm_arithmetic A.datum.qred hl ha).trans
    (M.right.comm_derInt A.sym.qred hr).symm
  have hb (a b) (e : M.left.cod a = M.right.cod b) (t u) :
      conjH a.val (A.ident t).val = (A.ident u).val ↔
      conjH b.val (symH t.val) = symH u.val :=
    Domains.ident_conj B t u a.prop b.prop (by
      rw [CentralProj.proj_coe, CentralProj.proj_coe]; exact congrArg Subtype.val e)
  change (hLevel (fun t => (A.ident t).val) Γ).Commensurable _
  unfold symLevel
  exact VLe.commensurable
    (vle_hLevel _ _ h.vle (fun a b e t u => (hb a b e t u).mp))
    (vle_hLevel _ _ h.vle' (fun b a e t u => (hb a b e.symm t u).mpr))

end OAI.NumberTheory.Transcendence.MixedTate.Jets
