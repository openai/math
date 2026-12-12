module

public import OAI.NumberTheory.Transcendence.Groups.Lie.Theory
public import Mathlib.Algebra.Lie.Sl2
import OAI.NumberTheory.Transcendence.Groups.Affine.Dimension

/-!
# Maximal tori and cocharacter groups

* `IsTorus`: connected diagonalizable (closed) matrix group.
* `IsMaxTorus G T`: a maximal torus of a matrix group.
* `cocharacters T`: for a torus, its cocharacter group as an additive
  subgroup in matrix space, via derivatives.

`TorusTheory` is an assembly node for conjugacy and isogenies.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

attribute [local instance 100] LieRing.ofAssociativeRing

open Matrix Function

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

structure IsTorus (T : Subgroup (GL n ℂ)) : Prop where
  closed : ZClosed (T : Set (GL n ℂ))
  connected : ZConnected (T : Set (GL n ℂ))
  diagonalizable : Diagonalizable T

structure IsMaxTorus (G T : Subgroup (GL n ℂ)) : Prop extends IsTorus T where
  le : T ≤ G
  maximal : ∀ S, IsTorus S → T ≤ S → S ≤ G → S = T

/-- For a torus T, matrices that occur as derivatives of cocharacters. -/
def cocharacters (T : Subgroup (GL n ℂ)) : AddSubgroup (Matrix n n ℂ) :=
  AddSubgroup.closure {x | ∃ f : ℂˣ →* GL n ℂ, Regular f ∧ (∀ t, f t ∈ T) ∧ cocharDeriv f = x}

variable {G S T : Subgroup (GL n ℂ)} {H : Subgroup (GL m ℂ)}

lemma cocharDeriv_mem_cocharacters (f : ℂˣ →* GL n ℂ) (hf : Regular f)
    (hm : ∀ t, f t ∈ T) : cocharDeriv f ∈ cocharacters T :=
  AddSubgroup.subset_closure ⟨f, hf, hm, rfl⟩

lemma cocharacters_le_lieOf (T : Subgroup (GL n ℂ)) :
    cocharacters T ≤ (lieOf T).toSubmodule.toAddSubgroup := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨f, hf, hm, rfl⟩
  exact cocharDeriv_mem f hf hm

namespace IsTorus

lemma commute (h : IsTorus T) {x y} (hx : x ∈ T) (hy : y ∈ T) : Commute x y :=
  (h.diagonalizable.commute ⟨x, hx⟩ ⟨y, hy⟩).map T.subtype

lemma reductive (h : IsTorus T) : Reductive T :=
  h.diagonalizable.reductive

lemma mem_cocharacters (h : IsTorus T) {x} :
    x ∈ cocharacters T ↔ ∃ f : ℂˣ →* GL n ℂ, Regular f ∧ (∀ t, f t ∈ T) ∧ cocharDeriv f = x := by
  refine ⟨fun hx => ?_, fun hx => AddSubgroup.subset_closure hx⟩
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => exact hx
  | zero =>
    refine ⟨1, regular_const, fun _ => T.one_mem, ?_⟩
    exact ZTangent.deriv_const _ _
  | add x y _ _ hx hy =>
    obtain ⟨f, hf, hm, rfl⟩ := hx
    obtain ⟨g, hg, hn, rfl⟩ := hy
    let a : ℂˣ →* GL n ℂ :=
      { toFun := fun t => f t * g t
        map_one' := by simp
        map_mul' := by
          intro u v
          rw [map_mul, map_mul, (h.commute (hm v) (hn u)).mul_mul_mul_comm] }
    exact ⟨a, hf.mul hg, fun t => T.mul_mem (hm t) (hn t), cocharDeriv_prod f g hf hg⟩
  | neg x _ hx =>
    obtain ⟨f, hf, hm, rfl⟩ := hx
    refine ⟨f.comp (zpowGroupHom (-1)), hf.comp ?_, fun t => hm _, ?_⟩
    · exact regular_id'.zpow _
    · change cocharDeriv (fun t => f (t ^ (-1 : ℤ))) = _
      rw [cocharDeriv_zpow f hf]
      simp

lemma span_cocharacters [LieTheory] (h : IsTorus T) :
    Submodule.span ℂ (cocharacters T : Set (Matrix n n ℂ)) = (lieOf T).toSubmodule := by
  rw [h.closed.lieMore.reductive_lie_span h.reductive]
  exact congrArg (Submodule.span ℂ) (Set.ext fun _ => h.mem_cocharacters)

lemma range' {X : Type} [Preaffine X] [Affine X] [Group X] [RegularMul X] [RegularInv X]
    (hc : ZConnected (Set.univ : Set X)) (hd : Diagonalizable X)
    (f : X →* GL m ℂ) (hf : Regular f) : IsTorus f.range :=
  ⟨hf.zClosed_monoidHom_range, hf.zConnected_monoidHom_range hc, hd.range_GL f hf⟩

lemma range (h : IsTorus T) (f : T →* GL m ℂ) (hf : Regular f) :
    IsTorus f.range := by
  let := h.closed.affine_subgroup
  exact range' h.connected.univ_subgroup h.diagonalizable f hf

lemma range_cochar (f : ℂˣ →* GL n ℂ) (hf : Regular f) :
    IsTorus f.range :=
  range' zIrreducible_univ_units.zConnected diagonalizable_units f hf

lemma bot : IsTorus (⊥ : Subgroup (GL n ℂ)) := by
  simpa [MonoidHom.range_one] using range_cochar (n := n) 1 regular_const

lemma exists_isMaxTorus (h : IsTorus S) (hle : S ≤ G) : ∃ T, IsMaxTorus G T ∧ S ≤ T := by
  let s := {T | IsTorus T ∧ S ≤ T ∧ T ≤ G}
  let f (T : Subgroup (GL n ℂ)) := zdim (T : Set (GL n ℂ))
  have hne : s.Nonempty := ⟨S, h, le_rfl, hle⟩
  have hb : BddAbove (f '' s) :=
    ⟨f G, by rintro _ ⟨_,⟨_,_,ht⟩,rfl⟩; exact zdim_mono ht⟩
  obtain ⟨_, ⟨T, hT, rfl⟩, hmax⟩ := hb.exists_isGreatest_of_nonempty (hne.image _)
  refine ⟨T, ⟨hT.1, hT.2.2, ?_⟩, hT.2.1⟩
  intro U hu hle hu'
  by_contra! hne
  exact (hu.connected.zIrreducible_subgroup.zdim_lt hT.1.closed ⟨1,T.one_mem⟩
    (show T < U from lt_of_le_of_ne hle (Ne.symm hne))).not_ge
    (hmax ⟨U, ⟨hu,hT.2.1.trans hle,hu'⟩, rfl⟩)

end IsTorus

lemma exists_isMaxTorus (G : Subgroup (GL n ℂ)) : ∃ T, IsMaxTorus G T :=
  (IsTorus.bot.exists_isMaxTorus (G := G) bot_le).imp fun _ h => h.1

class TorusTheory : Prop extends LieTheory where
  split {n : Type} [Fintype n] [DecidableEq n] {T : Subgroup (GL n ℂ)}
    (h : IsTorus T) :
    ∃ (d : ℕ) (e : T ≃* (Fin d → ℂˣ)), Regular e ∧ Regular e.symm

  basis {n : Type} [Fintype n] [DecidableEq n] {T : Subgroup (GL n ℂ)}
    (h : IsTorus T) :
    ∃ (d : ℕ) (b : Module.Basis (Fin d) ℂ (lieOf T)) (a : Module.Basis (Fin d) ℤ (cocharacters T)),
      ∀ i, (b i).val = (a i).val

  through {n : Type} [Fintype n] [DecidableEq n] {T : Subgroup (GL n ℂ)}
    (h : IsTorus T) {d : ℕ} (hd : 0 < d) {ζ : ℂˣ} (hζ : orderOf ζ = d)
    {t} (ht : t ∈ T) (he : t ^ d = 1) :
    ∃ f : ℂˣ →* GL n ℂ, Regular f ∧ (∀ z, f z ∈ T) ∧ f ζ = t

  conjugate {n : Type} [Fintype n] [DecidableEq n] {G S T : Subgroup (GL n ℂ)}
    (hG : ZClosed (G : Set (GL n ℂ))) (hs : IsMaxTorus G S) (ht : IsMaxTorus G T) :
    ∃ g ∈ G, S.map (MulAut.conj g).toMonoidHom = T

  torsion_mem {n : Type} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}
    (hG : ZClosed (G : Set (GL n ℂ))) (hc : ZConnected (G : Set (GL n ℂ)))
    (ht : IsMaxTorus G T) {z} (hz : z ∈ subgroupCenter G)
    (hf : IsOfFinOrder z) :
    z ∈ T

  centralizer {n : Type} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}
    (hG : ZClosed (G : Set (GL n ℂ))) (hr : Reductive G)
    (ht : IsMaxTorus G T) {x} (hx : x ∈ lieOf G)
    (h : ∀ t ∈ T, t.val * x * (t⁻¹).val = x) :
    x ∈ lieOf T

  sl2 {n : Type} [Fintype n] [DecidableEq n] {T : Subgroup (GL n ℂ)}
    (ht : IsTorus T) {h e f} (hh : h ∈ lieOf T) (htr : IsSl2Triple h e f) :
    h ∈ cocharacters T

  preimage
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {G T : Subgroup (GL n ℂ)} {H : Subgroup (GL m ℂ)}
    (hH : ZClosed (H : Set (GL m ℂ))) (hc : ZConnected (H : Set (GL m ℂ)))
    (p : H →* G) (hp : Regular p) (hs : Surjective p) (hf : Finite p.ker)
    (ht : IsMaxTorus G T) :
    IsMaxTorus H ((T.comap (G.subtype.comp p)).map H.subtype)

  /-- The kernel of an isogeny is isomorphic to the quotient of
    cocharacters by those lifting to the cover. -/
  crossing
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {G T : Subgroup (GL n ℂ)} {H : Subgroup (GL m ℂ)}
    (hH : ZClosed (H : Set (GL m ℂ))) (hc : ZConnected (H : Set (GL m ℂ)))
    (p : H →* G) (hp : Regular p) (hs : Surjective p) (hf : Finite p.ker)
    (ht : IsMaxTorus G T) :
    ∃ F : Multiplicative (cocharacters T) →* p.ker,
      Surjective F ∧ ∀ x : cocharacters T,
        F (.ofAdd x) = 1 ↔
        ∃ f : ℂˣ →* H, Regular f ∧ cocharDeriv (fun t => (p (f t)).val) = x.val

namespace TorusTheory

variable [TorusTheory]

lemma conjugate_into (hG : ZClosed (G : Set (GL n ℂ)))
    (ht : IsMaxTorus G T) (hs : IsTorus S) (hle : S ≤ G) :
    ∃ g ∈ G, ∀ s ∈ S, g * s * g⁻¹ ∈ T := by
  obtain ⟨S', hs', hSS⟩ := hs.exists_isMaxTorus hle
  obtain ⟨g, hg, rfl⟩ := conjugate hG hs' ht
  exact ⟨g,hg,fun s hs => ⟨s,hSS hs,rfl⟩⟩

lemma conjugate_cochar (hG : ZClosed (G : Set (GL n ℂ)))
    (ht : IsMaxTorus G T)
    (f : ℂˣ →* GL n ℂ) (hf : Regular f) (hm : ∀ t, f t ∈ G) :
    ∃ g ∈ G, ∀ t, g * f t * g⁻¹ ∈ T := by
  obtain ⟨g,hg,h⟩ := conjugate_into hG ht (.range_cochar f hf)
    (by rintro _ ⟨t,rfl⟩; exact hm t)
  exact ⟨g,hg,fun t => h _ ⟨t,rfl⟩⟩

omit [TorusTheory] in
private lemma isSl2Triple_iff {L : Type} [LieRing L] (h e f : L) :
    IsSl2Triple h e f ↔ h ≠ 0 ∧ ⁅e,f⁆ = h ∧ ⁅h,e⁆ = 2 • e ∧ ⁅h,f⁆ = -(2 • f) := by
  constructor <;> rintro ⟨a,b,c,d⟩ <;> exact ⟨a,b,c,d⟩

omit [TorusTheory] in
lemma triple_iff {L L' : Type} [LieRing L] [LieRing L']
    [LieAlgebra ℂ L] [LieAlgebra ℂ L']
    (p : L →ₗ⁅ℂ⁆ L') (hp : Injective p) (h e f : L) :
    IsSl2Triple (p h) (p e) (p f) ↔ IsSl2Triple h e f := by
  rw [isSl2Triple_iff, isSl2Triple_iff]
  simp only [← LieHom.map_lie, ← map_nsmul, ← map_neg, hp.eq_iff, ne_eq,
    map_eq_zero_iff p hp]

lemma lift_sl2
    (hG : ZClosed (G : Set (GL n ℂ)))
    (hH : ZClosed (H : Set (GL m ℂ))) (hc : ZConnected (H : Set (GL m ℂ)))
    (p : H →* G) (hp : Regular p) (hs : Surjective p) (hf : Finite p.ker)
    (ht : IsMaxTorus G T)
    {h e f} (hh : h ∈ lieOf T) (he : e ∈ lieOf G) (hhf : f ∈ lieOf G)
    (htr : IsSl2Triple h e f) :
    ∃ f : ℂˣ →* H, Regular f ∧ cocharDeriv (fun t => (p (f t)).val) = h := by
  have hs' := hH.lieAPI.lieMap_surjective hG p hp hs
  have hi := (hH.lieAPI.lieMap_injective_iff hG p hp).mpr hf
  obtain ⟨x, hx⟩ := hs' ⟨h, lieOf_mono ht.le hh⟩
  obtain ⟨a, ha⟩ := hs' ⟨e, he⟩
  obtain ⟨b, hb⟩ := hs' ⟨f, hhf⟩
  have htr' : IsSl2Triple x.val a.val b.val := by
    apply (triple_iff (lieOf H).incl Subtype.val_injective x a b).mpr
    rw [← triple_iff (lieMap p hp) hi, hx, ha, hb]
    rw [← triple_iff (lieOf G).incl Subtype.val_injective]
    exact htr
  let U := (T.comap (G.subtype.comp p)).map H.subtype
  have hu : IsMaxTorus H U := preimage hH hc p hp hs hf ht
  have hx' : x.val ∈ lieOf U := by
    apply (hH.lieAPI.mem_lieOf_preimage (G.subtype.comp p) hp.subtype_val ht.closed x).mpr
    rw [lieMatrixMap_subtype_comp p hp, hx]
    exact hh
  obtain ⟨g,hg,hm,hd⟩ := hu.mem_cocharacters.mp (sl2 hu.toIsTorus hx' htr')
  let g' : ℂˣ →* H := g.codRestrict _ (fun t => hu.le (hm t))
  have hg' : Regular g' := hg.subtype_mk _
  refine ⟨g',hg',?_⟩
  change cocharDeriv (fun t => ((p.comp g') t).val) = h
  have eg : cocharLie g' hg' = x := Subtype.ext (by rw [coe_cocharLie]; exact hd)
  rw [← coe_cocharLie _ (hp.comp hg'), ← lieMap_cocharLie p hp g' hg', eg, hx]

end TorusTheory

end OAI.NumberTheory.Transcendence.Groups
