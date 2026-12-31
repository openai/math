module

public import OAI.NumberTheory.Langlands.WeilAtlas.Site
public import OAI.NumberTheory.Langlands.WeilTower.Tower
public import OAI.NumberTheory.Langlands.CFT.Invariant

import OAI.NumberTheory.Langlands.CFT.Bound

/-!
# Arithmetic class formations and the tower input
-/

public section
noncomputable section

open OAI.NumberTheory.Langlands

open Topology

namespace OAI.NumberTheory.Langlands.WeilAtlas

open Langlands.CFT Langlands.Relative

abbrev Exts {K L M : Type} [Field K] [Field L] [Field M]
    (f : K →+* L) (g : K →+* M) :=
  {e : L →+* M // e.comp f = g}

structure Formation (S : Site) where
  A : S.Obj → Type
  [grp (K) : CommGroup (A K)]
  [topo (K) : TopologicalSpace (A K)]
  [tg (K) : IsTopologicalGroup (A K)]
  [t2 (K) : T2Space (A K)]
  [sc (K) : SecondCountableTopology (A K)]
  map {K L : S.Obj} : (K →+* L) → A K →* A L
  id (K) : map (.id _) = MonoidHom.id (A K)
  comp {K L M : S.Obj} (f : K →+* L) (g : L →+* M) :
    map (g.comp f) = (map g).comp (map f)
  emb {K L : S.Obj} {f : K →+* L} : S.good f → IsClosedEmbedding (map f)
  norm {K L : S.Obj} : (K →+* L) → A L →* A K
  norm_proper {K L : S.Obj} {f : K →+* L} : S.good f → IsProperMap (norm f)
  norm_product {K L M : S.Obj} {f : K →+* L} {g : K →+* M}
    [Fintype (Exts f g)] : S.good f → S.good g → g.IsGalois → Exts f g →
    ∀ x, map g (norm f x) = ∏ e : Exts f g, map e.val x
  ρ {K L : S.Obj} (f : GArrow K L) : Act f.base.Gal (A L)
  act {K L : S.Obj} (f : GArrow K L) (g) (x) : ρ f g x = map g.toRingHom x
  descent {K L : S.Obj} (f : GArrow K L) (a) :
    (∀ g, ρ f g a = a) → ∃ b, map f.base b = a
  van {K L : S.Obj} (f : GArrow K L) : VanH1 (ρ f)
  inv {K L : S.Obj} (f : GArrow K L) : H2 (ρ f) →* Multiplicative QZ
  isInv {K L : S.Obj} (f : GArrow K L) : IsInvariant f.base.degree (inv f)
  inv_res {K L K' L' : S.Obj} (f : GArrow K L) (f' : GArrow K' L')
    (i : K →+* K') (j : L →+* L') (sq : j.comp f.base = f'.base.comp i) (he)
    (hi : S.good i) (hj : S.good j) (x) :
    inv f' (H2.map _ _ (f.gal.restrict _ _ _ sq) (map j) he x) =
      inv f x ^ i.degree

attribute [instance] Formation.grp Formation.topo Formation.tg Formation.t2 Formation.sc

end OAI.NumberTheory.Langlands.WeilAtlas

namespace OAI.NumberTheory.Langlands.WeilAtlas.Formation

open Langlands.CFT Langlands.Relative

variable {S : Site} (P : Formation S) {K L M : S.Obj}

@[expose] def u (f : GArrow K L) : H2 (P.ρ f) :=
  invGen f.base.degree (P.inv f)

theorem regular (f : GArrow K L) : Regular (P.ρ f) (P.u f) := by
  have : Finite (H2 (P.ρ f)) := Nat.finite_of_card_ne_zero
    (by rw [(P.isInv f).card f.pos.ne']; exact f.pos.ne')
  refine ⟨P.van f, ((P.isInv f).order_invGen f.pos.ne').trans f.card.symm, fun x => ?_⟩
  exact mem_powers_iff_mem_zpowers.mpr ((P.isInv f).mem_zpowers f.pos.ne' x)

theorem e_res {K' L' : S.Obj} (f : GArrow K L) (f' : GArrow K' L')
    (i : K →+* K') (j : L →+* L') (sq : j.comp f.base = f'.base.comp i) :
    Equivariant (P.ρ f) (P.ρ f') (f.gal.restrict _ _ _ sq) (P.map j) := by
  intro g a
  rw [P.act, P.act, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ← P.comp, ← P.comp]
  exact congrArg (fun r => P.map r a) (RingHom.ext (f.gal.map_restrict _ _ _ sq g))

variable {f : GArrow K L} {b : GArrow M L}

theorem e_sub {a : Arrow K M} (d : Cut f a b) :
    Equivariant (P.ρ f) (P.ρ b) d.sub (.id _) := by
  rw [← P.id]
  exact P.e_res _ _ _ _ d.sq

theorem u_sub {a : Arrow K M} (d : Cut f a b) :
    H2.map _ _ _ _ (P.e_sub d) (P.u f) = P.u b := by
  apply (P.isInv b).injective
  rw [H2.map_congr _ _ (fun _ => rfl) (by rw [P.id]; exact fun _ => rfl)
    (P.e_sub d) (P.e_res _ _ _ _ d.sq)]
  unfold Cut.sub
  rw [P.inv_res _ _ _ _ d.sq _ a.good (S.id _)]
  unfold u
  rw [(P.isInv f).invGen_spec, (P.isInv b).invGen_spec]
  have ha : a.base.degree ≠ 0 := by
    intro h
    exact f.pos.ne' (by rw [d.degree, h, mul_zero])
  rw [d.degree, mul_comm]
  exact congrArg Multiplicative.ofAdd (QZ.nsmul_frac_mul _ _ ha)

private theorem regular_back {G H A : Type} [Group G] [Group H] [CommGroup A]
    {ρ : Act G A} {τ : Act H A} (q : H →* G) (hq : Function.Bijective q)
    (e : Equivariant ρ τ q (.id _)) (u)
    (h : Regular τ (H2.map _ _ _ _ e u)) : Regular ρ u := by
  have d := IsInflation.of_bijective e hq Function.bijective_id
  have : Subsingleton q.ker :=
    ⟨fun x y => Subtype.ext (hq.1 (x.prop.trans y.prop.symm))⟩
  have hi := d.h2_injective (vanH1_subsingleton _)
  refine ⟨vanH1_lower d h.vanH1, ?_, fun x => ?_⟩
  · rw [← orderOf_injective _ hi, h.order, Nat.card_congr (.ofBijective _ hq)]
  · obtain ⟨n, hn⟩ := h.generates (H2.map _ _ _ _ e x)
    exact ⟨n, hi ((map_pow _ _ _).trans hn)⟩

theorem fundamental (f : GArrow K L) : Fundamental (P.ρ f) (P.u f) := by
  intro H _ _ j hj
  obtain ⟨M, a, b, d, hd⟩ := f.fixed j.range
  let e := MonoidHom.ofInjective hj
  let q := e.symm.toMonoidHom.comp (d.sub.codRestrict j.range (fun x => by rw [← hd]; exact ⟨_, rfl⟩))
  have eq (x) : j (q x) = d.sub x := congrArg Subtype.val (e.apply_symm_apply _)
  have bij : Function.Bijective q := by
    refine ⟨fun x y h => d.inj ?_, ?_⟩
    · rw [← eq, ← eq, h]
    · intro y
      obtain ⟨x, hx⟩ := (show j y ∈ d.sub.range from hd.symm ▸ ⟨_, rfl⟩)
      exact ⟨x, hj ((eq x).trans hx)⟩
  have h : Equivariant ((P.ρ f).comp j) (P.ρ b) q (.id _) := by
    intro g x
    rw [MonoidHom.comp_apply, eq]
    exact P.e_sub d g x
  refine regular_back q bij h _ ?_
  rw [H2.map_comp, H2.map_congr _ _ (f := j.comp q) eq (by intro; rfl) _ (P.e_sub d), P.u_sub]
  exact P.regular b

variable {a : GArrow K M}

theorem act_sub {a : Arrow K M} (d : Cut f a b) (g) (x) :
    P.ρ f (d.sub g) x = P.ρ b g x := P.e_sub d g x

theorem inflation (d : Cut f a.toArrow b) :
    IsInflation (P.ρ a) (P.ρ f) d.down (P.map b.base) :=
  ⟨P.e_res _ _ _ _ d.sq', d.down_onto, (P.emb b.good).injective,
    fun x hx => P.descent b x fun g => by
      rw [← P.act_sub d]
      exact hx _ (d.kerMap g).prop⟩

private theorem id_degree (K : Type) [Field K] : (RingHom.id K).degree = 1 := by
  change (algebraMap K K).degree = _
  rw [RingHom.degree_algebraMap]
  simp

theorem compat (d : Cut f a.toArrow b) :
    H2.map _ _ _ _ (P.inflation d).equivariant (P.u a) = P.u f ^ Nat.card d.down.ker := by
  apply (P.isInv f).injective
  rw [d.ker_card]
  unfold Cut.down
  rw [P.inv_res _ _ _ _ d.sq' _ (S.id _) b.good, id_degree, pow_one, map_pow]
  unfold u
  rw [(P.isInv f).invGen_spec, (P.isInv a).invGen_spec, d.degree]
  exact congrArg Multiplicative.ofAdd (QZ.nsmul_frac_mul _ _ b.pos.ne').symm

theorem maps_fixed (f : GArrow K L) (x) (g) :
    P.ρ f g (P.map f.base x) = P.map f.base x := by
  rw [P.act, ← MonoidHom.comp_apply, ← P.comp,
    show g.toRingHom.comp f.base = f.base from RingHom.ext g.fix]

theorem coeff_norm (f : GArrow K L) [Fintype f.base.Gal] (x) :
    coeffNorm (P.ρ f) x = P.map f.base (P.norm f.base x) := by
  let r (g : f.base.Gal) : Exts f.base f.base := ⟨g.toRingHom, RingHom.ext g.fix⟩
  have bij : Function.Bijective r := by
    constructor
    · intro g h he
      exact RingHom.Gal.ext fun y => congrArg (fun e => e.val y) he
    · intro e
      obtain ⟨g, hg⟩ := f.gal.exists_post f.base (.id _) _ rfl e.prop
      exact ⟨g, Subtype.ext (RingHom.ext hg)⟩
  let := Fintype.ofEquiv f.base.Gal (Equiv.ofBijective _ bij)
  rw [P.norm_product f.good f.good f.gal (r 1)]
  exact Fintype.prod_equiv (Equiv.ofBijective _ bij) _ _ (fun g => P.act f g x)

theorem proper_norm (f : GArrow K L) : ProperNorm (P.ρ f) := by
  intro _
  rw [show ⇑(coeffNorm (P.ρ f)) = P.map f.base ∘ P.norm f.base from funext (P.coeff_norm f)]
  exact (P.emb f.good).isProperMap.comp (P.norm_proper f.good)

theorem proper_ker (d : Cut f a.toArrow b) :
    ProperNorm ((P.ρ f).comp d.down.ker.subtype) := by
  intro _
  let := Fintype.ofFinite b.base.Gal
  have h : coeffNorm (P.ρ b) = coeffNorm ((P.ρ f).comp d.down.ker.subtype) :=
    MonoidHom.ext fun x => Fintype.prod_equiv (.ofBijective _ d.kerMap_bij) _ _
      (fun g => (P.act_sub d g x).symm)
  rw [← h]; exact P.proper_norm b

@[expose] def stage (f : GArrow K L) : WeilTower.Stage (AbsGal K) where
  G := f.base.Gal
  q := f.q
  op := by rw [f.ker]; exact f.op
  onto := f.onto
  A := P.A L
  ρ := P.ρ f
  continuous g := by
    rw [show ⇑(P.ρ f g) = P.map g.toRingHom from funext (P.act f g)]
    have hg := (S.comp_iff g.toRingHom f.good).mp (by
      rw [show g.toRingHom.comp _ = f.base from RingHom.ext g.fix]
      exact f.good)
    exact (P.emb hg).continuous
  u := P.u f
  fund := P.fundamental f

@[expose] def step (d : Cut f a.toArrow b) : WeilTower.Step (P.stage a) (P.stage f) where
  f := d.down
  over := d.down_q
  i := P.map b.base
  inf := P.inflation d
  emb := (P.emb b.good).isEmbedding
  norm := @proper_ker S P _ _ _ _ _ _ d
  compat := P.compat d

end OAI.NumberTheory.Langlands.WeilAtlas.Formation
