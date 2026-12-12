module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Site
public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
public import OAI.NumberTheory.Transcendence.Geo.Topos.Geom

/-!
# Extension of the ground field and the valuation site

We have a geometric map along a field extension, by restriction of valuations.
Inverse image on sheaves coming from schemes is ordinary base change.

We parametrize all compatibilities by arbitrary cartesian arrows.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deligne

variable {K L M : Type} [Field K] [Field L] [Field M]
variable {σ : K →+* L} {τ : L →+* M}
variable {X Y : SchFT K} {X' Y' : SchFT L} {X'' : SchFT M}

def valCartEquiv (a : SFT.Cart (Sp.map σ) X' X) (p : ValPt L) :
    X'.pt p.s ≃ X.pt (p.restrict σ).s :=
  a.ptEquiv' (Scheme.pt.ext <| (Sp.map_comp p.base σ).symm)

lemma valCart_comm {a : SFT.Cart (Sp.map σ) X' X} {b : SFT.Cart (Sp.map σ) Y' Y}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (h : a.Comm b f' f) (p : ValPt L) (x : X'.pt p.s) :
    valCartEquiv b p (f'.pt x) = f.pt (valCartEquiv a p x) :=
  Subtype.ext (h.pb.pt_comm x.val).symm

lemma valCart_id (p : ValPt K) (x : X.pt p.s) :
    valCartEquiv ((SFT.Cart.id X).cast Sp.map_id.symm) p x = x :=
  Subtype.ext (Scheme.pt.pt_id x.val)

lemma valCart_comp (a : SFT.Cart (Sp.map σ) X' X) (b : SFT.Cart (Sp.map τ) X'' X')
    (p : ValPt M) (x : X''.pt p.s) :
    valCartEquiv ((b.comp a).cast (Sp.map_comp τ σ).symm) p x =
      valCartEquiv a (p.restrict τ) (valCartEquiv b p x) :=
  Subtype.ext (Scheme.pt.pt_comp b.hom a.hom x.val)

section

variable {S : Site} {A : S.pt → Type*} {B : S.pt → Type*}

/-- Transport along a stalkwise bijection. -/
def transferSheets (a : Sheets A) (e : ∀ p, A p ≃ B p) : Sheets B where
  Good {_} s := a.Good (fun p x => (e p).symm (s p x))
  res f _ h := a.res f h
  exists_good {p} b := by
    obtain ⟨U, x, s, hs, h⟩ := a.exists_good ((e p).symm b)
    exact ⟨U, x, fun q y => e q (s q y), hs.congr fun _ _ => by simp, by simp [h]⟩
  local_eq hs ht p x h := by
    obtain ⟨V, y, i, hy, h⟩ := a.local_eq hs ht x (congrArg (e p).symm h)
    exact ⟨V, y, i, hy, fun q z => (e q).symm.injective (h q z)⟩
  locality h := a.locality h

/-- Equality can be checked by giving common local test sections through
every value. -/
lemma sheets_eq (a b : Sheets A)
    (h : ∀ p (v : A p), ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U),
      a.Good s ∧ b.Good s ∧ s p x = v) :
    a = b := by
  refine Sheets.eq_of_le fun _ s hs => b.locality fun p x => ?_
  obtain ⟨V, y, t, ha, hb, hy⟩ := h p (s p x)
  obtain ⟨W, z, i, j, rfl, rfl⟩ := S.refine_pair x y
  obtain ⟨W', z', k, rfl, he⟩ := a.local_eq (ha.res j) (hs.res i) z hy
  exact ⟨W', z', k ≫ i, S.map_comp ..,
    ((hb.res j).res k).congr fun q x => by simpa using he q x⟩

end

def valOver (σ : K →+* L) (X : SchFT K) :
    Sheets (S := valSite L) (fun p => X.pt (p.restrict σ).s) :=
  transferSheets (valSheets _) (valCartEquiv (X.cart (Sp.map σ)))

lemma valOver_cart (a : SFT.Cart (Sp.map σ) X' X) :
    (valSheets X').Map (valOver σ X) (fun p => valCartEquiv a p) := by
  let b := X.cart (Sp.map σ)
  intro W s hs
  change (valSheets _).Good (fun p z => (valCartEquiv b p).symm (valCartEquiv a p (s p z)))
  refine ((valRepMap (a.iso b).hom).map hs).congr fun p z => ?_
  exact (valCartEquiv b p).eq_symm_apply.mpr
    ((valCart_comm (a.comm_iso b) p (s p z)).trans (SFT.pt_id _))

lemma valOver_inv (a : SFT.Cart (Sp.map σ) X' X) :
    (valOver σ X).Map (valSheets X') (fun p => (valCartEquiv a p).symm) :=
  fun _ _ hs => (valOver_cart a).reflect (fun p => (valCartEquiv a p).injective)
    (hs.congr fun _ _ => (Equiv.apply_symm_apply ..).symm)

lemma valOver_map (σ : K →+* L) (f : X ⟶ Y) :
    (valOver σ X).Map (valOver σ Y) (fun _ => f.pt) := by
  intro W s hs
  let u := Sp.map σ
  refine (valOver_cart (Y.cart u) ((valRepMap (f.baseChange u)).map
    (valOver_inv (X.cart u) hs))).congr fun p z => ?_
  exact (valCart_comm (SFT.comm_baseChange f u) p ((valCartEquiv _ p).symm (s p z))).trans
    (congrArg f.pt (Equiv.apply_symm_apply ..))

/-- The geometric map along a field extension. -/
def valGeom (σ : K →+* L) : Geom (valSite L) (valSite K) where
  pt := ValPt.restrict σ
  over W := valOver σ W.U
  map f := valOver_map σ f.U

lemma valGeom_pull (σ : K →+* L) (X : SchFT K) :
    (valGeom σ).pullSheets (valSheets X) = valOver σ X := by
  refine sheets_eq _ _ fun p x => ?_
  obtain ⟨W, z, f, rfl⟩ := (p.restrict σ).refines.exists_lift X x
  obtain ⟨W', z', s, hs, rfl⟩ := ((valGeom σ).over W).exists_good (p := p) z
  exact ⟨W', z', _, (valGeom σ).pull_good hs (valSheets_good f), valOver_map σ f hs, rfl⟩

/-- Along a cartesian arrow, the corresponding sheaf over L goes isomorphically
to the inverse image. -/
def valCart (a : SFT.Cart (Sp.map σ) X' X) :
    (valSheets X').Hom ((valGeom σ).pullSheets (valSheets X)) :=
  ⟨fun p => valCartEquiv a p, by rw [valGeom_pull]; exact valOver_cart a⟩

def valCartInv (a : SFT.Cart (Sp.map σ) X' X) :
    ((valGeom σ).pullSheets (valSheets X)).Hom (valSheets X') :=
  ⟨fun p => (valCartEquiv a p).symm, by rw [valGeom_pull]; exact valOver_inv a⟩

lemma valGeom_id : Geom.id (valSite K) = valGeom (RingHom.id K) := by
  refine Geom.ext (fun _ => rfl) fun W => ?_
  change ((valSite K).chart W).Map (valOver (RingHom.id K) W.U) (fun _ x => x)
  rewrite [← valSheets_open W]
  exact fun _ _ hs =>
    (valOver_cart ((SFT.Cart.id W.U).cast Sp.map_id.symm) hs).congr fun _ _ => valCart_id ..

lemma valGeom_comp (σ : K →+* L) (τ : L →+* M) :
    valGeom (τ.comp σ) = (valGeom σ).comp (valGeom τ) := by
  refine Geom.ext (fun _ => rfl) fun W U s hs => ?_
  let a := W.U.cart (Sp.map σ)
  let b := (W.U.baseChange (Sp.map σ)).cart (Sp.map τ)
  let c := (b.comp a).cast (Sp.map_comp τ σ).symm
  change ((valGeom τ).pullSheets (valOver σ W.U)).Good s
  refine ((valGeom τ).pull_map (valOver_cart a)
    ((valCart b).map (valOver_inv c hs))).congr fun p x => ?_
  exact (valCart_comp a b p ((valCartEquiv c p).symm (s p x))).symm.trans
    (Equiv.apply_symm_apply (valCartEquiv c p) _)

end OAI.NumberTheory.Transcendence.Deligne
