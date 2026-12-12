module

public import OAI.NumberTheory.Transcendence.Geo.Topos.SiteTower
public import OAI.NumberTheory.Transcendence.Deep.Comonad.Geom

/-!
# A slice criterion

Given a piece `k` over a geometric morphism f : S → T (so a map
V → f*U), we give a sufficient criterion `IsSlice` for it to behave
like an iso on the corresponding slices *including* their points:

* bijection on total points;
* common refinements: for any sub-piece (commutative square with
  k) between charts and any point of the source chart, there's a
  smaller piece between charts, still containing the point, with
  bijective total map.

By taking stalks, a morphism over f which induces bijections on
sections over all these smaller pieces induces bijections on stalks
at points of V. This applies automatically for skyscrapers (with
values matching over V). Thus germs of discontinuous data are
identified too, which shows that section maps over k are bijective
whenever we have such stalk isos.
-/

@[expose] public section

noncomputable section
open Function CategoryTheory

namespace OAI.NumberTheory.Transcendence.Sh.Piece

open Site (G)
variable {S : Site} {T : Site} {f : Geom S T} {U : Sh T} {V : Sh S}
variable {P : Sh T} {Q : Sh S} {P' : Sh T} {Q' : Sh S}
variable {k : Piece f U V}
variable {A : T.pt → Type*} {B : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B}

/-- A sub-piece (refining `k`). -/
def Subpiece (k : Piece f U V) (l : Piece f P Q) : Prop :=
  ∃ (i : P.Hom U) (j : Q.Hom V), ∀ p x, k.app p (j p x) = i _ (l.app p x)

lemma Subpiece.trans {l : Piece f P Q} {m : Piece f P' Q'}
    (h : k.Subpiece l) (g : l.Subpiece m) : k.Subpiece m := by
  obtain ⟨i,j,h⟩ := h
  obtain ⟨s,t,g⟩ := g
  exact ⟨i.comp s, j.comp t, fun p x =>
    (h _ _).trans (congrArg (i _) (g p x))⟩

/-- The slice criterion. -/
structure IsSlice (k : Piece f U V) : Prop where
  bijective : Bijective k.total
  refine (X : T.Obj) (l : (T.yon X).Hom U)
    (J : S.Obj) (m : (S.yon J).Hom V)
    (a : Piece f (T.yon X) (S.yon J))
    (comm : ∀ p j, k.app p (m p j) = l _ (a.app p j))
    (p : S.pt) (j : S.ptOver J p) :
    ∃ (Y : T.Obj) (W : S.Obj)
      (s : (T.yon Y).Hom (T.yon X)) (t : (S.yon W).Hom (S.yon J))
      (b : Piece f (T.yon Y) (S.yon W)) (w : S.ptOver W p),
      Bijective b.total ∧ t p w = j ∧ ∀ q z, a.app q (t q z) = s _ (b.app q z)

lemma IsSlice.subpiece (h : k.IsSlice) {l : Piece f P Q} (hs : k.Subpiece l)
    (hl : Bijective l.total) : l.IsSlice where
  bijective := hl
  refine X i J j m comm := by
    obtain ⟨i',j',e⟩ := hs.trans (show l.Subpiece m from ⟨i,j,comm⟩)
    exact h.refine X i' J j' m e

/-- Action on arbitrary stalk data. -/
def act (k : Piece f U V) (u : ∀ p, A (f p) → B p)
    (s : ∀ p, U p → A p) : ∀ p, V p → B p :=
  fun p x => u p (s _ (k.app p x))

variable {u : ∀ p, A (f p) → B p}

lemma total_surj_forall (hk : Surjective k.total)
    {D : ∀ p, U p → Prop}
    (d : ∀ q z, D (f q) (k.app q z)) (p x) : D p x := by
  obtain ⟨⟨q,z⟩,h⟩ := hk ⟨p,x⟩
  cases h
  exact d q z

lemma injective_act (hk : Surjective k.total)
    (hi : ∀ p, V p → Injective (u p)) : Injective (act (A := A) k u) := by
  intro s t e
  funext p x
  refine total_surj_forall (D := fun p x => s p x = t p x) hk ?_ p x
  exact fun q z => hi q z (congrFun (congrFun e q) z)

lemma surjective_act (hk : Bijective k.total)
    (hs : ∀ p, V p → Surjective (u p)) : Surjective (act (A := A) k u) := by
  intro t
  choose s e using fun (p) (x : V p) => hs p x (t p x)
  obtain ⟨s',rfl'⟩ := (Equiv.piCongrLeft (fun z : U.Total => A z.1)
    (Equiv.ofBijective k.total hk)).symm.surjective (fun z => s z.1 z.2)
  refine ⟨fun p x => s' ⟨p,x⟩, funext fun p => funext fun x => ?_⟩
  change u p (s' (k.total ⟨p,x⟩)) = _
  exact (congrArg (u p) (congrFun rfl' ⟨p,x⟩)).trans (e p x)

lemma bijective_act (hk : Bijective k.total)
    (hu : ∀ p, V p → Bijective (u p)) : Bijective (act (A := A) k u) :=
  ⟨injective_act hk.2 (fun p x => (hu p x).1),
   surjective_act hk (fun p x => (hu p x).2)⟩

def actHom (k : Piece f U V) (hu : (f.pullSheets a).Map b u) (s : U.sheets.Hom a) :
    V.sheets.Hom b :=
  ⟨k.act u s, (hu.comp (f.pull_map s.map)).comp k.map⟩

lemma injective_actHom (hu : (f.pullSheets a).Map b u) (hk : Surjective k.total)
    (hi : ∀ p, V p → Injective (u p)) : Injective (k.actHom hu) :=
  fun _ _ e => Sheets.Hom.ext <| injective_act hk hi (congrArg Sheets.Hom.app e)

/-- Find a square through given germs y, x, also dominated by a
prescribed pointed chart on S. -/
lemma square_at (k : Piece f U V)
    {p : S.pt} (x : V p) (i : P.Hom U) (y : P (f p)) (e : k.app p x = i _ y)
    {W : S.Obj} (w : S.ptOver W p) :
    ∃ (J : S.Obj) (z : S.ptOver J p)
      (j : (S.yon J).Hom V) (l : Piece f P (S.yon J)) (t : J ⟶ W),
      (∀ q z', k.app q (j q z') = i _ (l.app q z')) ∧
      j p z = x ∧ l.app p z = y ∧ S.map t p z = w := by
  obtain ⟨J,z,t,rfl,_,hj,rfl⟩ := V.sheets.exists_good_over w x
  obtain ⟨D,d,m,rfl,_,hl,rfl⟩ := (f.pullSheets P.sheets).exists_good_over z y
  obtain ⟨J',z',n,rfl,g⟩ := (f.pullSheets U.sheets).local_eq
    (k.map (hj.res m)) (f.pull_map i.map hl) d e
  exact ⟨J',z', V.sheets.mkSec _ ((hj.res m).res n),
    .ofMap ((f.pullSheets P.sheets).mkSec _ (hl.res n)), n ≫ m ≫ t,
    g,rfl,rfl,by simp⟩

lemma IsSlice.surjective_of_sections (hk : k.IsSlice)
    (hu : (f.pullSheets a).Map b u)
    (h : ∀ (X : T.Obj) (J : S.Obj) (l : Piece f (T.yon X) (S.yon J)),
      k.Subpiece l → Bijective l.total → Surjective (l.actHom hu))
    (p : S.pt) (x : V p) : Surjective (u p) := by
  intro c
  obtain ⟨D,d,r,hr,rfl⟩ := b.exists_good c
  obtain ⟨X,y,i,hi,e⟩ := U.sheets.exists_good (k.app p x)
  obtain ⟨J,z,j,l,g,e,_,_,rfl⟩ :=
    k.square_at (P := T.yon X) x (U.sheets.mkSec i hi) y e.symm d
  obtain ⟨Y,W,s,t,l',w,bij,rfl,e'⟩ := hk.refine X (U.sheets.mkSec i hi) J j l e p z
  obtain ⟨v,hv⟩ := h Y W l'
    (Subpiece.trans (m := l') (l := l) ⟨U.sheets.mkSec i hi,j,e⟩ ⟨s,t,e'⟩) bij
    ((b.mkSec _ (hr.res g)).comp t)
  exact ⟨v _ (l'.app p w), congrArg (fun r => Sheets.Hom.app r p w) hv⟩

private lemma anchor_pair (a : Sheets A) {q : T.pt} (x : U q) (r s : A q) :
    ∃ (X : T.Obj) (y : T.ptOver X q) (i : (T.yon X).Hom U)
      (r' s' : a.Sec X), i q y = x ∧ r' q y = r ∧ s' q y = s := by
  obtain ⟨_,z,_,hi,rfl⟩ := U.sheets.exists_good x
  obtain ⟨_,z',m,rfl,_,hr,rfl⟩ := a.exists_good_over z r
  obtain ⟨X,y,n,rfl,_,hs,rfl⟩ := a.exists_good_over z' s
  exact ⟨X,y,U.sheets.mkSec _ ((hi.res m).res n),
    a.mkSec _ (hr.res n),a.mkSec _ hs,rfl,rfl,rfl⟩

lemma IsSlice.injective_of_sections (hk : k.IsSlice)
    (hu : (f.pullSheets a).Map b u)
    (h : ∀ (X : T.Obj) (J : S.Obj) (l : Piece f (T.yon X) (S.yon J)),
      k.Subpiece l → Bijective l.total → Injective (l.actHom hu))
    (p : S.pt) (x : V p) : Injective (u p) := by
  intro c d hcd
  obtain ⟨X,y,i,r,s,e,rfl,rfl⟩ := anchor_pair a (U := U) (k.app p x) c d
  obtain ⟨_,⟨w⟩⟩ := S.inhabited p
  obtain ⟨J,z,j,l,_,g,_,rfl,_⟩ := k.square_at x i y e.symm w
  obtain ⟨D,z',m,rfl,h'⟩ := b.local_eq
    ((l.actHom hu r).map (S.chart_good_id J)) ((l.actHom hu s).map (S.chart_good_id J)) z hcd
  obtain ⟨Y,W,n,t,l',w',bij,rfl,e'⟩ := hk.refine X i D
    (j.comp (S.yonMap m)) (l.pre (S.yonMap m)) (fun q _ => g q _) p z'
  change ∀ q z, l.app q (S.map m q (t q z)) = n _ (l'.app q z) at e'
  have eq : r.comp n = s.comp n := by
    apply h Y W l'
      (Subpiece.trans (l := l) ⟨i,j,g⟩ ⟨n,(S.yonMap m).comp t,e'⟩) bij
    refine Sheets.Hom.ext (funext fun q => funext fun z => ?_)
    change u q (r _ (n _ (l'.app q z))) = u q (s _ (n _ (l'.app q z)))
    rw [← e']
    exact h' q _
  erw [e']
  exact congrArg (fun r => Sheets.Hom.app r _ (l'.app p w')) eq

lemma IsSlice.bijective_of_sections (hk : k.IsSlice)
    (hu : (f.pullSheets a).Map b u)
    (h : ∀ (X : T.Obj) (J : S.Obj) (l : Piece f (T.yon X) (S.yon J)),
      k.Subpiece l → Bijective l.total → Bijective (l.actHom hu))
    (p : S.pt) (x : V p) : Bijective (u p) :=
  ⟨hk.injective_of_sections hu (fun _ _ _ s e => (h _ _ _ s e).1) p x,
   hk.surjective_of_sections hu (fun _ _ _ s e => (h _ _ _ s e).2) p x⟩

lemma actHom_gOver (k : Piece f U V) (u : ∀ p, A (f p) → B p) :
    k.actHom (f.sheets_gOver (A := A) u) =
      (G.skyEquiv V.sheets B).symm ∘ k.act u ∘ G.skyEquiv U.sheets A := by
  funext s
  apply (G.skyEquiv V.sheets B).injective
  rw [Function.comp_apply, Equiv.apply_symm_apply]
  funext p x
  exact f.extract_gOver (A := A) u _

lemma IsSlice.injective_gOver (hk : k.IsSlice)
    (hi : ∀ p, V p → Injective (u p)) (p : S.pt) (x : V p) :
    Injective (f.gOver (A := A) (p := p) u) := by
  refine hk.injective_of_sections (f.sheets_gOver _) ?_ p x
  rintro _ _ _ ⟨_,j,_⟩ bij
  rw [actHom_gOver]
  exact (Equiv.injective _).comp
    ((injective_act bij.2 (fun q z => hi q (j q z))).comp (Equiv.injective _))

lemma IsSlice.surjective_gOver (hk : k.IsSlice)
    (hs : ∀ p, V p → Surjective (u p)) (p : S.pt) (x : V p) :
    Surjective (f.gOver (A := A) (p := p) u) := by
  refine hk.surjective_of_sections (f.sheets_gOver _) ?_ p x
  rintro _ _ _ ⟨_,j,_⟩ bij
  rw [actHom_gOver]
  exact (Equiv.surjective _).comp
    ((surjective_act bij (fun q z => hs q (j q z))).comp (Equiv.surjective _))

lemma IsSlice.bijective_gOver (hk : k.IsSlice)
    (hb : ∀ p, V p → Bijective (u p)) (p : S.pt) (x : V p) :
    Bijective (f.gOver (A := A) (p := p) u) :=
  ⟨hk.injective_gOver (fun q z => (hb q z).1) p x,
   hk.surjective_gOver (fun q z => (hb q z).2) p x⟩

lemma IsSlice.map_iff (hk : k.IsSlice)
    (hu : (f.pullSheets a).Map b u)
    (hi : ∀ p, V p → Injective (u p)) (s : ∀ p, U p → A p) :
    U.sheets.Map a s ↔ V.sheets.Map b (k.act u s) := by
  refine ⟨fun hs => (k.actHom hu ⟨s,hs⟩).map, fun ht => ?_⟩
  rw [Sheets.map_iff_coact]
  refine total_surj_forall hk.bijective.2 ?_
  intro p x
  apply hk.injective_gOver hi p x
  rw [← (f.map_pull_iff_coact _ _ _).mp hu, Geom.gOver_map]
  change b.coact p (k.act u s p x) = _
  rw [ht.coact, Geom.gOver, ← Geom.coact_pull, k.map.coact, G.map_map]
  rfl

lemma IsSlice.bijective_actHom (hk : k.IsSlice)
    (hu : (f.pullSheets a).Map b u)
    (hb : ∀ p, V p → Bijective (u p)) :
    Bijective (k.actHom hu) := by
  have hi := fun p x => (hb p x).1
  refine ⟨injective_actHom hu hk.bijective.2 hi, fun t => ?_⟩
  obtain ⟨s,hs⟩ := (bijective_act hk.bijective hb).2 t.app
  exact ⟨⟨s, (hk.map_iff hu hi s).mpr (hs.symm ▸ t.map)⟩, Sheets.Hom.ext hs⟩

end OAI.NumberTheory.Transcendence.Sh.Piece
