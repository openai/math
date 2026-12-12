module
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Edge
public import OAI.NumberTheory.Transcendence.Geo.Betti.ZigOps
public import OAI.NumberTheory.Transcendence.Geo.TopSite.BaseChange
public import OAI.NumberTheory.Transcendence.Geo.Topos.SkySplit

/-!
# Singular-cohomology wrappers for action on a direct image

`Rf` abbreviates `R f_* A` for a continuous map f and constant
coefficient A. Here we specialize the functoriality in f, the Leray
isomorphism, and proper base change, using the Betti comparison.

Used for kernel control / invariant cycles in the abelian family argument.
-/

@[expose] public section
noncomputable section
open Function
namespace OAI.NumberTheory.Transcendence.Betti

variable {X Y X' Y' Z Z' : Type}
  [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace X'] [TopologicalSpace Y']
  [TopologicalSpace Z] [TopologicalSpace Z']
  {A : Type} [AddCommGroup A] {i : ℤ}

abbrev Rf (f : C(X,Y)) (A : Type) [AddCommGroup A] :=
  (TopSite.map f).Rpush (.const (TopSite X) (Cx.single 0 A))

namespace Rf

variable {f : C(X,Y)} {g : C(X',Y')}

abbrev coeff (X : Type) [TopologicalSpace X] (A : Type) [AddCommGroup A] :=
  CxSh.const (TopSite X) (Cx.single 0 A)

abbrev arrow (j : C(X',X)) (A : Type) [AddCommGroup A] :
    (coeff X A).Arrow (coeff X' A) :=
  .const (TopSite.map j) (.id _)

lemma bound : (coeff X A).BoundedBelow :=
  ⟨0, fun _ => Cx.single.isGE⟩

lemma boundedBelow : (Rf f A).BoundedBelow := bound.Rpush _

section
variable (A) (b : Geom (TopSite Y') (TopSite Y))
  {j : C(X',X)}

lemma sq (w : ∀ x, f (j x) = b (g x)) :
    b.comp (TopSite.map g) = (TopSite.map f).comp (arrow j A).base :=
  TopSite.geom_ext (fun x => (w x).symm)

@[implicit_reducible] def map (w : ∀ x, f (j x) = b (g x)) : (Rf f A).Arrow (Rf g A) :=
  (arrow j A).Rpush _ _ _ (sq A b w)

end

def into (f : C(X,Y)) (A : Type) [AddCommGroup A] (i : ℤ) :
    cohom A X i →+ (Rf f A).Rsections.H i :=
  (((TopSite.map f).leray _).H i).comp (betSh A X i)

lemma into_bijective (hr : BettiRegular X) : Bijective (into f A i) :=
  ((TopSite.map f).leray_qiso bound i).comp hr.bijective_betSh

lemma map_into (b : Geom (TopSite Y') (TopSite Y)) {j : C(X',X)}
    (w : ∀ x, f (j x) = b (g x))
    (hr : BettiRegular X) (hr' : BettiRegular X') (x : cohom A X i) :
    (map A b w).rg.H i (into f A i x) =
      into g A i ((pull A j).H i x) := by
  have e : betSh _ _ _ ((pull A j).H i x) =
      (arrow j A).rg.H i (betSh _ _ _ x) :=
    (hr'.betSh_eq ..).mpr ((hr.zig_betSh x).pull j)
  unfold into
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, e]
  exact Cx.Hom.H_square ((arrow j A).leray (sq _ _ w)) i _

section
variable {p : Y} {t : C(Z,X)}

def basePath (A : Type) [AddCommGroup A] (h : ∀ z, f (t z) = p) :
    (Geom.constPt (TopSite Z) p).Trans ((TopSite.map f).comp (arrow t A).base) :=
  .ofEq (TopSite.geom_ext (fun z => (h z).symm))

def toSpace (A : Type) [AddCommGroup A] (h : ∀ z, f (t z) = p) :
    (Rf f A).stalk p ⟶ₖ (coeff Z A).Rsections :=
  (arrow t A).RpushFiber _ _ (basePath A h)

lemma toSpace_global (h : ∀ z, f (t z) = p) :
    (toSpace A h).comp ((TopSite.map f).toStalk (coeff X A) p) =
      (arrow t A).rg :=
  (arrow t A).RpushFiber_global ..

lemma toSpace_qiso (h : ∀ z, f (t z) = p)
    (hf : IsProperMap f) (hf' : IsSeparatedMap f)
    (ht : TopCart t (fun _ => ()) f (fun _ => p)) :
    (toSpace A h).Qiso :=
  (arrow t A).qiso_RpushFiber (f := TopSite.map f) p ht hf hf' bound bound
    (fun _ => Cx.Hom.qiso_id) (basePath A h)

lemma toSpace_post (h : ∀ z, f (t z) = p)
    {t' : C(Z',X)} (h' : ∀ z, f (t' z) = p)
    (v : C(Z',Z)) (e : ∀ z, t (v z) = t' z) :
    (arrow v A).rg.comp (toSpace A h) = toSpace A h' := by
  let τ : (Geom.constPt (TopSite Z') p).Trans
      ((TopSite.map f).comp ((arrow t A).base.comp (arrow v A).base)) :=
    .ofEq (TopSite.geom_ext fun z => (h (v z)).symm)
  unfold toSpace
  refine ((arrow t A).RpushFiber_post _ _ _ _ τ
    (fun _ => Subsingleton.elim ..)).trans ?_
  exact CxSh.Arrow.RpushFiber_congr
    (CxSh.Arrow.ext (TopSite.geom_ext e) (fun _ => .refl _))
    (Subsingleton.elim ..)

lemma toSpace_map (b : Geom (TopSite Y') (TopSite Y)) {j : C(X',X)}
    (w : ∀ x, f (j x) = b (g x))
    {q : Y'} (h : ∀ z, f (t z) = b q)
    {u : C(Z,X')} (r : ∀ z, g (u z) = q) (e : ∀ z, j (u z) = t z) :
    (toSpace A r).comp ((map A b w).app q) = toSpace A h := by
  let τ : (Geom.constPt (TopSite Z) (b q)).Trans
      ((TopSite.map f).comp ((arrow j A).base.comp (arrow u A).base)) :=
    .ofEq (TopSite.geom_ext fun z => ((congrArg f (e z)).trans (h z)).symm)
  unfold toSpace
  refine ((arrow u A).RpushFiber_Rpush _ _ _ _ (sq A b w) _ _ τ
    (Subsingleton.elim ..)).trans ?_
  exact CxSh.Arrow.RpushFiber_congr
    (CxSh.Arrow.ext (TopSite.geom_ext e) (fun _ => .refl _))
    (Subsingleton.elim ..)

def sample (A : Type) [AddCommGroup A] (h : ∀ z, f (t z) = p) (i : ℤ) :
    ((Rf f A).stalk p).H i →+ cohom A Z i :=
  (shBet _ _ _).comp ((toSpace A h).H i)

lemma sample_post (h : ∀ z, f (t z) = p)
    {t' : C(Z',X)} (h' : ∀ z, f (t' z) = p)
    (v : C(Z',Z)) (e : ∀ z, t (v z) = t' z)
    (hr : BettiRegular Z) (hr' : BettiRegular Z')
    (x : ((Rf f A).stalk p).H i) :
    (pull A v).H i (sample A h i x) = sample A h' i x := by
  symm
  unfold sample
  rw [AddMonoidHom.comp_apply, ← toSpace_post h h' v e, Cx.Hom.comp_H]
  exact (hr'.shBet_eq ..).mpr ((hr.zig_shBet _).pull v)

lemma sample_bijective (h : ∀ z, f (t z) = p)
    (hf : IsProperMap f) (hf' : IsSeparatedMap f)
    (ht : TopCart t (fun _ => ()) f (fun _ => p))
    (hr : BettiRegular Z) :
    Bijective (sample A h i) :=
  hr.bijective_shBet.comp (toSpace_qiso h hf hf' ht i)

lemma sample_map (b : Geom (TopSite Y') (TopSite Y)) {j : C(X',X)}
    (w : ∀ x, f (j x) = b (g x))
    {q : Y'} (h : ∀ z, f (t z) = b q)
    {u : C(Z,X')} (r : ∀ z, g (u z) = q) (e : ∀ z, j (u z) = t z)
    (x : ((Rf f A).stalk (b q)).H i) :
    sample A r i (((map A b w).app q).H i x) = sample A h i x := by
  unfold sample
  rw [← toSpace_map b w h r e, Cx.Hom.comp_H]
  rfl

end

section Endo

variable {j : C(X,X)}

def endo (A : Type) [AddCommGroup A] (w : ∀ x, f (j x) = f x) :
    (Rf f A).Hom (Rf f A) :=
  (map A (.id _) (g := f) (j := j) w).vertical rfl

lemma endo_into (w : ∀ x, f (j x) = f x)
    (hr : BettiRegular X) (x : cohom A X i) :
    (endo A w).rg.H i (into f A i x) = into f A i ((pull A j).H i x) := by
  rw [← CxSh.Hom.rg_arrow, endo, CxSh.Arrow.arrow_vertical]
  exact map_into (.id _) w hr hr x

lemma sample_endo (w : ∀ x, f (j x) = f x)
    {p : Y} {t : C(Z,X)} (h : ∀ z, f (t z) = p)
    (v : C(Z,Z)) (e : ∀ z, t (v z) = j (t z))
    (hr : BettiRegular Z)
    (x : ((Rf f A).stalk p).H i) :
    sample A h i (((endo A w).app p).H i x) = (pull A v).H i (sample A h i x) := by
  have h' : ∀ z, f ((j.comp t) z) = p := fun z => (w _).trans (h z)
  rw [sample_post h h' v e hr hr]
  exact sample_map (.id _) w h' h (fun _ => rfl) x

end Endo


lemma _root_.OAI.NumberTheory.Transcendence.Geom.edge_leray
    {S T : Site} (f : Geom S T) (M : CxSh S) (p : T.pt)
    (x : M.Rsections.H i) :
    (f.Rpush M).edge i ((f.leray M).H i x) p () =
      (f.toStalk M p).H i x := by
  have w : ((f.Rpush M).coEdge _ _ ()).comp (f.leray M) = f.toStalk M p := by
    change (((f.Rpush M).stalkRetraction p).comp
      ((f.Rpush M).god.globalEval p)).comp _ = _
    rw [Cx.Hom.comp_assoc, f.globalEval_leray, ← Cx.Hom.comp_assoc,
      CxSh.stalkRetraction_augment]
    rfl
  rw [← w, Cx.Hom.comp_H]
  rfl

def signal (f : C(X,Y)) (A : Type) [AddCommGroup A] (i : ℤ) :
    cohom A X i →+ ((Rf f A).H i).Sections :=
  ((Rf f A).edge i).comp (into f A i)

lemma sample_signal {p : Y} {t : C(Z,X)} (h : ∀ z, f (t z) = p)
    (hr : BettiRegular X) (hz : BettiRegular Z)
    (x : cohom A X i) :
    sample A h i (signal f A i x p ()) = (pull A t).H i x := by
  rw [sample, AddMonoidHom.comp_apply, signal, AddMonoidHom.comp_apply,
    into, AddMonoidHom.comp_apply, Geom.edge_leray, ← AddMonoidHom.comp_apply
      ((toSpace A h).H i), ← Cx.Hom.comp_H, toSpace_global]
  exact (hz.shBet_eq ..).mpr ((hr.zig_betSh _).pull t)

section Pencil
variable {j : C(X,X)} (w : ∀ x, f (j x) = f x) (n : ℤ)

def pencil (A : Type) [AddCommGroup A] (w : ∀ x, f (j x) = f x) (n : ℤ) :
    (Rf f A).Hom (Rf f A) :=
  endo A w - n • .id _

lemma pencil_into (hr : BettiRegular X) (x : cohom A X i) :
    (pencil A w n).rg.H i (into f A i x) =
      into f A i ((pull A j).H i x - n • x) := by
  have q : (pencil A w n).rg.H i =
      (endo A w).rg.H i - n • (CxSh.Hom.id _).rg.H i := by
    let a := (Cx.Hom.HAdd _ _ i).comp (CxSh.Hom.rgAdd (A := Rf f A) (B := Rf f A))
    have z : a (endo A w - n • .id _) = a (endo A w) - n • a (.id _) := by
      rw [map_sub, map_zsmul]
    simp only [a, AddMonoidHom.comp_apply, Cx.Hom.HAdd_apply] at z
    exact z
  rw [q, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply,
    CxSh.Hom.rg_id, Cx.Hom.id_H, endo_into _ hr, map_sub, map_zsmul]
  rfl

lemma sample_pencil {p : Y} {t : C(Z,X)} (h : ∀ z, f (t z) = p)
    (v : C(Z,Z)) (e : ∀ z, t (v z) = j (t z))
    (hz : BettiRegular Z) (x : ((Rf f A).stalk p).H i) :
    sample A h i (((pencil A w n).app p).H i x) =
      (pull A v).H i (sample A h i x) - n • sample A h i x := by
  have q : ((pencil A w n).app p).H i =
      ((endo A w).app p).H i - n • ((CxSh.Hom.id _).app p).H i := by
    let a := (Cx.Hom.HAdd _ _ i).comp (CxSh.Hom.appAdd (A := Rf f A) (B := Rf f A) p)
    have z : a (endo A w - n • .id _) = a (endo A w) - n • a (.id _) := by
      rw [map_sub, map_zsmul]
    simp only [a, AddMonoidHom.comp_apply, Cx.Hom.HAdd_apply] at z
    exact z
  rw [q, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply,
    CxSh.Hom.id_app, Cx.Hom.id_H, map_sub, map_zsmul, sample_endo w h v e hz]
  rfl

lemma pencil_bijective {p : Y} {t : C(Z,X)}
    (hf : IsProperMap f) (hf' : IsSeparatedMap f)
    (ht : TopCart t (fun _ => ()) f (fun _ => p))
    (v : C(Z,Z)) (e : ∀ z, t (v z) = j (t z))
    (hz : BettiRegular Z)
    (hb : Bijective (fun x => (pull A v).H i x - n • x)) :
    Bijective (((pencil A w n).app p).H i) := by
  have h := sample_bijective (A := A) (i := i) ht.comm hf hf' ht hz
  refine (h.of_comp_iff' _).mp ?_
  have eq : (sample A ht.comm i) ∘ (((pencil A w n).app p).H i) =
      (fun x => (pull A v).H i x - n • x) ∘ (sample A ht.comm i) :=
    funext (sample_pencil w n ht.comm v e hz)
  rw [eq]
  exact hb.comp h

end Pencil
end Rf

open Rf

/-- If an endomorphism over Y excludes the eigenvalue n on the fibers
below degree i (invertibility of the pencil), then n-eigenvectors in
degree i on total cohomology are detected on fibers. -/
lemma eigen_zero (hr : BettiRegular X)
    (f : C(X,Y)) (hf : IsProperMap f) (j : C(X,X)) (w : ∀ x, f (j x) = f x)
    (n : ℤ) (x : cohom A X i) (hx : (pull A j).H i x = n • x)
    (fiber : ∀ p : Y, ∃ (Z : Type) (_ : TopologicalSpace Z),
      BettiRegular Z ∧ ∃ t : C(Z,X),
        TopCart t (fun _ => ()) f (fun _ => p) ∧
        (pull A t).H i x = 0 ∧
        ∃ v : C(Z,Z), (∀ z, t (v z) = j (t z)) ∧
          ∀ d, d < i → Bijective (fun y => (pull A v).H d y - n • y)) :
    x = 0 := by
  have : T2Space X := hr.t2
  have hf' := T2Space.isSeparatedMap f
  apply (into_bijective (f := f) hr).1
  rw [map_zero]
  refine (pencil A w n).zero_of_edge_zero ?_ _ ?_ ?_
  · intro p d hd
    obtain ⟨Z, _, hz, t, ht, _, v, e, hv⟩ := fiber p
    exact pencil_bijective w n hf hf' ht v e hz (hv d hd)
  · rw [pencil_into w n hr, hx, sub_self, map_zero]
  · intro p
    obtain ⟨Z, _, hz, t, ht, he, _⟩ := fiber p
    change signal f A i x p () = 0
    apply (sample_bijective ht.comm hf hf' ht hz).1
    rw [map_zero, sample_signal ht.comm hr hz, he]

/-- A fiber presented as compact model Z yields a cartesian square. -/
lemma fiber_cart_of_bijOn {f : C(X,Y)} [T2Space X] [CompactSpace Z]
    {p : Y} {t : C(Z,X)} (h : Set.BijOn t Set.univ (f ⁻¹' {p})) :
    TopCart t (fun _ => ()) f (fun _ => p) := by
  refine ⟨fun z => h.mapsTo (Set.mem_univ z), ?_, ?_, f.continuous, continuous_const⟩
  · exact ((t.continuous.prodMk continuous_const).isClosedEmbedding
      (fun _ _ e => h.injOn (Set.mem_univ _) (Set.mem_univ _) (congrArg Prod.fst e))).isEmbedding
  · rintro x _ hx
    obtain ⟨z, _, rfl⟩ := h.surjOn (show x ∈ f ⁻¹' {p} from hx)
    exact ⟨z,rfl,rfl⟩

namespace Rf
variable {f : C(X,Y)} [CompactSpace Z]

lemma regAt_patch (hf : IsProperMap f) (hf' : IsSeparatedMap f)
    (hy : BettiRegular Y) (hz : BettiRegular Z)
    {p : Y} {U : Set Y} (ho : IsOpen U) (hp : p ∈ U)
    (t : U → C(Z,X)) (hc : Continuous (fun r : U × Z => t r.1 r.2))
    (ht : ∀ q : U, TopCart (t q) (fun _ => ()) f (fun _ => q.1))
    (x : cohom A Z i) (s : ∀ q : Y, ((Rf f A).stalk q).H i)
    (he : ∀ q : U, sample A (ht q).comm i (s q.1) = x) :
    ((Rf f A).H i).sheets.RegAt p s := by
  let b := TopSite.map (TopSite.val U)
  let g : C(U × Z,U) := .fst
  let j : C(U × Z,X) := ⟨_, hc⟩
  have w (r) : f (j r) = b (g r) := (ht r.1).comm r.2
  have hr := (hy.isOpen ho).prod hz
  have : T2Space (U × Z) := hr.t2
  let d := signal g A i ((pull A .snd).H i x)
  let m := (map A b w).H i
  have km (q : U) : Injective (m.app q) ∧ m.app q (s (TopSite.val U q)) = d q () := by
    let v : C(Z,U × Z) := (ContinuousMap.const Z q).prodMk (.id _)
    have cv : TopCart v (fun _ => ()) g (fun _ => q) :=
      fiber_cart_of_bijOn ⟨fun _ _ => Set.mem_singleton _, fun _ _ _ _ e => congrArg Prod.snd e,
        fun r h => ⟨r.2, Set.mem_univ _, Prod.ext (Eq.symm h) rfl⟩⟩
    have hd (a) : sample A cv.comm i (m.app q a) = sample A (ht q).comm i a :=
      sample_map b w (ht q).comm cv.comm (fun _ => rfl) a
    constructor
    · intro x₁ x₂ e
      apply (sample_bijective (ht q).comm hf hf' (ht q) hz).1
      rw [← hd, ← hd, e]
    apply (sample_bijective cv.comm isProperMap_fst_of_compactSpace
        (T2Space.isSeparatedMap g) cv hz).1
    unfold d
    rw [hd, sample_signal cv.comm hr hz, ← AddMonoidHom.comp_apply,
      ← Cx.Hom.comp_H, ← pull_comp, show ContinuousMap.snd.comp v = .id _ from rfl,
      pull_id, Cx.Hom.id_H]
    exact he q
  refine Sheets.regAt_of_pull (TopSite.val U) ⟨p,hp⟩ (ho.isOpenMap_subtype_val.nhds_le _) ?_
  refine m.map.reflect_regAt (Filter.Eventually.of_forall fun q => (km q).1) ?_
  rw [funext (fun q => (km q).2)]
  exact d.isGlobal.regAt _

end Rf

/-- Eigenvector lifting along a proper family f whose fibers are modeled
on Z (via a family of markings P). If a fiber cohomology class is invariant
under transitions and is an eigenvector with eigenvalue excluded in all lower
degrees, then it comes from a class on total cohomology. -/
lemma eigen_lift
    (hx : BettiRegular X) (hy : BettiRegular Y) (hz : BettiRegular Z)
    [CompactSpace Z]
    (f : C(X,Y)) (hf : IsProperMap f)
    (j : C(X,X)) (w : ∀ x, f (j x) = f x)
    (v : C(Z,Z)) (n : ℤ)
    (hb : ∀ d, d < i → Bijective (fun y => (pull A v).H d y - n • y))
    (x : cohom A Z i) (he : (pull A v).H i x = n • x)
    (P : Y → C(Z,X) → Prop)
    (fiber : ∀ p t, P p t → TopCart t (fun _ => ()) f (fun _ => p))
    (comm : ∀ p t, P p t → ∀ z, t (v z) = j (t z))
    (transition : ∀ p t t', P p t → P p t' →
      ∃ e : C(Z,Z), (∀ z, t (e z) = t' z) ∧ (pull A e).H i x = x)
    (cover : ∀ p, ∃ U : Set Y, IsOpen U ∧ p ∈ U ∧ ∃ t : U → C(Z,X),
      (∀ q : U, P q (t q)) ∧ Continuous (fun r : U × Z => t r.1 r.2)) :
    ∃ y : cohom A X i, ∀ p t, P p t → (pull A t).H i y = x := by
  have : T2Space X := hx.t2
  have hf' := T2Space.isSeparatedMap f
  have all (p : Y) : ∃ t, P p t := by
    obtain ⟨U, _, hp, t, ht, _⟩ := cover p
    exact ⟨_, ht ⟨p,hp⟩⟩
  have exists_s (p : Y) : ∃ s : ((Rf f A).stalk p).H i,
      ∀ t (ht : P p t), sample A (fiber p t ht).comm i s = x := by
    obtain ⟨t, ht⟩ := all p
    have h := fiber p t ht
    obtain ⟨s, hs⟩ := (sample_bijective h.comm hf hf' h hz).2 x
    refine ⟨s, fun t' ht' => ?_⟩
    obtain ⟨e, e1, e2⟩ := transition p t t' ht ht'
    rw [← sample_post h.comm _ e e1 hz hz, hs, e2]
  choose s hs using exists_s
  have hsg : ((Rf f A).H i).sheets.Global s := by
    refine Sheets.global_iff_regAt.mpr fun p => ?_
    obtain ⟨U, ho, hp, t, ht, hc⟩ := cover p
    exact regAt_patch hf hf' hy hz ho hp t hc (fun q => fiber _ _ (ht q)) x s
      (fun q => hs _ _ (ht q))
  let sg := ((Rf f A).H i).sheets.mkGlobal s hsg
  have sl (p : Y) : ((pencil A w n).app p).H i (sg p ()) =
      (Rf f A).edge i 0 p () := by
    obtain ⟨t, ht⟩ := all p
    have h := fiber p t ht
    rw [map_zero]
    change ((pencil A w n).app p).H i (s p) = 0
    apply (sample_bijective h.comm hf hf' h hz).1
    rw [sample_pencil w n h.comm v (comm p t ht) hz, hs p t ht, he, sub_self, map_zero]
  have low (p : Y) (d : ℤ) (hd : d < i) : Bijective (((pencil A w n).app p).H d) := by
    obtain ⟨t, ht⟩ := all p
    exact pencil_bijective w n hf hf' (fiber p t ht) v (comm p t ht) hz (hb d hd)
  obtain ⟨a, ha, _⟩ := ((pencil A w n).edge_lift low sg 0 sl).exists
  obtain ⟨y, rfl⟩ := (into_bijective hx).2 a
  have sy : signal f A i y = sg := ha
  exact ⟨y, fun p t ht => by
    rw [← sample_signal (fiber p t ht).comm hx hz, sy]
    exact hs p t ht⟩

end OAI.NumberTheory.Transcendence.Betti
