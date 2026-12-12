module

public import OAI.NumberTheory.Transcendence.Deep.Primitive.ModelSpec
public import OAI.NumberTheory.Transcendence.Deep.Primitive.ModelTower

/-!
# Comparing model tower cochains

Proof of the stalk criterion. Over W, continuity identifies both sides with
cochains on RZ.

Indeed, on v-side we assume Cartesian transitions. So we get a coefficient
system extending to the tip (RZ), just by pulling everything back from the
base pair (`exists_tip`). On y-side we use the same tip sheaf via the
comparison at stages. By the hypothesis at RZ points and continuity of
cohomology, both sides are continuous. So comparison yields an isomorphism
on cohomology after colimit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Cx

variable {I : Type*} [Preorder I] {X : I → Cx} {Y : I → Cx}
variable (f : ∀ ⦃i j⦄, i ≤ j → (X i ⟶ₖ X j))
variable (g : ∀ ⦃i j⦄, i ≤ j → (Y i ⟶ₖ Y j)) (u : ∀ i, X i ⟶ₖ Y i)

/-- Criterion for quasi-isomorphism after colimit. -/
structure QisoOnColim : Prop where
  inj (n : ℤ) {i} (x : (X i).H n) (h : (u i).H n x = 0) :
    ∃ (j : I) (e : i ≤ j), (f e).H n x = 0
  surj (n : ℤ) {i} (y : (Y i).H n) :
    ∃ (j : I) (e : i ≤ j) (x : (X j).H n), (u j).H n x = (g e).H n y

variable {f g u} {L : Cx} {a : ∀ i, X i ⟶ₖ L} {b : ∀ i, Y i ⟶ₖ L}

private lemma Hcomp {A : Cx} {B : Cx} (f : A ⟶ₖ B) (g : B ⟶ₖ L) (n : ℤ) (x) :
    (g.comp f).H n x = g.H n (f.H n x) := by simp

lemma QisoOnColim.of_colim [IsDirectedOrder I]
    (hx : IsHColim f a) (hy : IsHColim g b)
    (comm : ∀ {i j} (e : i ≤ j), (u j).comp (f e) = (g e).comp (u i))
    (fac : ∀ i, (b i).comp (u i) = a i) :
    QisoOnColim f g u where
  inj n i x h := (hx n).eq_zero (by rw [← fac]; simp [h])
  surj n i y := by
    obtain ⟨j, x, hx⟩ := (hx n).surj ((b i).H n y)
    beta_reduce at hx
    rw [← fac, Hcomp] at hx
    obtain ⟨k, h, e, hp⟩ := (hy n).eq_iff.mp hx
    exact ⟨k, e, (f h).H n x, by rw [← Hcomp, comm, Hcomp]; exact hp⟩

lemma QisoOnColim.colim_left (h : QisoOnColim f g u)
    (hy : IsHColim g b)
    (refl : ∀ i, f (le_refl i) = .id _)
    (trans : ∀ {i j k} (d : i ≤ j) (e : j ≤ k), f (d.trans e) = (f e).comp (f d))
    (comm : ∀ {i j} (e : i ≤ j), (u j).comp (f e) = (g e).comp (u i))
    (fac : ∀ i, (b i).comp (u i) = a i) :
    IsHColim f a := by
  intro n
  refine IsDirectLimit.of_add (by simp [refl]) ?_ ?_ ?_ ?_
  · intro i j k d e x; rw [trans d e, Hcomp]
  · intro i j e x
    rw [← fac, ← fac i, Hcomp, Hcomp, ← Hcomp (f e), comm, Hcomp]
    exact (hy n).comm ..
  · intro z
    obtain ⟨i, y, rfl⟩ := (hy n).surj z
    obtain ⟨j, e, x, hx⟩ := h.surj n y
    exact ⟨j, x, by rw [← fac, Hcomp, hx]; exact (hy n).comm ..⟩
  · intro i x hx
    rw [← fac, Hcomp] at hx
    obtain ⟨j, d, hd⟩ := (hy n).eq_zero hx
    obtain ⟨k, e, he⟩ := h.inj n ((f d).H n x) (by rw [← Hcomp, comm, Hcomp]; exact hd)
    exact ⟨k, d.trans e, by rw [trans d e, Hcomp, he]⟩

end Cx

namespace Deep.ArPair.Model

open CategoryTheory Opposite

universe x y z

variable {B k : Type} [CommRing B] [Field k] {ι : B →+* k} (w : ArPt k)

abbrev moveCx (F : (ArPair ι)ᵒᵖ ⥤ Cx) ⦃a b : Model ι w⦄ (h : a ≤ b) :
    F.obj (op a.obj) ⟶ₖ F.obj (op b.obj) := F.map (map h).op

lemma locQiso_of_model {F : (ArPair ι)ᵒᵖ ⥤ Cx} {G : (ArPair ι)ᵒᵖ ⥤ Cx}
    (u : Cx.NatX F G)
    (h : ∀ w, Cx.QisoOnColim (moveCx w F) (moveCx w G) (fun a => u.app (op a.obj))) :
    LocQiso u := by
  constructor
  · intro w P x i y e
    obtain ⟨a, f, hf⟩ := refine_pt P x
    obtain ⟨b, d, hd⟩ := (h w).inj i (i := a) ((F.map f.op).H i y)
      (by rw [← Cx.Hcomp, ← u.naturality, Cx.Hcomp, e, map_zero])
    refine ⟨b.obj, map d ≫ f, b.x, by simp [hf], ?_⟩
    rw [op_comp, F.map_comp]
    exact (Cx.Hcomp ..).trans hd
  · intro w P x i y
    obtain ⟨a, f, hf⟩ := refine_pt P x
    obtain ⟨b, d, z, hz⟩ := (h w).surj i (i := a) ((G.map f.op).H i y)
    refine ⟨b.obj, map d ≫ f, b.x, by simp [hf], z, ?_⟩
    rw [op_comp, G.map_comp]
    exact hz.trans (Cx.Hcomp ..).symm

variable {C : Coeffs.{_, x} (ySites ι)} {D : Coeffs.{_, y} (vSites ι)}

private lemma vColim_stalk {F : CxSh (TopSite (w.Space ι))}
    (t : ∀ a : Model ι w, (D.obj a.obj).Arrow F)
    (tb : ∀ a, (t a).base = (vTower ι w).proj a)
    (tc : ∀ {a b} (h : a ≤ b), (t b).comp (D.map (map h)) = t a)
    (tp : ∀ a, (t a).IsPull) (v : w.Space ι) :
    Cx.IsHColim (L := F.stalk v) (vStep D v) (fun a => (t a).appAt (by rw [tb]; rfl)) :=
  .of_qiso (fun h => (CxSh.Arrow.appAt_comp ..).symm.trans (CxSh.Arrow.congr_appAt (tc h)))
    (fun a => (CxSh.Arrow.qiso_appAt ..).mpr (Cx.Hom.qiso_of_bijective _ (tp a v)))

/-- v-side stalk limit. -/
lemma vColim [SiteTower.Continuity.{1, 0, 1, y, z}]
    {F : CxSh.{_, z} (TopSite (w.Space ι))}
    (t : ∀ a : Model ι w, (D.obj a.obj).Arrow F)
    (tb : ∀ a, (t a).base = (vTower ι w).proj a)
    (tc : ∀ {a b} (h : a ≤ b), (t b).comp (D.map (map h)) = t a)
    (n : ℤ) (bdD : ∀ P, (D.obj P).IsGE n) (bdF : F.IsGE n)
    (tp : ∀ a, (t a).IsPull) :
    Cx.IsHColim (fun _ _ h => (D.map (map h)).rg) (fun a => (t a).rg) := by
  exact (SiteTower.Continuity.continuous (v_coherent ι w)).arrow (fun _ _ h => D.map (map h))
    t (fun _ => rfl) tb (fun a => by rw [map_refl, Coeffs.map_id])
    (fun h e => by rw [map_trans h e, Coeffs.map_comp]) tc n (fun _ => bdD _) bdF
    (vColim_stalk w t tb tc tp)

private lemma exists_tip (n : ℤ) (bdD : ∀ P, (D.obj P).IsGE n)
    (pull : ∀ {P Q} (f : P ⟶ Q), (D.map f).IsPull) :
    ∃ (F : CxSh.{_, y} (TopSite (w.Space ι))) (t : ∀ a : Model ι w, (D.obj a.obj).Arrow F),
      (∀ a, (t a).base = (vTower ι w).proj a) ∧
      (∀ {a b} (h : a ≤ b), (t b).comp (D.map (map h)) = t a) ∧
      F.IsGE n ∧ ∀ a, (t a).IsPull := by
  let g : Geom (TopSite (w.Space ι)) ((vSites ι).obj (base ι)) := ArPt.geom ι (basePt w)
  let k := g.pullCxArrow (D.obj (base ι))
  have e (a : Model ι w) :
      k.base = (D.map a.obj.toBase).base.comp ((vTower ι w).proj a) :=
    ((ArPt.geom_step ι a.x a.obj.toBase.left).trans (congrArg (ArPt.geom ι) (basePt_eq _))).symm
  refine ⟨_, fun a => (pull _).factor k _ (e a), fun _ => rfl, ?_,
    fun v => bdD (base ι) (g v), fun _ => (pull _).isPull_factor _ _ _ (g.isPull_pullCxArrow _)⟩
  intro a b h
  refine (pull a.obj.toBase).cancel ((vTower ι w).step_proj h) ?_
  rw [CxSh.Arrow.comp_assoc, ← Coeffs.map_comp, (isTerminal ι).hom_ext (map h ≫ _) b.obj.toBase,
    CxSh.Arrow.IsPull.factor_comp, CxSh.Arrow.IsPull.factor_comp]

variable {w}

lemma Compares.qisoOnColim {u : C.Arrow D} {hu : u.base = (centers ι).zar} {v : w.Space ι}
    (h : Compares u hu v) :
    Cx.QisoOnColim (yStep C v) (vStep D v) (stalkArrow u hu v) := by
  obtain ⟨_, _, tq, tc, hc⟩ := h
  exact .of_colim hc (.of_qiso tc tq) (stalkArrow_step u hu v) (fun _ => rfl)

theorem Criterion.assemblyStep [SiteTower.Continuity.{0, 0, 1, x, y}]
    [SiteTower.Continuity.{1, 0, 1, y, y}] : Criterion.{x, y, z} where
  locQiso {B k} _ _ {ι C D} u hu n bdC bdD pull stalk := by
    refine locQiso_of_model _ (fun w => ?_)
    obtain ⟨F, t, tb, tc, bdF, tp⟩ := exists_tip w n bdD pull
    have dv := vColim w t tb tc n bdD bdF tp
    let s (a : Model ι w) := (t a).comp (u.app a.obj)
    have sb (a : Model ι w) : (s a).base = (yTower ι w).proj a := by
      rw [CxSh.Arrow.comp_base, tb, ← Coeffs.Arrow.base_app, hu, center_proj]
    refine Cx.QisoOnColim.of_colim ?_ dv
      (fun h => (u.rg.naturality (map h).op).symm)
      (fun a => (CxSh.Arrow.rg_comp (t a) (u.app a.obj)).symm)
    refine (SiteTower.Continuity.continuous (y_coherent ι w)).arrow
      (fun _ _ h => C.map (map h)) s (fun _ => rfl) sb
      (fun _ => by rw [map_refl, Coeffs.map_id]; rfl)
      (fun h e => by rw [map_trans h e, Coeffs.map_comp]; rfl) ?_ n (fun _ => bdC _) bdF ?_
    · intro a b h
      change (s b).comp (C.map (map h)) = s a
      unfold s
      rw [CxSh.Arrow.comp_assoc, ← u.naturality, ← CxSh.Arrow.comp_assoc, tc]
    · intro v
      exact (stalk w v).qisoOnColim.colim_left (vColim_stalk w t tb tc tp v)
        (yStep_refl C v) (yStep_trans C v) (stalkArrow_step u hu v)
        (fun a => (CxSh.Arrow.appAt_comp ..).symm)

end Deep.ArPair.Model
end OAI.NumberTheory.Transcendence
