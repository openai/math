module

public import OAI.NumberTheory.Transcendence.Deep.Et.Gen
public import OAI.NumberTheory.Transcendence.Geo.Topos.DiagramRG
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohHomotopy

/-!
# Cochain homotopy along generizations

* `Cx.Semi.Prism`: a homotopy in the (dual) semisimplicial sense
  yields a homotopy on total complexes.
* Given an Arrow u of coefficient systems and a transformation τ of
  base into its base, `u.rg` and `(u.along τ).rg` are homotopic.

The latter works with no boundedness assumption. We build a prism
in the Godement resolutions, using iterates of the sky monad:
the ith homotopy inserting a transition at i is `sky` of the
previous one (in one lower degree), unless i=0, in which case
we use the monad multiplication.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Cx.Semi

variable {A : Type*} [AddCommGroup A] {n m : ℕ}

private lemma expand (H : Fin (n+1) → Fin (m+1) → A) :
    (alt fun i => alt (H i)) =
    (alt fun i => H i 0) -
    ((alt fun j => H 0 j.succ) - alt fun i => alt fun j => H i.succ j.succ) :=
  (alt_congr fun i => alt_succ (H i)).trans ((alt_sub ..).trans (congrArg (_ - ·) (alt_succ _)))

lemma prism_identity (H : Fin (n+1) → Fin (n+2) → A) (G : Fin n → Fin (n+1) → A)
    (lo : ∀ i j, j.val ≤ i.val → H i.succ j.castSucc = G i j)
    (mid : ∀ i : Fin n, H i.castSucc i.castSucc.succ = H i.succ i.castSucc.succ)
    (hi : ∀ i j, i.val < j.val → H i.castSucc j.succ = G i j) :
    (alt fun i => alt (H i)) + (alt fun i => alt (G i)) =
      H 0 0 - H (Fin.last _) (Fin.last _) := by
  induction n with
  | zero =>
    rw [alt_nil, add_zero, alt_succ, alt_nil, sub_zero, alt_succ, alt_succ, alt_nil, sub_zero]
    rfl
  | succ n ih =>
    have h := ih (fun i j => H i.succ j.succ) (fun i j => G i.succ j.succ)
      (fun i j e => lo i.succ j.succ (Nat.succ_le_succ e))
      (fun i => mid i.succ)
      (fun i j e => hi i.succ j.succ (Nat.succ_lt_succ e))
    rw [expand H, expand G, alt_succ, alt_succ (fun j => H 0 j.succ)]
    have arith (a x y z u v b : A) (e : u + v = z - b) :
        a - x - (z - y - u) + (x - (y - v)) = a - b := by
      grind
    rw [← alt_congr fun i => lo i 0 (Nat.zero_le _),
      ← alt_congr fun j => hi 0 j.succ (Nat.zero_lt_succ _)]
    erw [← mid 0] at h
    exact arith _ _ _ _ _ _ _ h

variable {X : ℕ → Cx} {Y : ℕ → Cx} {F : Semi X} {G : Semi Y}

/-- Semicosimplicial homotopy (orientation for Tot.s). -/
structure Prism (f g : F.Hom G) where
  app {n : ℕ} (i : Fin (n+1)) : X (n+1) ⟶ₖ Y n
  first (n : ℕ) : (app 0).comp (F.face 0) = f.app n
  last (n : ℕ) : (app (Fin.last _)).comp (F.face (Fin.last _)) = g.app n
  lo {n : ℕ} (i : Fin (n+1)) (j : Fin (n+2)) (h : j.val ≤ i.val) :
    (app i.succ).comp (F.face j.castSucc) = (G.face j).comp (app i)
  mid {n : ℕ} (i : Fin (n+1)) :
    (app i.castSucc).comp (F.face i.castSucc.succ) =
    (app i.succ).comp (F.face i.castSucc.succ)
  hi {n : ℕ} (i : Fin (n+1)) (j : Fin (n+2)) (h : i.val < j.val) :
    (app i.castSucc).comp (F.face j.succ) = (G.face j).comp (app i)

namespace Prism

variable {f g : F.Hom G} (P : Prism f g)

def row : Tower.RowHomotopy f.tower g.tower where
  s n := alt P.app
  zero := by
    rw [tower_d, alt_comp, alt_succ, alt_nil, sub_zero, comp_alt, alt_succ, P.first]
    rw [alt_succ, alt_nil, sub_zero]
    exact congrArg (_ - ·) (P.last 0)
  succ n := by
    rw [eq_sub_iff_add_eq, tower_d, tower_d, alt_comp, comp_alt (alt G.face)]
    simp only [comp_alt, alt_comp]
    rw [prism_identity _ _ P.lo P.mid P.hi, P.first, P.last]
    rfl

def tot : Homotopy f.tot g.tot := P.row.tot

variable {X' : ℕ → Cx} {Y' : ℕ → Cx} {F' : Semi X'} {G' : Semi Y'}
  {f' g' : F'.Hom G'}

lemma natural (P' : Prism f' g') (a : F.Hom F') (b : G.Hom G')
    (h : ∀ (n : ℕ) (i : Fin (n+1)),
      (b.app n).comp (P.app i) = (P'.app i).comp (a.app (n+1)))
    (d : ℤ) (x : F.tot.E d) :
    b.tot.f _ (P.tot.s d x) = P'.tot.s d (a.tot.f d x) := by
  refine Tower.tot_ext fun n => ?_
  simp only [tot, Hom.eval_tot, Tower.RowHomotopy.eval_tot_s]
  rw [Cx.Hom.f_reindex]
  have e : (b.app n).comp (P.row.s n) = (P'.row.s n).comp (a.app (n+1)) := by
    simp only [row, comp_alt, alt_comp, h]
  exact congrArg _ (Cx.Hom.congr_f e _)

end Prism
end Cx.Semi

namespace CxSh

variable {S T R : Site}

def skyMul (A : CxSh S) : A.sky.sky.Hom A.sky :=
  stageMap 0 (extract A.stalk)

lemma skyMul_unit (A : CxSh S) : A.skyMul.comp A.coact.sky = .id A.sky :=
  (stageMap_comp ..).symm.trans (by simp only [extract_coact, stageMap_id])

open Site (G)

lemma unit_skyMul (A : CxSh S) : A.skyMul.comp A.sky.coact = .id A.sky := by
  refine Hom.ext fun p => Cx.Hom.ext fun i x => ?_
  change G.map (fun _ => G.extract) ((G.sheets (fun q => (A.stalk q).E i)).coact p x) = x
  rw [G.coact_sheets]
  exact G.map_extract_dup x

set_option backward.isDefEq.respectTransparency false in
lemma skyMul_naturalityArrow {A : CxSh S} {B : CxSh T} (u : A.Arrow B) :
    B.skyMul.arrow.comp u.sky.sky = u.sky.comp A.skyMul.arrow := by
  refine Arrow.ext ((Geom.comp_id u.base).trans (Geom.id_comp u.base).symm)
    fun p => heq_of_eq (Cx.Hom.ext fun i x => ?_)
  change G.map (fun q => (extract B.stalk q).f i)
      (u.base.gOver (A := fun q => (A.sky.stalk q).E i) (fun q => (u.sky.app q).f i) x) =
    u.base.gOver (A := fun q => (A.stalk q).E i) (fun q => (u.app q).f i)
      (G.map (fun q => (extract A.stalk q).f i) x)
  rw [u.base.map_gOver, u.base.gOver_map]
  congr 1
  exact funext fun q => funext fun _ => Cx.Hom.congr_f (u.extract_sky q) _

namespace Arrow

variable {A : CxSh S} {B : CxSh T} {C : CxSh R}
variable {S' T' : Site} {A' : CxSh S'} {B' : CxSh T'}

lemma along_square (u : A.Arrow B) (u' : A'.Arrow B')
    {f : Geom T S} {f' : Geom T' S'} (τ : f.Trans u.base) (τ' : f'.Trans u'.base)
    (a : A.Arrow A') (b : B.Arrow B')
    (e : b.comp u = u'.comp a)
    (ef : f.comp b.base = a.base.comp f')
    (et : (τ.pre b.base).cast ef (congrArg base e) = τ'.post a.base) :
    b.comp (u.along τ) = (u'.along τ').comp a := by
  rw [comp_along, along_comp_arrow]
  exact along_congr e ef et

lemma along_square_hom {A' : CxSh S} {B' : CxSh T}
    (u : A.Arrow B) (u' : A'.Arrow B') (eu : u'.base = u.base)
    {f : Geom T S} (τ : f.Trans u.base)
    (a : A.Hom A') (b : B.Hom B')
    (e : b.arrow.comp u = u'.comp a.arrow) :
    b.arrow.comp (u.along τ) = (u'.along (τ.cast rfl eu.symm)).comp a.arrow := by
  refine along_square _ _ _ _ _ _ e ((Geom.comp_id _).trans (Geom.id_comp _).symm)
    (Geom.Trans.ext fun p => ?_)
  rw [Geom.Trans.cast_app, Geom.Trans.pre_app, Geom.Trans.post_app, Geom.Trans.cast_app]
  exact (Site.Gen.push_id ..).symm

/-- Kleisli extension. -/
def skyLift (v : A.Arrow B.sky) : A.sky.Arrow B.sky :=
  B.skyMul.arrow.comp v.sky

lemma skyLift_coact (v : A.Arrow B.sky) :
    v.skyLift.comp A.coact.arrow = v := by
  rw [skyLift, comp_assoc, ← coact_naturalityArrow, ← comp_assoc, ← Hom.comp_arrow, unit_skyMul]
  exact id_comp v

lemma skyLift_pre (v : A.Arrow B.sky) (a : C.Arrow A) :
    v.skyLift.comp a.sky = (v.comp a).skyLift :=
  (comp_assoc ..).trans (congrArg _ (step_comp v a 0).symm)

lemma skyLift_post (v : A.Arrow B.sky) (b : B.Arrow C) :
    b.sky.comp v.skyLift = (b.sky.comp v).skyLift := by
  unfold skyLift
  rw [← comp_assoc, ← skyMul_naturalityArrow, comp_assoc]
  exact congrArg _ (step_comp b.sky v 0).symm

lemma skyLift_of_coact (u : A.Arrow B) :
    (B.coact.arrow.comp u).skyLift = u.sky := by
  rw [skyLift]
  simp only [sky, step_comp, ← Hom.arrow_step]
  rw [← comp_assoc, ← Hom.comp_arrow, skyMul_unit]
  exact id_comp _

lemma skyLift_square (v : A.Arrow B.sky) (v' : A'.Arrow B'.sky)
    (a : A.Arrow A') (b : B.Arrow B')
    (e : b.sky.comp v = v'.comp a) :
    b.sky.comp v.skyLift = v'.skyLift.comp a.sky := by
  rw [skyLift_post, skyLift_pre, e]

variable (u : A.Arrow B) {f : Geom T S} (τ : f.Trans u.base)

def bridge : A.sky.sky.Arrow B.sky :=
  (u.sky.along τ).skyLift

lemma bridge_coact :
    (u.bridge τ).comp A.sky.coact.arrow = u.sky.along τ :=
  skyLift_coact _

lemma bridge_sky_coact :
    (u.bridge τ).comp A.coact.sky.arrow = (u.along τ).sky := by
  have e : (u.sky.along τ).comp A.coact.arrow = B.coact.arrow.comp (u.along τ) :=
    (along_square_hom u u.sky rfl τ _ _ (coact_naturalityArrow u)).symm
  rw [bridge, Hom.sky, Hom.arrow_step]
  rw [show A.coact.arrow.step 0 = A.coact.arrow.sky from rfl, skyLift_pre, e, skyLift_of_coact]

def transition {n : ℕ} : Fin (n+1) → (A.step (n+1)).Arrow (B.step n) :=
  Nat.rec
    (motive := fun n => Fin (n+1) → (A.step (n+1)).Arrow (B.step n))
    (fun _ => u.bridge τ)
    (fun n prev => Fin.cases ((u.step n).bridge τ) (fun i => (prev i).sky))
    n

lemma transition_succ {n : ℕ} (i : Fin (n+1)) :
    u.transition τ i.succ = (u.transition τ i).sky := rfl

lemma transition_first (n : ℕ) :
    (u.transition τ 0).comp (A.coface 0).arrow = (u.step n).along τ := by
  rw [coface_zero]
  cases n with
  | zero => exact u.bridge_coact τ
  | succ n => exact (u.step n).bridge_coact τ

set_option backward.isDefEq.respectTransparency false in
lemma transition_tail {n : ℕ} (i : Fin (n+1)) (j : Fin (n+2)) :
    (u.transition τ i.succ).comp (A.coface j.succ).arrow =
      ((u.transition τ i).comp (A.coface j).arrow).sky := by
  rw [transition_succ, coface_succ, Hom.sky, Hom.arrow_step]
  exact (step_comp ..).symm

lemma transition_last (n : ℕ) :
    (u.transition τ (Fin.last n)).comp (A.coface (Fin.last _)).arrow =
      (u.along τ).step n := by
  induction n with
  | zero => exact u.bridge_sky_coact τ
  | succ n ih =>
    exact (u.transition_tail τ (Fin.last n) (Fin.last _)).trans (congrArg sky ih)

lemma transition_mid {n : ℕ} (i : Fin (n+1)) :
    (u.transition τ i.castSucc).comp (A.coface i.castSucc.succ).arrow =
      (u.transition τ i.succ).comp (A.coface i.castSucc.succ).arrow := by
  have front (n : ℕ) :
      (u.transition τ 0).comp (A.coface (Fin.succ (0 : Fin (n+2)))).arrow =
        (u.transition τ (Fin.succ 0)).comp (A.coface (Fin.succ 0)).arrow := by
    rw [transition_tail, transition_first, coface_succ, coface_zero]
    exact (u.step n).bridge_sky_coact τ
  induction n with
  | zero => rw [show i = 0 by omega]; exact front 0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact front _
    | succ i =>
      rw [← Fin.succ_castSucc, transition_tail, transition_tail, ih]

set_option backward.isDefEq.respectTransparency false in
lemma back_tail {n : ℕ} (i : Fin (n+1)) (j : Fin (n+2)) :
    (B.coface j.succ).arrow.comp (u.transition τ i.succ) =
      ((B.coface j).arrow.comp (u.transition τ i)).sky := by
  rw [transition_succ, coface_succ, Hom.sky, Hom.arrow_step]
  exact (step_comp ..).symm

set_option backward.isDefEq.respectTransparency false in
lemma transition_lo {n : ℕ} (i : Fin (n+1)) (j : Fin (n+2)) (h : j.val ≤ i.val) :
    (u.transition τ i.succ).comp (A.coface j.castSucc).arrow =
      (B.coface j).arrow.comp (u.transition τ i) := by
  have front {m : ℕ} (k : Fin (m+1)) :
      (u.transition τ k.succ).comp (A.coface 0).arrow =
        (B.coface 0).arrow.comp (u.transition τ k) := by
    rw [coface_zero, coface_zero, transition_succ, coact_naturalityArrow]
  induction n with
  | zero =>
    have hj : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero (h.trans (by omega)))
    subst j
    exact front _
  | succ n ih =>
    cases j using Fin.cases with
    | zero => exact front _
    | succ j =>
      cases i using Fin.cases with
      | zero => simp at h
      | succ i =>
        rw [← Fin.succ_castSucc, transition_tail, back_tail, ih i j (Nat.le_of_succ_le_succ h)]

lemma along_step_coface {n : ℕ} (j : Fin (n+2)) :
    (B.coface j).arrow.comp ((u.step n).along τ) =
      ((u.step (n+1)).along τ).comp (A.coface j).arrow :=
  along_square_hom (u.step n) (u.step (n+1)) rfl τ _ _ (u.coface j)

set_option backward.isDefEq.respectTransparency false in
private lemma transition_hi_front {n : ℕ} (j : Fin (n+1)) :
    (u.transition τ 0).comp (A.coface j.succ.succ).arrow =
      (B.coface j.succ).arrow.comp (u.transition τ 0) := by
  rw [coface_succ, Hom.sky, Hom.arrow_step]
  symm
  have h := along_step_coface u τ j.succ
  cases n with
  | zero =>
    have hj : j = 0 := by omega
    subst j
    rw [Fin.succ_zero_eq_one, B.coface_one, Hom.sky, Hom.arrow_step] at h ⊢
    exact skyLift_square (u.sky.along τ) (u.sky.sky.along τ) _ _ h
  | succ n =>
    rw [B.coface_succ, Hom.sky, Hom.arrow_step] at h ⊢
    exact skyLift_square ((u.step n).sky.along τ) ((u.step (n+1)).sky.along τ) _ _ h

lemma transition_hi {n : ℕ} (i : Fin (n+1)) (j : Fin (n+2)) (h : i.val < j.val) :
    (u.transition τ i.castSucc).comp (A.coface j.succ).arrow =
      (B.coface j).arrow.comp (u.transition τ i) := by
  induction n with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    cases j using Fin.cases with
    | zero => simp at h
    | succ j => exact transition_hi_front u τ j
  | succ n ih =>
    cases j using Fin.cases with
    | zero => simp at h
    | succ j =>
      cases i using Fin.cases with
      | zero => exact transition_hi_front u τ j
      | succ i =>
        rw [← Fin.succ_castSucc, transition_tail, back_tail, ih i j (Nat.lt_of_succ_lt_succ h)]

lemma step_square (u' : A'.Arrow B') (a : A.Arrow A') (b : B.Arrow B')
    (e : b.comp u = u'.comp a) (n : ℕ) :
    (b.step n).comp (u.step n) = (u'.step n).comp (a.step n) := by
  rw [← step_comp, ← step_comp, e]

lemma transition_natural (u' : A'.Arrow B') {f' : Geom T' S'} (τ' : f'.Trans u'.base)
    (a : A.Arrow A') (b : B.Arrow B')
    (e : b.comp u = u'.comp a)
    (ef : f.comp b.base = a.base.comp f')
    (et : (τ.pre b.base).cast ef (congrArg base e) = τ'.post a.base)
    (n : ℕ) (i : Fin (n+1)) :
    (b.step n).comp (u.transition τ i) = (u'.transition τ' i).comp (a.step (n+1)) := by
  have h (m : ℕ) :
      (b.step m).comp ((u.step m).along τ) = ((u'.step m).along τ').comp (a.step m) :=
    along_square _ _ _ _ _ _ (step_square _ _ _ _ e _) ef et
  induction n with
  | zero =>
    exact skyLift_square (u.sky.along τ) (u'.sky.along τ') a.sky b (h 0)
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      exact skyLift_square ((u.step n).sky.along τ) ((u'.step n).sky.along τ')
        (a.step (n+1)) (b.step n) (h (n+1))
    | succ i =>
      exact step_square _ _ _ _ (ih i) 0

lemma global_along : (u.along τ).global = u.global := by
  refine Cx.Hom.ext fun i s => section_ext fun p _ => ?_
  exact congrArg ((u.app p).f i) (Site.Gen.act_nat (τ.app p) s ())

/-- The semicosimplicial map inducing `rg` on totalizations. -/
def semiRG : (A.cosimp.sec (Sh.const S Unit)).Hom (B.cosimp.sec (Sh.const T Unit)) :=
  u.cosimp.sec (.unit _ _)

lemma semiRG_app (n : ℕ) : u.semiRG.app n = (u.step n).global := rfl

def prism : Cx.Semi.Prism u.semiRG (u.along τ).semiRG where
  app i := (u.transition τ i).global
  first n := (congrArg global (u.transition_first τ n)).trans ((u.step n).global_along τ)
  last n := congrArg global (u.transition_last τ n)
  lo i j e := congrArg global (u.transition_lo τ i j e)
  mid i := congrArg global (u.transition_mid τ i)
  hi i j e := congrArg global (u.transition_hi τ i j e)

lemma unpack_rg :
    (B.cochainUnpack _).comp u.rg = u.semiRG.tot.comp (A.cochainUnpack _) :=
  u.unpack_onCochains _

lemma unpack_rg_f (i x) :
    (B.cochainUnpack _).f i (u.rg.f i x) =
      u.semiRG.tot.f i ((A.cochainUnpack _).f i x) :=
  Cx.Hom.congr_f u.unpack_rg x

def alongHomotopy : Cx.Homotopy u.rg (u.along τ).rg where
  s i := ((B.cochainPack _).f _).comp
    (((u.prism τ).tot.s i).comp ((A.cochainUnpack _).f i))
  s_d h x := by
    apply (B.cochainUnpack_bijective _ _).1
    simp only [AddMonoidHom.comp_apply, map_sub, ← Cx.Hom.comm, Cx.Hom.f_reindex,
      cochainUnpack_pack, unpack_rg_f]
    rw [← map_sub]
    exact (u.prism τ).tot.s_d h _

lemma unpack_alongHomotopy (i x) :
    (B.cochainUnpack _).f _ ((u.alongHomotopy τ).s i x) =
      (u.prism τ).tot.s i ((A.cochainUnpack _).f i x) :=
  cochainUnpack_pack ..

lemma alongHomotopy_natural (u' : A'.Arrow B') {f' : Geom T' S'} (τ' : f'.Trans u'.base)
    (a : A.Arrow A') (b : B.Arrow B')
    (e : b.comp u = u'.comp a)
    (ef : f.comp b.base = a.base.comp f')
    (et : (τ.pre b.base).cast ef (congrArg base e) = τ'.post a.base)
    (i : ℤ) (x : A.Rsections.E i) :
    b.rg.f _ ((u.alongHomotopy τ).s i x) =
      (u'.alongHomotopy τ').s i (a.rg.f i x) := by
  apply (B'.cochainUnpack_bijective _ _).1
  rw [unpack_rg_f, unpack_alongHomotopy, unpack_alongHomotopy, unpack_rg_f]
  exact (u.prism τ).natural (u'.prism τ') a.semiRG b.semiRG
    (fun n j => congrArg global (u.transition_natural τ u' τ' a b e ef et n j)) i _

lemma along_rg_H (i : ℤ) :
    (u.along τ).rg.H i = u.rg.H i :=
  ((u.alongHomotopy τ).H_eq i).symm

end Arrow
end CxSh

/-! ## Diagrams -/

open CategoryTheory Opposite

variable {C : Type*} [Category* C]

namespace Cx.NatX

section

variable {P : C ⥤ Cx} {Q : C ⥤ Cx} {T : C ⥤ Cx}

/-- Version of `Cx.HomotopyF` across universes. -/
@[ext] structure Homotopy (f g : NatX P Q) where
  app (i : C) : Cx.Homotopy (f.app i) (g.app i)
  naturality {i j : C} (u : i ⟶ j) {n : ℤ} (x : (P.obj i).E n) :
    (Q.map u).f _ ((app i).s n x) = (app j).s n ((P.map u).f n x)

namespace Homotopy

variable {f g h : NatX P Q}

def ofEq (e : f = g) : Homotopy f g where
  app i := .ofEq (congrArg (fun k => k.app i) e)
  naturality _ _ _ := by simp

def symm (H : Homotopy f g) : Homotopy g f where
  app i := (H.app i).symm
  naturality _ _ _ := by simp [H.naturality]

def trans (H : Homotopy f g) (K : Homotopy g h) : Homotopy f h where
  app i := (H.app i).trans (K.app i)
  naturality _ _ _ := by simp [H.naturality, K.naturality]

def congr (H : Homotopy f g) {f' g' : NatX P Q} (ef : f = f') (eg : g = g') :
    Homotopy f' g' := ef ▸ eg ▸ H

def whisker (H : Homotopy f g) {D : Type*} [Category* D] (F : D ⥤ C) :
    Homotopy (f.whisker F) (g.whisker F) where
  app i := H.app (F.obj i)
  naturality u _ x := H.naturality (F.map u) x

def pre (H : Homotopy f g) (a : NatX T P) : Homotopy (f.comp a) (g.comp a) where
  app i := (H.app i).pre (a.app i)
  naturality _ _ _ := by simp [H.naturality, naturality_apply]

def post (H : Homotopy f g) (b : NatX Q T) : Homotopy (b.comp f) (b.comp g) where
  app i := (H.app i).post (b.app i)
  naturality _ _ _ := by simp [naturality_apply, H.naturality]

def toPath (H : Homotopy f g) : NatX P (pathF Q) where
  app i := (H.app i).toPath
  naturality u := Cx.Hom.ext fun _ x => fiber.ext
    (prod.ext (f.naturality_apply u x) (g.naturality_apply u x)) (H.naturality u x)

lemma π₁_toPath (H : Homotopy f g) : (ofNatTrans (pathF.π₁ Q)).comp H.toPath = f := rfl

lemma π₂_toPath (H : Homotopy f g) : (ofNatTrans (pathF.π₂ Q)).comp H.toPath = g := rfl

end Homotopy
end

namespace Homotopy

universe u

def ofHomotopyF {P Q : C ⥤ Cx.{u}} {f g : P ⟶ Q} (H : HomotopyF f g) :
    Homotopy (ofNatTrans f) (ofNatTrans g) :=
  ⟨H.app, fun u _ x => (H.naturality u x).symm⟩

def toHomotopyF {P Q : C ⥤ Cx.{u}} {f g : NatX P Q} (H : Homotopy f g) :
    HomotopyF f.toNatTrans g.toNatTrans :=
  ⟨H.app, fun u _ x => (H.naturality u x).symm⟩

variable {P : Cᵒᵖ ⥤ Cx} {Q : Cᵒᵖ ⥤ Cx} {f g : NatX P Q} (H : Homotopy f g)

def cell (A : Cell C) : Cx.Homotopy (A.cohNat f) (A.cohNat g) :=
  ((pathCellHomotopy Q).cell A).pre (A.cohNat H.toPath)

lemma val_cell {n : ℤ} (A : Cell C) (x : (A.coh P).E n) (i p) :
    ((H.cell A).s n x).val i p =
      sign (A.deg i) • (Q.obj _).reindex (add_sub_cancel_right p 1)
        ((H.app (op (A.X i))).s (p+1) (x.val i (p+1))) := rfl

lemma val_cell' {n : ℤ} (A : Cell C) (x : (A.coh P).E n) (i p) :
    ((H.cell A).s n x).val i (p-1) =
      sign (A.deg i) • (H.app (op (A.X i))).s p (x.val i p) :=
  HomotopyF.val_cell' (pathCellHomotopy Q) A ((A.cohNat H.toPath).f n x) i p

lemma cell_naturality {A B : Cell C} (k : A ⟶ B) {n : ℤ} (x : (B.coh P).E n) :
    (H.cell A).s n ((Cell.pull P k).f n x) =
      (Cell.pull Q k).f _ ((H.cell B).s n x) := by
  simp only [cell, Cx.Homotopy.pre_s, AddMonoidHom.comp_apply]
  rw [← HomotopyF.cell_naturality]
  exact congrArg _ (Cx.Hom.congr_f (Cell.cohNat_naturality H.toPath k).symm x)

include H in
lemma cell_H (A : Cell C) (n : ℤ) :
    (A.cohNat f).H n = (A.cohNat g).H n := (H.cell A).H_eq n

end Homotopy
end Cx.NatX

lemma Geom.Trans.cast_eq_iff {S T : Site} {f f' g g' : Geom S T}
    (τ : f.Trans f') (υ : g.Trans g') (e : f = g) (e' : f' = g') :
    τ.cast e e' = υ ↔ τ = υ.cast e.symm e'.symm := by subst g g'; rfl

namespace Coeffs.Arrow

variable {S T : Sites C} {A : Coeffs S} {B : Coeffs T}

def alongHomotopy (u : A.Arrow B) {f : T.Map S} (τ : f.Trans u.base) :
    u.rg.Homotopy (u.along τ).rg where
  app i := (u.app i.unop).alongHomotopy (τ.app i.unop)
  naturality k n x :=
    CxSh.Arrow.alongHomotopy_natural _ (τ.app _) _ (τ.app _)
      (A.map k.unop) (B.map k.unop) (u.naturality k.unop) (f.naturality k.unop).symm
      ((Geom.Trans.cast_eq_iff ..).mpr (τ.naturality k.unop).symm) n x

lemma alongHomotopy_app (u : A.Arrow B) {f : T.Map S} (τ : f.Trans u.base) (i) :
    (u.alongHomotopy τ).app i =
      (u.app i.unop).alongHomotopy (τ.app i.unop) := rfl

lemma cell_along_rg_H (u : A.Arrow B) {f : T.Map S} (τ : f.Trans u.base)
    (X : Cell C) (n : ℤ) :
    (X.cohNat (u.along τ).rg).H n = (X.cohNat u.rg).H n :=
  ((u.alongHomotopy τ).cell_H X n).symm

lemma cell_const_rg_H {K : Cx} {L : Cx} {f g : T.Map S} (τ : f.Trans g) (k : K ⟶ₖ L)
    (X : Cell C) (n : ℤ) :
    (X.cohNat (const f k).rg).H n = (X.cohNat (const g k).rg).H n := by
  rw [← const_along k τ]
  exact cell_along_rg_H ..

end Coeffs.Arrow

end OAI.NumberTheory.Transcendence
