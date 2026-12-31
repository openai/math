module

public import OAI.NumberTheory.Langlands.LatticeModifications.Two.Tower
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
public import OAI.NumberTheory.Langlands.AG.QC.PushDefs
public import OAI.NumberTheory.Langlands.AG.SpaceBaseChange
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.PushMapAt
import OAI.NumberTheory.Langlands.HasRank.Away
import Mathlib.RingTheory.AdjoinRoot
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-!
# Rotation tools: simultaneous roots and finite free maps
-/

@[expose] public section
noncomputable section
open CategoryTheory Function
namespace OAI.NumberTheory.Langlands.LatticeModifications.Two
open AG Space

variable {k : Type} [Field k] {A B C : CommAlgCat.{0} k}
    {q n i j : ℕ}
    {ι : Type} {m d : ℕ}

namespace Root

def Degree (f : A ⟶ B) (d : ℕ) : Prop :=
  letI := f.hom.toRingHom.toAlgebra
  Nonempty (Module.Basis (Fin d) A B)

lemma degree_id : Degree (𝟙 A) 1 :=
  ⟨Module.Basis.singleton _ _⟩

lemma Degree.comp {f : A ⟶ B} {g : B ⟶ C} (h : Degree f m) (i : Degree g n) :
    Degree (f ≫ g) (m*n) := by
  let := f.hom.toRingHom.toAlgebra
  let := g.hom.toRingHom.toAlgebra
  let := (f ≫ g).hom.toRingHom.toAlgebra
  have : IsScalarTower A B C := .of_algebraMap_eq (fun _ => rfl)
  obtain ⟨a⟩ := h
  obtain ⟨b⟩ := i
  exact ⟨(a.smulTower b).reindex finProdFinEquiv⟩

private lemma one (hq : q ≠ 0) (a : A) :
    ∃ B : CommAlgCat.{0} k, ∃ f : A ⟶ B, ∃ b : B, Degree f q ∧ b ^ q = f a ∧
      ∀ {C : CommAlgCat.{0} k} (g : A ⟶ C) (x : C), x ^ q = g a →
        ∃! h : B ⟶ C, f ≫ h = g ∧ h b = x := by
  cases subsingleton_or_nontrivial A

  · refine ⟨_,𝟙 A,0,?_,Subsingleton.elim .., ?_⟩
    · exact ⟨Module.Basis.ofEquivFun
        (LinearEquiv.ofSubsingleton A (Fin q → A) : A ≃ₗ[A] Fin q → A)⟩
    · intro C g x _
      have : Subsingleton C := (subsingleton_iff_zero_eq_one).mp (by
        rw [← map_zero g.hom, ← map_one g.hom, Subsingleton.elim (0 : A) 1])
      exact ⟨g,⟨rfl,Subsingleton.elim ..⟩,fun _ h => h.1⟩
  let P := Polynomial.X ^ q - Polynomial.C a
  let B := AdjoinRoot P
  let f := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B)
  refine ⟨_,f,AdjoinRoot.root P,?_,?_,?_⟩
  · have h : P.Monic := Polynomial.monic_X_pow_sub_C _ hq
    have e : P.natDegree = q := Polynomial.natDegree_X_pow_sub_C
    change letI := (algebraMap A B).toAlgebra; Nonempty (Module.Basis (Fin q) A B)
    rw [toAlgebra_algebraMap]
    exact ⟨(AdjoinRoot.powerBasisAux' h).reindex (finCongr e)⟩
  · have e := AdjoinRoot.eval₂_root P
    dsimp only [P] at e
    rw [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C,
      sub_eq_zero] at e
    exact e
  · intro C g x hx
    have e : P.eval₂ g.hom.toRingHom x = 0 := by
      dsimp only [P]
      rw [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C,
        sub_eq_zero]
      exact hx
    let h := CommAlgCat.ofHom (AdjoinRoot.liftAlgHom P g.hom x e)

    have eh : f ≫ h = g :=
      CommAlgCat.hom_ext (AlgHom.ext (AdjoinRoot.liftAlgHom_of P g.hom x e))
    have hh : h (AdjoinRoot.root P) = x := AdjoinRoot.liftAlgHom_root P g.hom x e
    refine ⟨h,⟨eh,hh⟩,?_⟩
    rintro j ⟨ej,hj⟩
    have : j.hom.toRingHom = h.hom.toRingHom :=
      AdjoinRoot.ringHom_ext (congrArg (fun u => u.hom.toRingHom) (ej.trans eh.symm))
        (hj.trans hh.symm)
    exact CommAlgCat.hom_ext (AlgHom.ext (fun y => DFunLike.congr_fun this y))


open Finset in
private lemma many (hq : q ≠ 0) (a : ι → A) (s : Finset ι) :
    ∃ B : CommAlgCat.{0} k, ∃ f : A ⟶ B, ∃ b : ι → B,
      Degree f (q ^ #s) ∧ (∀ i ∈ s, b i ^ q = f (a i)) ∧
      ∀ {C : CommAlgCat.{0} k} (g : A ⟶ C) (x : ι → C), (∀ i ∈ s, x i ^ q = g (a i)) →
        ∃! h : B ⟶ C, f ≫ h = g ∧ ∀ i ∈ s, h (b i) = x i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [card_empty,pow_zero]
    exact ⟨_,𝟙 A,0,degree_id, by simp, fun g _ _ =>
      ⟨g,⟨rfl,by simp⟩,fun _ h => h.1⟩⟩
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, pow_succ]
    obtain ⟨B,f,b,d,r,u⟩ := ih
    obtain ⟨T,l,y,dl,ry,v⟩ := one hq (f (a i))
    let c j := if j = i then y else l (b j)
    have ci : c i = y := ite_eq_left rfl
    have cs (j) (hj : j ∈ s) : c j = l (b j) :=
      ite_eq_right (fun e : j=i => hi (e ▸ hj))

    refine ⟨T,f ≫ l,c,d.comp dl, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rw [ci]; exact ry
      rw [cs j hj]
      exact (map_pow l.hom _ q).symm.trans (congrArg l.hom (r j hj))
    intro C g x hx
    obtain ⟨h,⟨eh,rh⟩,uh⟩ := u g x (fun j p => hx j (mem_insert_of_mem p))
    obtain ⟨z,⟨ez,rz⟩,uz⟩ := v h (x i)
      ((hx i (mem_insert_self ..)).trans (CategoryTheory.congr_fun eh.symm _))
    refine ⟨z,⟨by rw [Category.assoc, ez,eh], ?_⟩,?_⟩
    · intro j p; rcases mem_insert.mp p with rfl|hj
      · rw [ci, rz]
      rw [cs j hj]
      exact (CategoryTheory.congr_fun ez _).trans (rh j hj)
    · rintro w ⟨ew,rw'⟩
      refine uz w ⟨uh _ ⟨ew, ?_⟩, by rw [←ci, rw' i (mem_insert_self ..)]⟩
      intro j p
      change w (l _) = _
      rw [←cs j p, rw' j (mem_insert_of_mem p)]


lemma exists_roots [Finite ι] (hq : q ≠ 0) (a : ι → A) :
    ∃ B : CommAlgCat.{0} k, ∃ f : A ⟶ B, ∃ b : ι → B,
      Degree f (q ^ Nat.card ι) ∧ (∀ i, b i ^ q = f (a i)) ∧
      ∀ {C : CommAlgCat.{0} k} (g : A ⟶ C) (x : ι → C), (∀ i, x i ^ q = g (a i)) →
        ∃! h : B ⟶ C, f ≫ h = g ∧ ∀ i, h (b i) = x i := by
  have := Fintype.ofFinite ι
  simpa [Nat.card_eq_fintype_card] using many hq a Finset.univ

variable {X Y : Space k} {t : X ⟶ Y}

def Square (t : X ⟶ Y) (d : ℕ) (y : Y A) : Prop :=
  ∃ (B : CommAlgCat.{0} k) (f : A ⟶ B) (i : Spec B ⟶ X),
    Degree f d ∧ IsPullback i (Spec.map f) t (ofPoint y)

def LocalSquares (t : X ⟶ Y) (d : ℕ) : Prop :=
  ∀ {A : CommAlgCat.{0} k} (y : Y A),
    ZLocal A (fun φ => Square t d (Y.map φ y))


lemma LocalSquares.finite [IsScheme X] [IsScheme Y] (h : LocalSquares t d) :
    FiniteMap t := by
  refine TargetLocal.mk_local (relZariski t) (fun _ y => (h y).mono ?_)
  rintro _ _ ⟨B,f,i,⟨b⟩,s⟩
  let := f.hom.toRingHom.toAlgebra
  have fin : FiniteMap (Spec.map f) := (finiteMap_spec f).mpr (Module.Finite.of_basis b)
  exact BaseStable.factor FiniteMap s fin (pb.isPullback ..) (𝟙 _) (Category.id_comp _)

lemma Square.rank (ha : Affine t) {y : Y A} (sq : Square t d y) :
    HasRank A (((QC.push t).obj (QC.unit X)).obj y) d := by
  have := ha.hasPush
  obtain ⟨B,f,i,⟨b⟩,s⟩ := sq
  let := f.hom.toRingHom.toAlgebra
  let e := QC.pushMapAt s (QC.unit X)
  let l : _ →ₗ[A] B :=
    { toFun := e
      map_add' := map_add e
      map_smul' := e.map_smulₛₗ }
  have r : HasRank A B d := by simpa using HasRank.of_basis b
  exact r.equiv (LinearEquiv.ofBijective l (QC.bijective_pushMapAt s ha _)).symm

lemma LocalSquares.rank [IsScheme X] [IsScheme Y] (h : LocalSquares t d) :
    ((QC.push t).obj (QC.unit X)).HasRank d := by
  intro A y
  refine HasRank.of_principal_locus (fun p => ?_)
  obtain ⟨s,hs,sq⟩ := ((h y) p).exists_away
  exact ⟨s,hs,HasRank.to_principal_locus s (sq.rank h.finite.affine)
    (((QC.push t).obj (QC.unit X)).isBC (toAway s) rfl)⟩

end Root
end OAI.NumberTheory.Langlands.LatticeModifications.Two

end
end

/-!
# Relative q-Frobenius for a tower

Suppose G → V admits charts open in relative affine space, as for
our Towers. Let Y prescribe v:V and desired q-power a in twisted G,
compatible in twisted V. Let X over Y classify solutions g in G with
that q-power. Then X is locally given by simultaneous qth-root
extraction in affine coordinates. We work directly with this solution
problem, not introducing relative Frobenius notation.
-/

@[expose] public section
noncomputable section
open CategoryTheory Function
namespace OAI.NumberTheory.Langlands.LatticeModifications.Two
open AG Space

variable {k : Type} [Field k] {A B C : CommAlgCat.{0} k}
    {q n i j : ℕ}

namespace Turn

variable (q) [Power k q] {X Y G V : Space k}

def charMap : k →+* k := power q (baseAlg k)

abbrev tw (A : CommAlgCat.{0} k) := restrictAlg (charMap q) A

def pw (A : CommAlgCat.{0} k) : A ⟶ tw q A :=
  ConcreteCategory.ofHom (C := CommAlgCat k) {
    toRingHom := (power q A : A →+* (tw q A))
    commutes' x := (map_pow (algebraMap k A) x q).symm }

lemma prime (p : PrimeSpectrum A) : primeMap (pw q A) p = p := by
  ext x
  change x ^ q ∈ p.asIdeal ↔ _
  exact p.isPrime.pow_mem_iff_mem _ (Nat.zero_lt_one.trans (Power.one_lt k q))


lemma reflect {f : X ⟶ Y} (h : OpenImm f) (y : Y A) (x : X (tw q A))
    (e : Y.map (pw q A) y = f.app x) :
    ∃ t : X A, f.app t = y ∧ X.map (pw q A) t = x := by
  have := h.mono
  obtain ⟨t,rfl⟩ := h.exists_lift_point y (fun p =>
    ⟨point x p, by erw [ptMap_point,← e, point_map,prime]⟩)
  exact ⟨t,rfl,app_injective f (by rw [f.naturality,e])⟩

structure Problem (π : G ⟶ V) (t : X ⟶ Y) where
  v : Y ⟶ V
  g : X ⟶ G
  a : Y ⟶ G.baseChange (charMap q)
  rad {A : CommAlgCat.{0} k} (y : Y A) :
    π.app (a.app y) = V.map (pw q A) (v.app y)
  v_sol {A : CommAlgCat.{0} k} (x : X A) :
    π.app (g.app x) = v.app (t.app x)
  a_sol {A : CommAlgCat.{0} k} (x : X A) :
    G.map (pw q A) (g.app x) = a.app (t.app x)
  surj {A : CommAlgCat.{0} k} (y : Y A) (z : G A)
    (e : π.app z = v.app y) (f : G.map (pw q A) z = a.app y) :
    ∃ x, t.app x = y ∧ g.app x = z
  inj {A : CommAlgCat.{0} k} {x x' : X A} :
    t.app x = t.app x' → g.app x = g.app x' → x = x'


namespace Problem

variable {q} {π : G ⟶ V} {t : X ⟶ Y}
    (P : Problem q π t) {U : Space k} {j : U ⟶ G}

lemma transported {y : Y A} {w : U (tw q A)} (ew : j.app w = P.a.app y)
    (f : A ⟶ B) :
    j.app (U.map (restrictMap (charMap q) f) w) = P.a.app (Y.map f y) := by
  rw [j.naturality,ew,P.a.naturality]
  rfl

section Chart
variable {ι : Type} {b : U ⟶ AffSpace V ι}
    (hj : OpenImm j) (hb : OpenImm b)
    (e : ∀ {A : CommAlgCat.{0} k} (w : U A),
      π.app (j.app w) = (b.app w).1)
    {y : Y A} {w : U (tw q A)} (ew : j.app w = P.a.app y)

include e ew

include hb in
/-- Solution from root tuple. -/
private lemma solve (f : A ⟶ B) (c : ι → B)
    (hc : ∀ i, c i ^ q = f ((b.app w).2 i)) :
    ∃ x : X B, ∃ u : U B,
      t.app x = Y.map f y ∧ j.app u = P.g.app x ∧ (b.app u).2 = c := by
  let y' := Y.map f y
  let w' := U.map (restrictMap (charMap q) f) w
  have e' : j.app w' = P.a.app y' := P.transported ew f

  obtain ⟨u,bu,pu⟩ := reflect q hb (P.v.app y',c) w' (by
    apply Prod.ext
    · rw [← e,e',P.rad]; rfl
    · dsimp only [w']
      rw [b.naturality]; exact funext hc)
  obtain ⟨x,tX,gX⟩ := P.surj y' (j.app u)
    (by rw [e,bu]) (by rw [← j.naturality,pu,e'])
  exact ⟨x,u,tX,gX.symm,congrArg Prod.snd bu⟩


include hj hb

lemma chart [Finite ι] : Root.Square t (q ^ Nat.card ι) y := by
  have := hj.mono
  have := hb.mono
  let a : ι → A := (b.app w).2
  obtain ⟨B,f,c,d,hc,hB⟩ := Root.exists_roots (Nat.ne_zero_of_lt (Power.one_lt k q)) a
  obtain ⟨x,u,tx,ju,cu⟩ := P.solve hb e ew f c hc
  have key {C : CommAlgCat.{0} k} (g : A ⟶ C) (z : X C) (tz : t.app z = Y.map g y) :
      ∃! h : B ⟶ C, X.map h x = z ∧ f ≫ h = g := by
    let w' := U.map (restrictMap (charMap q) g) w
    obtain ⟨v,jv,pv⟩ := reflect q hj (P.g.app z) w'
      ((P.a_sol z).trans (by rw [tz, ← P.transported ew g]))
    have hv (i) : (b.app v).2 i ^ q = g (a i) := by
      have eq := congrArg b.app pv
      dsimp only [w'] at eq
      rw [b.naturality,b.naturality] at eq
      exact congrArg (fun p => p.2 i) eq
    obtain ⟨h,⟨fh,ch⟩,uh⟩ := hB g _ hv
    have bu : b.app u = (P.v.app (t.app x),c) :=
      Prod.ext (by rw [← e,ju,P.v_sol]) cu

    refine ⟨h, ⟨?_,fh⟩, ?_⟩
    · have tv : Y.map h (t.app x) = t.app z := by rw [tx,tz,← Space.map_comp,fh]
      have uv : U.map h u = v := by
        apply app_injective b
        rw [b.naturality,bu]
        refine Prod.ext ?_ (funext ch)
        rw [← e v,jv,P.v_sol,← tv,P.v.naturality]
        rfl
      exact P.inj (by rw [t.naturality,tv])
        (by rw [P.g.naturality,← ju, ← j.naturality,uv,jv])
    · rintro l ⟨rfl,fl⟩
      refine uh l ⟨fl,fun i => ?_⟩
      have eq : U.map l u = v :=
        app_injective j (by rw [j.naturality,ju,jv,P.g.naturality])
      rw [← eq,b.naturality,bu]
      rfl
  have comm {C : CommAlgCat.{0} k} (h : B ⟶ C) :
      t.app (X.map h x) = Y.map (f ≫ h) y := by rw [t.naturality,tx,Space.map_comp]
  exact ⟨_,f,ofPoint x,d, isPullback_of_app
    (Space.hom_ext (fun _ h => comm h))
    (fun _ h l he hf =>
      (key _ _ (comm l)).unique ⟨he,hf⟩ ⟨rfl,rfl⟩)
    (fun _ z g e => (key g z e).exists)⟩

end Chart

include P in
lemma squares {d} (h : Tower π d) : Root.LocalSquares t (q ^ d) := by
  intro A y p
  obtain ⟨U,j,ι,b,hj,c,hb,e,fi,rfl⟩ := h.cell (point (X := G) (P.a.app y) p)
  obtain ⟨s,hs,l⟩ := hj.near c
  refine ⟨s,hs,fun B f hf => ?_⟩
  obtain ⟨w,ew⟩ := l (restrictMap (charMap q) f) hf
  exact P.chart hj hb (fun x => congrArg (·.app x) e.symm)
    (ew.trans (P.a.naturality f y).symm)

end Problem
end Turn
end OAI.NumberTheory.Langlands.LatticeModifications.Two
