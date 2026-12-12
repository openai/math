module

public import OAI.NumberTheory.Transcendence.Deep.PBC.DevSpec
public import OAI.NumberTheory.Transcendence.Deep.PBC.Defect
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
import OAI.NumberTheory.Transcendence.Deep.Et.Continuity
import OAI.NumberTheory.Transcendence.Deep.Et.Zar
import OAI.NumberTheory.Transcendence.Deep.PBC.Stone
import OAI.NumberTheory.Transcendence.Deep.PBC.Chow
import OAI.NumberTheory.Transcendence.Geo.Topos.SkySplit
import OAI.NumberTheory.Transcendence.Geo.Topos.Subcomplex
import OAI.NumberTheory.Transcendence.Geo.Topos.CxShConst

/-!
# Dévissage in étale cohomology using Stone covers

`compare_of_point`: comparison (qcqs source, cohomologically compact
target) for bounded below complexes killed by `n` reduces to skyscrapers
at geometric points, with prime field coefficients at primes dividing `n`.
`compare_of_killed`: passage to general torsion.

We give the dévissage more generally for continuous test functors
(see `Defect`). The dévissage is derived (Rpush throughout), including
the skyscraper test input itself.

* At a geometric point, the prime-field tests suffice, by `Defect`.
* On Stone schemes with algebraically closed residue fields,
  vanishing of the test functor at all residue fields suffices.
  In fact we get a filtered colimit description of pull-push at each
  residue field using the family of clopen projectors. Then use
  continuity, compactness and additivity.
* Any qcqs scheme admits a surjection from such a scheme. Use
  dévissage there for the composite test functor (precompose Rpush);
  this applies under our assumptions, by continuity of Rpush.
  Then use injectivity of the unit, and dimension shift.

Finally we apply the Chow lifting lemma to this dévissage,
proving the Chow reduction (`EtCompareChow`).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.PBC

universe s u v w

open CategoryTheory AlgebraicGeometry
open EtSite renaming map → et

namespace Test
variable {S : Site.{s}} {D : Test.{s, u, v} S}


/-- If each input complex embeds in another of the same kind
where the test vanishes, we get vanishing. The embedding needn't
be functorial. -/
public lemma of_embed {n : ℕ} {b : ℤ}
    (h : ∀ (A : CxSh.{s, u} S), A.IsGE b → A.KilledBy n →
      ∃ (B : CxSh.{s, u} S) (f : A.Hom B), (∀ p i, Function.Injective ((f.app p).f i)) ∧
        B.IsGE b ∧ B.KilledBy n ∧ D.Good B)
    {A : CxSh.{s, u} S} (hb : A.IsGE b) (hn : A.KilledBy n) : D.Good A := by
  intro i
  induction i using Int.inductionOn' (b := b-1) generalizing A with
  | zero =>
    have := D.isGE hb (b-1) (by omega)
    infer_instance
  | pred i hi _ =>
    have := D.isGE hb (i-1) (by omega)
    infer_instance
  | succ i _ ih =>
    obtain ⟨B, f, hi, hb', hn', hB⟩ := h A hb hn
    refine Cx.zero_of_exact_zero
      ((D.shortExact (f.shortExact_range hi)).exact_left rfl)
      (ih (f.range.isGE_quot hb') ?_) (hB _)
    refine CxSh.killedBy_iff.mpr fun p => Cx.killedBy_iff.mpr fun j x => ?_
    obtain ⟨y, rfl⟩ := f.range.π_surjective p j x
    rw [← map_nsmul, (hn'.stalk p).eq, map_zero]

/-- Passage to torsion for any continuous test functor. -/
public lemma Continuous.of_killed (hD : Continuous.{s, u, v, w} D)
    (hall : ∀ (n : ℕ), 0 < n → ∀ (A : CxSh.{s, u} S),
      A.BoundedBelow → A.KilledBy n → D.Good A)
    {A : CxSh.{s, u} S} (hb : A.BoundedBelow) (ht : A.IsTorsion) : D.Good A := by
  obtain ⟨b, hb⟩ := hb
  let B := fun i : ULift.{w} ℕ =>
    (i.down.factorial • CxSh.Hom.id A).ker
  have mem (i) (p k) (x) : x ∈ B i p k ↔ i.down.factorial • x = 0 :=
    ((i.down.factorial • CxSh.Hom.id A).app p).mem_ker x
  have mon : Monotone B := by
    intro i j h p k x hx
    obtain ⟨n, e⟩ := Nat.factorial_dvd_factorial (show i.down ≤ j.down from h)
    rw [mem, e, mul_comm, mul_smul, (mem ..).mp hx, smul_zero]
  refine hD.of_colim (fun _ _ h => CxSh.Subcomplex.inclusion (mon h)) (fun i => (B i).ι)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) b
    (fun i => (B i).isGE_cx hb) hb ?_ ?_
  · intro p
    refine Cx.IsEColim.isHColim fun k =>
      ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
    · intro x
      obtain ⟨n, hn, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (ht p k x)
      refine ⟨⟨n⟩, ⟨x, (mem ..).mpr ?_⟩, rfl⟩
      obtain ⟨m, e⟩ := Nat.dvd_factorial hn le_rfl
      change n.factorial • x = 0
      rw [e, mul_comm, mul_smul, hx, smul_zero]
    · exact fun {i _ _} h => ⟨i, le_rfl, (B i).ι_injective p k h⟩
  · intro i
    refine hall _ (Nat.factorial_pos i.down) _ ⟨b, (B i).isGE_cx hb⟩
      (CxSh.killedBy_iff.mpr fun p => Cx.killedBy_iff.mpr fun k x => ?_)
    exact Subtype.ext ((mem ..).mp x.2)

end Test

namespace Test
variable {X Y : Scheme.{0}}

@[expose] public def Rpush (D : Test.{1, max 1 u, v} (EtSite X)) (f : Y ⟶ X) :
    Test.{1, max 1 u, v} (EtSite Y) where
  obj A := D.obj ((et f).Rpush A)
  map t := D.map (t.Rpush (et f))
  id _ := by rw [CxSh.Hom.Rpush_id, D.id]
  comp _ _ := by rw [CxSh.Hom.Rpush_comp, D.comp]
  add _ _ := by rw [CxSh.Hom.Rpush_add, D.add]
  qiso h := D.qiso (h.Rpush _)
  shortExact h := D.shortExact (h.Rpush _)
  isGE h := D.isGE (h.Rpush _)

variable {D : Test.{1, max 1 u, v} (EtSite X)}

public lemma Continuous.Rpush [EtRpushContinuous.{max 1 u, w}]
    (hD : Continuous.{_, max 1 u, _, w} D) (f : Y ⟶ X) [QuasiCompact f] [QuasiSeparated f] :
    Continuous.{_, max 1 u, _, w} (D.Rpush f) := by
  intro I _ _ _ A F s g hr ht hc d b b' hs
  exact hD (fun _ _ h => (s h).Rpush (et f)) (fun i => (g i).Rpush (et f))
    (fun i => by rw [hr, CxSh.Hom.Rpush_id])
    (fun h e => by rw [ht h e, CxSh.Hom.Rpush_comp])
    (fun h => by rw [← CxSh.Hom.Rpush_comp, hc])
    d (fun i => (b i).Rpush _) (b'.Rpush _)
    (EtRpushContinuous.cont f s g hr ht hc d b b' hs)

end Test

variable {X Y : Scheme.{0}}

/-! ## Chop projectors -/

namespace Chop
open TopologicalSpace Classical

variable (A : CxSh (EtSite Y))

def cut (K : Clopens Y) : A.Hom A where
  app p := if p.center ∈ K then .id _ else 0
  map i := by
    intro U s hs
    refine (A.sheets i).locality fun p x => ?_
    by_cases h : p.center ∈ K
    · obtain ⟨V, y, hy⟩ := Site.eventually_ball.mp
        ((OverPoint.tendsto_center p).eventually (K.isOpen.eventually_mem h))
      obtain ⟨W, z, f, g, e, _⟩ := (EtSite Y).refine_pair x y
      refine ⟨W, z, f, e, (hs.res f).congr fun q t => ?_⟩
      have hq : q.center ∈ K := hy q ((EtSite Y).map g q t)
      beta_reduce; rw [ite_eq_left hq]; rfl
    · obtain ⟨V, y, hy⟩ := Site.eventually_ball.mp
        ((OverPoint.tendsto_center p).eventually (Kᶜ.isOpen.eventually_mem h))
      obtain ⟨W, z, f, g, e, _⟩ := (EtSite Y).refine_pair x y
      refine ⟨W, z, f, e, ((A.sheets i).good_zero W).congr fun q t => ?_⟩
      have hq : q.center ∉ K := hy q ((EtSite Y).map g q t)
      beta_reduce; rw [ite_eq_right hq]; rfl

lemma cut_app (K : Clopens Y) (p) :
    (cut A K).app p = if p.center ∈ K then .id _ else 0 := rfl

lemma cut_top : cut A ⊤ = .id _ := by
  refine CxSh.Hom.ext fun p => ?_
  rw [cut_app, ite_eq_left (by trivial)]; rfl

lemma cut_bot : cut A ⊥ = 0 := by
  refine CxSh.Hom.ext fun p => ?_
  rw [cut_app, ite_eq_right (by exact fun h => h)]; rfl

lemma im (K L : Clopens Y) (x : Y) : x ∈ K ⊓ L ↔ x ∈ K ∧ x ∈ L := Iff.rfl
lemma um (K L : Clopens Y) (x : Y) : x ∈ K ⊔ L ↔ x ∈ K ∨ x ∈ L := Iff.rfl
attribute [local simp] im um

lemma cut_inf (K L : Clopens Y) : cut A (K ⊓ L) = (cut A K).comp (cut A L) := by
  refine CxSh.Hom.ext fun p => ?_
  by_cases h : p.center ∈ K <;> by_cases h' : p.center ∈ L <;> simp [cut_app, h, h']

lemma cut_sup (K L : Clopens Y) :
    cut A (K ⊔ L) + cut A (K ⊓ L) = cut A K + cut A L := by
  refine CxSh.Hom.ext fun p => ?_
  by_cases h : p.center ∈ K <;> by_cases h' : p.center ∈ L <;> simp [cut_app, h, h']

end Chop

namespace Test

open Chop TopologicalSpace

variable {D : Test.{1, u, v} (EtSite Y)} {A : CxSh.{_, u} (EtSite Y)}

lemma chop [CompactSpace Y] [TotallySeparatedSpace Y]
    (hD : Continuous.{_, _, _, w} D) {b : ℤ} (hb : A.IsGE b)
    (loc : ∀ y : Y, ∃ (B : CxSh.{_, u} (EtSite Y)) (f : A.Hom B),
      B.IsGE b ∧ D.Good B ∧
      (∀ p, p.center = y → ∀ i, Function.Bijective ((f.app p).f i)) ∧
      (∀ p, p.center ≠ y → ∀ i, Subsingleton ((B.stalk p).E i))) :
    D.Good A := by
  intro k
  suffices h : ∀ x : (D.obj A).H k, x = 0 from ⟨fun x y => (h x).trans (h y).symm⟩
  intro x
  rw [← AddMonoidHom.id_apply _ x, ← Cx.Hom.id_H, ← D.id, ← cut_top]
  refine patch (fun K => (D.map (cut A K)).H k)
    (by rw [cut_bot, D.zero, Cx.Hom.zero_H])
    (fun K L => by rw [cut_inf, D.comp, Cx.Hom.comp_H])
    (fun K L => by simp only [← Cx.Hom.add_H, ← D.add, cut_sup])
    x (fun y => ?_)
  obtain ⟨B, f, hb', hB, iso, outside⟩ := loc y
  let s := fun ⦃i j : Index.{w} y⦄ (e : i ≤ j) => cut A (step e)
  have sr (i) : s (le_refl i) = .id _ := by simp [s, step_refl, cut_top]
  have st {i j l} (e : i ≤ j) (d : j ≤ l) : s (e.trans d) = (s d).comp (s e) := by
    simp only [s, step_trans e d, cut_inf]
  have sc {i j} (e : i ≤ j) : f.comp (s e) = f := by
    refine CxSh.Hom.ext fun p => ?_
    by_cases h : p.center = y
    · rw [CxSh.Hom.comp_app, show (s e).app p = .id _ from
          (cut_app ..).trans (ite_eq_left (h.symm ▸ step_mem e)), Cx.Hom.comp_id]
    · exact Cx.Hom.ext fun i _ => (outside p h i).elim ..
  suffices hs : ∀ p, Cx.IsHColim (fun _ _ e => (s e).app p) (fun _ => f.app p) by
    have hc := hD s (fun _ => f) sr st sc b (fun _ => hb) hb' hs k
    obtain ⟨i⟩ := (inferInstance : Nonempty (Index.{w} y))
    obtain ⟨j, e, he⟩ := hc.eq_zero (i := i) (x := x) ((hB k).elim ..)
    exact ⟨step e, step_mem e, he⟩
  intro p
  refine Cx.IsEColim.isHColim fun n => ?_
  have comm {i j} (e : i ≤ j) (t) :
      (f.app p).f n (((s e).app p).f n t) = (f.app p).f n t :=
    congrArg (fun g => (g.app p).f n t) (sc e)
  by_cases hp : p.center = y
  · exact IsDirectLimit.of_bijective comm (fun _ => iso p hp n)
  · refine IsDirectLimit.of_add (fun i _ => by rw [sr]; rfl)
      (fun e d _ => by rw [st e d]; rfl) comm
      (fun _ => ⟨Classical.ofNonempty, 0, (outside p hp n).elim ..⟩) ?_
    intro i t _
    obtain ⟨j, e, hj⟩ := exists_notMem_step i (Ne.symm hp)
    exact ⟨j, e, by rw [show (s e).app p = 0 from (cut_app ..).trans (ite_eq_right hj)]; rfl⟩

end Test

/-! ## Dévissage -/

namespace Test

public lemma Continuous.of_residue [CompactSpace Y] [TotallySeparatedSpace Y]
    [EtIntegralBC.{max 1 u}]
    {D : Test.{1, max 1 u, v} (EtSite Y)}
    (hD : Continuous.{_, max 1 u, _, w} D)
    {A : CxSh.{_, max 1 u} (EtSite Y)} (hb : A.BoundedBelow)
    (loc : ∀ y : Y,
      (D.Rpush (Y.fromSpecResidueField y)).Good
        ((et (Y.fromSpecResidueField y)).pullCx A)) :
    D.Good A := by
  obtain ⟨b, hb⟩ := hb
  refine chop hD hb fun y => ?_
  let i := Y.fromSpecResidueField y
  have : IsClosedImmersion i :=
    isClosed_singleton_iff_isClosedImmersion.mp isClosed_singleton
  let B := (et i).pullCx A
  have hb' : B.IsGE b := hb.pullCx _
  let f := (et i).adjoint ((et i).pullCxArrow A) rfl
  refine ⟨_, f, hb'.pushCx _, (D.iff_qiso _
    (EtIntegralBC.pushToR i ⟨_, hb'⟩)).mpr (loc y), ?_, ?_⟩
  · intro p hp k
    let q := OverPoint.ofPoint (default : Sp (Y.residueField y))
    have e : ((et i) q).center = p.center :=
      (Scheme.fromSpecResidueField_apply y q.center).trans hp.symm
    refine (f.test_center e k).bijective.mp ?_
    have hi : (((et i).counitCx B).comp f.arrow).IsPull :=
      congrArg CxSh.Arrow.IsPull
        ((et i).counit_adjoint ((et i).pullCxArrow A) rfl)
        |>.mpr ((et i).isPull_pullCxArrow A)
    exact ((EtIntegralBC.counit_closed i B q k).of_comp_iff' _).mp (hi q k)
  · intro p hp
    refine EtIntegralBC.outside i B ?_
    rintro ⟨z, e⟩
    exact hp (e.symm.trans (Scheme.fromSpecResidueField_apply y z))

public lemma Continuous.field
    {K : Type} [Field K] [IsSepClosed K]
    {D : Test.{1, max 1 u, v} (EtSite (Sp K))}
    (hD : Continuous.{_, max 1 u, _, max 1 u} D)
    {n : ℕ} (hn : 0 < n) (test : D.PrimeTests n)
    {A : CxSh.{_, max 1 u} (EtSite (Sp K))}
    (hb : A.BoundedBelow) (hk : A.KilledBy n) :
    D.Good A := by
  obtain ⟨b, hb⟩ := hb
  have q : A.constCounit.Qiso := fun p =>
    A.globalEval_qiso (isStrictCenter_field _).etCenter
  exact (D.iff_qiso _ q).mp (hD.const hn test ⟨b, hb.sectionCx _⟩ (hk.sectionCx _))

variable {D : Test.{1, max 1 u, v} (EtSite X)}

public lemma good_Rpush_comp (f : Y ⟶ X) {Z : Scheme.{0}} (g : Z ⟶ Y)
    {A : CxSh.{_, max 1 u} (EtSite Z)} (hb : A.BoundedBelow) :
    (D.Rpush (g ≫ f)).Good A ↔ ((D.Rpush f).Rpush g).Good A := by
  change D.Good ((et (g ≫ f)).Rpush A) ↔ _
  rw [EtSite.map_comp]
  exact D.iff_qiso _ ((et g).composeR_qiso (et f) hb)

public lemma of_surjection (f : Y ⟶ X) [Surjective f]
    {n : ℕ} {b : ℤ}
    (h : ∀ (B : CxSh.{_, max 1 u} (EtSite Y)), B.IsGE b → B.KilledBy n →
      (D.Rpush f).Good B)
    {A : CxSh.{_, max 1 u} (EtSite X)}
    (hb : A.IsGE b) (hk : A.KilledBy n) :
    D.Good A := by
  refine of_embed (fun C hb hk => ?_) hb hk
  let B := (et f).pullCx C
  have hb' : B.IsGE b := hb.pullCx _
  have hk' : B.KilledBy n := hk.pull _
  let t := B.augment.arrow.comp ((et f).pullCxArrow C)
  have e : t.base = et f := (et f).comp_id
  exact ⟨(et f).Rpush B, (et f).adjoint t e,
    (fun p i => EtSite.injective_adjoint f t e p i (fun q => B.augment_injective q i)),
    hb'.Rpush _, hk'.Rpush _, h B hb' hk'⟩

variable [EtRpushContinuous.{max 1 u, max 1 u}] [EtIntegralBC.{max 1 u}]

/-- Dévissage for continuous test functors. -/
public theorem Continuous.of_point [CompactSpace X] [QuasiSeparatedSpace X]
    (hD : Continuous.{_, max 1 u, _, max 1 u} D)
    {n : ℕ} (hn : 0 < n)
    (test : ∀ x : X.GeomPt, (D.Rpush x.hom).PrimeTests n)
    {A : CxSh.{_, max 1 u} (EtSite X)}
    (hb : A.BoundedBelow) (hk : A.KilledBy n) :
    D.Good A := by
  obtain ⟨Y, f, _, _, _, alg⟩ := stone_cover X
  have : QuasiCompact f := quasiCompact_of_compactSpace f
  obtain ⟨b, hb⟩ := hb
  refine of_surjection f (fun B hb hk => ?_) hb hk
  refine Continuous.of_residue (hD.Rpush f) ⟨b, hb⟩ (fun y => ?_)
  let i := Y.fromSpecResidueField y
  let x : X.GeomPt := .of (Ω := Y.residueField y) (i ≫ f)
  have : QuasiCompact (i ≫ f) := quasiCompact_of_compactSpace _
  have hbi := hb.pullCx (et i)
  exact (good_Rpush_comp f i ⟨_, hbi⟩).mp
    (Continuous.field (K := Y.residueField y) (hD.Rpush (i ≫ f)) hn (test x) ⟨_, hbi⟩ (hk.pull _))

end Test

/-! ## Consequences for comparison -/

variable [CompactSpace X] [QuasiSeparatedSpace X] {T : Site.{v}}

public lemma compare_of_point
    [SiteTower.Continuity.{1, 1, max 1 u, max 1 u, max 1 u}]
    [EtRpushContinuous.{max 1 u, max 1 u}] [EtIntegralBC.{max 1 u}]
    (j : Geom T (EtSite X)) (hc : CohCompactSite.{v, max 1 u, max 1 u} T)
    {n : ℕ} (hn : 0 < n)
    (test : ∀ (x : X.GeomPt) (p : ℕ), p.Prime → p ∣ n →
        j.Compare (EtSite.test x.hom p)) :
    Geom.CompareKilled.{_, _, u} j n := by
  intro A hb hk
  -- change universe by taking a Godement resolution
  rw [Geom.Compare.of_qiso j _ (A.augment_qiso hb)]
  refine (defect_good ..).mp (Test.Continuous.of_point
    (continuous_defect _ (EtSite.cohCompactSite X) hc) hn ?_ hb.god hk.god)
  intro x p hp hd B _ e
  exact (defect_good ..).mpr ((Geom.Compare.of_qiso j _
    (((single_equiv e 0).const _).Rpush (et x.hom))).mp (test x p hp hd))

public lemma compare_of_killed
    [SiteTower.Continuity.{1, 1, w, u, u}]
    (j : Geom T (EtSite X)) (hc : CohCompactSite.{v, w, u} T)
    (hall : ∀ n : ℕ, 0 < n → Geom.CompareKilled.{_, _, u} j n) :
    Geom.CompareTorsion.{_, _, u} j := by
  intro A hb hk
  exact (defect_good ..).mp (Test.Continuous.of_killed
    (continuous_defect _ (EtSite.cohCompactSite X) hc)
    (fun n hn _ b k => (defect_good ..).mpr (hall n hn b k)) hb hk)

end OAI.NumberTheory.Transcendence.Deep.PBC

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry
open EtSite renaming map → et
universe u v

/-! ## Chow reduction -/

namespace CompareEdge

variable {X Y Z : Scheme.{0}} {T T' T'' : Site.{v}}
variable {i : Geom T (EtSite X)} {j : Geom T' (EtSite Y)} {k : Geom T'' (EtSite Z)}
variable {f : Y ⟶ X} {g : Z ⟶ Y} {n : ℕ}

public lemma iff (h : CompareEdge.{u} n f i j)
    {A : CxSh.{_, u} (EtSite Y)} (b : A.BoundedBelow) (k : A.KilledBy n) :
    j.Compare A ↔ i.Compare ((et f).Rpush A) := by
  obtain ⟨_, _, h⟩ := h
  exact (h b k).compare_iff b

public lemma compose
    (hg : CompareEdge.{u} n g j k)
    (hf : CompareEdge.{max 1 u} n f i j) :
    CompareEdge.{u} n (g ≫ f) i k := by
  obtain ⟨_, sqg, bcg⟩ := hg
  obtain ⟨_, sqf, bcf⟩ := hf
  unfold CompareEdge
  rw [EtSite.map_comp]
  exact ⟨_, Geom.BaseChange.paste_vert sqg sqf, fun _ b h =>
    (bcg b h).vert (bcf (b.Rpush _) (h.Rpush _)) b⟩

public lemma ascends (h : CompareEdge.{u} n f i j)
    (h' : Geom.CompareKilled.{_, _, max 1 u} i n) :
    Geom.CompareKilled.{_, _, u} j n := by
  intro A b k
  exact (h.iff b k).mpr (h' (b.Rpush _) (k.Rpush _))

end CompareEdge

namespace Deep.PBC

variable {S : Scheme.{0}} {n : ℕ}

lemma edge_box
    (T : ∀ {X} (f : X ⟶ S) [IsProper f], Site.{v})
    (j : ∀ {X} (f : X ⟶ S) [IsProper f], Geom (T f) (EtSite X))
    (closed : ∀ {X Y : Scheme} (g : Y ⟶ X) [IsClosedImmersion g] (f : X ⟶ S) [IsProper f],
      CompareEdge.{max 1 u} n g (j f) (j (g ≫ f)))
    (line : ∀ {X : Scheme} (f : X ⟶ S) [IsProper f],
      CompareEdge.{max 1 u} n (ProjectiveLine.π X) (j f) (j (ProjectiveLine.π X ≫ f)))
    {X Y : Scheme} {g : Y ⟶ X} (h : BoxProjective g)
    (f : X ⟶ S) [IsProper f] (f' : Y ⟶ S) [IsProper f'] (e : g ≫ f = f') :
    CompareEdge.{max 1 u} n g (j f) (j f') := by
  induction h with
  | closed g =>
    subst f'
    exact closed g f
  | line X =>
    subst f'
    exact line f
  | @comp _ _ _ a b _ hb ia ib =>
    have := hb.isProper
    exact (ia (b ≫ f) f' ((Category.assoc ..).symm.trans e)).compose (ib f _ rfl)

end Deep.PBC

open Deep.PBC

public theorem EtCompareChow.assemblyStep
    [SiteTower.Continuity.{1, 1, max 1 u, max 1 u, max 1 u}]
    [EtRpushContinuous.{max 1 u, max 1 u}] [EtIntegralBC.{max 1 u}] :
    EtCompareChow.{u, v} where
  chow {S} _ {n} hn T j hc base closed line {X} f _ := by
    have : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
    have := quasiSeparatedSpace_of_quasiSeparated f
    refine compare_of_point (j f) (hc f) hn ?_
    intro x p _ hd
    obtain ⟨Y, g, y, e, hg, hy⟩ := BoxProjective.lift_point f x.hom
    have := hg.isProper
    have h₁ := edge_box T j closed line hg f _ rfl
    have h₂ := (edge_box T j closed line hy (𝟙 S) _ (Category.comp_id _)).ascends base

    -- Lift coefficients to apply the assumed edges.
    let A := CxSh.const (EtSite (Sp x.Ω)) (Cx.single 0 (ULift.{u} (ZMod p)))
    have b : A.BoundedBelow := ⟨0, Cx.single.isGE.const _⟩
    have k : A.KilledBy n := CxSh.KilledBy.of_scalar.of_dvd hd
    have h := (h₁.iff (b.Rpush (et y)) (k.Rpush _)).mp
      (h₂ (b.Rpush _) (k.Rpush _))
    have h' : (j f).Compare ((et x.hom).Rpush A) := by
      rw [← e, EtSite.map_comp]
      exact (Geom.Compare.of_qiso _ _ ((et y).composeR_qiso (et g) b)).mpr h
    exact (Geom.Compare.of_qiso _ _
      (((single_equiv AddEquiv.ulift 0).const _).Rpush (et x.hom))).mp h'

end OAI.NumberTheory.Transcendence
