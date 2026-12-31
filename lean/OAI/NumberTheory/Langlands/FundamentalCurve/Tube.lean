module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Universal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Site
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.GraphRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.ContactRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Play
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.StageFiber
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Torsor
import OAI.NumberTheory.Langlands.FundamentalCurve.Game.DoubleOrders
import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Sequence
import OAI.NumberTheory.Langlands.FundamentalCurve.Sample.Gate
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Cut

/-!
# Simple connectivity of the separated curve
-/

/-!
## FC:over:simple: descending from Y
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame

open CategoryTheory Context TopologicalSpace

variable {k Z : Type} [CommRing k] [Group Z] (F : Frame k Z)

/-- A section of [M] on the tube (for stage c). -/
structure TubeValue (c : Context Z) (M : Type) [TopologicalSpace M] where
  val {X : F.site.Test} {i j : F.idx X ⟶ c} :
    F.Agree true X i j → C(X.base.space, M)
  natural {X Y : F.site.Test} (f : X ⟶ Y) {i j : F.idx X ⟶ c} {k l : F.idx Y ⟶ c}
      (e : F.subst f ≫ k = i) (e' : F.subst f ≫ l = j)
      (h : F.Agree true X i j) (h' : F.Agree true Y k l) (x) :
    val h' (locMap f x) = val h x

/-- Diagonal detects tube values. -/
def TubeDetect (c : Context Z) : Prop :=
  ∀ {M : Type} [TopologicalSpace M] [T2Space M] (u : F.TubeValue c M) (a : M),
    (∀ ⦃X : F.site.Test⦄ (i : F.idx X ⟶ c) x, u.val (F.agree_refl _ i) x = a) →
    ∀ ⦃X : F.site.Test⦄ ⦃i j : F.idx X ⟶ c⦄ (h : F.Agree true X i j) x, u.val h x = a

variable {c : Context Z}

/-- FC:over:simple for Y, by restricting along the right adjoint. -/
theorem simple_y [F.Vertical] (h : F.FullAt c) (simple : SimpleSite (F.P.obj c)) :
    SimpleSite (F.stage false c) := by
  let L := F.eval c
  let R := F.returnHome h
  let t X : X ⟶ R.obj (L.obj X) := (F.evalAdj h).unit.app X
  constructor
  · intro M _ _ s nat
    obtain ⟨m,hm,u⟩ := simple.constant (fun X => s (R.obj X))
      (fun f x => by simpa only [locMap_map] using nat (R.map f) x)
    exact ⟨m,fun X x => (nat (t X) x).symm.trans (hm _ _), fun _ e => u _ fun X => e (R.obj X)⟩
  · intro G _ _ _ _ P
    obtain ⟨p,hp⟩ := simple.section_exists (P.pull R)
    refine ⟨fun X => P.res (t X) (p (L.obj X)), ?_⟩
    intro X Y f
    have e : f ≫ t Y = t X ≫ R.map (L.map f) := (F.evalAdj h).unit.naturality f
    erw [← P.res_comp,e,P.res_comp]
    exact congrArg (P.res (t X)) (hp (L.map f))

private def door {X : F.site.Test} {i j : F.idx X ⟶ c} (h : F.Agree true X i j) :
    F.point true X i ⟶ F.point true X j :=
  F.stageArr (𝟙 X) (by rwa [F.subst_id, Category.id_comp])

private def upStep {X Y : F.site.Test} (f : X ⟶ Y)
    {i : F.idx X ⟶ c} {j : F.idx Y ⟶ c}
    (h : F.subst f ≫ j = i) : F.point false X i ⟶ F.point false Y j :=
  F.stageArr f h.symm

private def step {X Y : F.site.Test} (f : X ⟶ Y)
    {i : F.idx X ⟶ c} {j : F.idx Y ⟶ c}
    (h : F.subst f ≫ j = i) : F.point true X i ⟶ F.point true Y j :=
  (F.quot c).map (F.upStep f h)

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (P : Torsor (F.stage true c) G)
  (p : ∀ X, P.obj X)

private def Coherent : Prop :=
  ∀ {X Y : F.site.Test} (f : X ⟶ Y)
    {i : F.idx X ⟶ c} {j : F.idx Y ⟶ c} (h : F.subst f ≫ j = i),
    P.res (F.step f h) (p _) = p _

private def discrepancy (hp : F.Coherent P p) : F.TubeValue c G where
  val h := P.coord (p _) (P.res (F.door h) (p _))
  natural f _ _ _ _ e e' h h' x := by
    have sq : F.step f e ≫ F.door h' = F.door h ≫ F.step f e' :=
      F.stage_ext ((Category.comp_id f).trans (Category.id_comp f).symm)
    have w := P.coord_res (F.step f e) (p _) (P.res (F.door h') (p _))
    rw [hp, ← P.res_comp, sq, P.res_comp, hp] at w
    exact DFunLike.congr_fun w.symm x

private theorem descends [T2Space G] (d : F.TubeDetect c) (hp : F.Coherent P p)
    {X Y : (F.stage true c).Test} (f : X ⟶ Y) :
    P.res f (p Y) = p X := by
  have a {X : F.site.Test} {i j : F.idx X ⟶ c} (h : F.Agree true X i j) :
      P.res (F.door h) (p _) = p _ := by
    have e : P.coord (p _) (P.res (F.door h) (p _)) = 1 := by
      ext x
      refine d (F.discrepancy P p hp) 1 ?_ h x
      intro U i x
      have eq : F.door (F.agree_refl (X := U) true i) = 𝟙 _ := F.stage_ext rfl
      change P.coord (p _) (P.res (F.door (F.agree_refl true i)) (p _)) x = 1
      rw [eq,P.res_id,P.coord_self]; rfl
    rw [← P.act_coord (p _) (P.res _ _),e,P.act_one]
  have eq : f = F.door (F.agrees f) ≫ F.step (F.forget f) (j := F.label Y) rfl :=
    F.stage_ext (Category.id_comp _).symm
  erw [eq, P.res_comp, hp]
  exact a (F.agrees f)

end

private abbrev back (X : (F.stage true c).Test) :=
  F.point false (F.under X) (F.label X)

theorem simple_of_detect [F.Vertical] (d : F.TubeDetect c)
    (simple : SimpleSite (F.stage false c)) : SimpleSite (F.stage true c) := by
  let q := F.quot c
  constructor
  · intro M _ _ s nat
    obtain ⟨m,hm,u⟩ := simple.constant (fun X => s (q.obj X))
      (fun f x => by simpa only [locMap_map] using nat (q.map f) x)
    exact ⟨m,fun X => hm (F.back X), fun _ e => u _ fun X => e (q.obj X)⟩
  · intro G _ _ _ _ P
    obtain ⟨p,hp⟩ := simple.section_exists (P.pull q)
    refine ⟨fun X => p (F.back X), F.descends P (fun X => p (F.back X)) d ?_⟩
    intro X Y f i j h
    exact hp (F.upStep f h)

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame

end
end

/-!
## Cancellation near the diagonal (FC:over:tube)

f⊗b belongs to graphIdeal eps and b = 1 on the diagonal ⇒
f belongs to graphIdeal (eps).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open CategoryTheory Context Shadow

variable {k : Type} [Field k] {G : Ground} {g : Game G k}
local notation "pairs" => two G.Z ⊤
local notation "eps" => (Pattern.single (1 : G.Z) 0)



open Filter Topology

variable {A : Arena G} {s : Scores A g.R}

namespace OperatorRules

variable (rules : g.OperatorRules s)
include rules

private theorem small {b : g.Chart pairs} (diag : ∀ z, g.op₂ b z z = 1) :
    ∀ᶠ t in 𝓝 (1 : G.Z), ∀ x y, x / y = t → s.rank (g.op₂ b x y - 1) < 1 := by
  have ht : Tendsto (fun t => ![t,(1:G.Z)]) (𝓝 1) (𝓝 1) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · exact tendsto_id
    · exact tendsto_const_nhds
  filter_upwards [ht.eventually ((rules.read b).uc _ one_pos)] with t h
  rintro x y rfl
  specialize h ![y,y]
  have eq : ![x/y,(1:G.Z)] * ![y,y] = ![x,y] := by
    funext i; fin_cases i <;> simp
  rw [eq] at h
  change s.rank (g.op₂ b x y - g.op₂ b y y) < _ at h
  rwa [diag] at h

variable [s.Play g.model]

/-- Depth-zero over every incidence in the shrunken carrier. -/
private theorem incidence {b : g.Chart pairs} {U : Set G.Z}
    (h : ∀ t ∈ U, ∀ x y, x / y = t → s.rank (g.op₂ b x y - 1) < 1)
    (x y : G.Z) (χ) (hχ : χ ∈ G.incidence x y U) :
    s.nu χ (g.op₂ b x y) = 0 := by
  obtain ⟨d,hd,e⟩ := hχ
  have hs x : s.StrictAt (A.inc χ) (g.op₂ b x y) := (rules.strict b _).strictAt _
  apply s.depth_eq_zero (hs x)
  intro n
  have n' : s.tan (A.inc χ) (g.op₂ b (x*d) y) = 0 :=
    ((rules.read b).residue χ (by
      intro (i : Fin 2)
      fin_cases i <;> simp [mul_smul,hd])).trans n
  have z := s.rank_tan_le ((hs (x*d)).sub (s.strictAt_one _))
  rw [s.tan_sub (hs _) (s.strictAt_one _), n', s.tan_one,
    zero_sub,s.rank_neg,s.rank_one] at z
  exact not_lt.mpr z (h _ e _ _ rfl)

variable [G.Places] [G.IntersectionRules]

private theorem cancel {f b : g.Chart pairs}
    (diag : ∀ z, g.op₂ b z z = 1)
    (tensor : ∀ x y, s.TensorPair s s (g.op₂ f x y) (g.op₂ b x y) (g.op₂ (f*b) x y))
    (t : G.Soft g.depth eps (g.op₂ (f*b))) :
    G.Soft g.depth eps (g.op₂ f) := by
  obtain ⟨U,env,test⟩ := t
  obtain ⟨F,hF⟩ := (eps).exists_tightens
  obtain ⟨n,h,k⟩ := ((hF.eventually_margin env).and (hF.eventually_carrier
    (show {t | ∀ x y, x / y = t → s.rank (g.op₂ b x y - 1) < 1} ∈ 𝓝ˢ (eps).carrier by
      rw [Pattern.carrier_single, nhdsSet_singleton]
      exact rules.small diag))).exists
  refine ⟨_,hF.envelope n,fun x y => ?_⟩
  have a := test.mono h.le.2 x y
  constructor
  · intro pos
    have hb : s.rank (g.op₂ b x y) ≠ 0 := by
      intro e
      have : s.rank (g.op₂ b x y - 1) < 1 := k (Pattern.mem_carrier pos) x y rfl
      rwa [s.rank_eq_zero.mp e,zero_sub,s.rank_neg,s.rank_one,lt_self_iff_false] at this
    exact s.rank_eq_zero.mp ((mul_eq_zero.mp
      ((tensor x y).rank.symm.trans (s.rank_eq_zero.mpr (a.zero pos)))).resolve_right hb)
  · intro χ
    rw [rules.depth]
    have hf : s.Strict (g.op₂ f x y) := rules.strict f _
    have hb : s.Strict (g.op₂ b x y) := rules.strict b _
    by_cases hχ : χ ∈ G.incidence x y (F n).carrier
    · have d := (tensor x y).depth (A.inc χ) hf.rat hb.rat
        (EReal.bot_lt_zero.trans_le (hf.ok _)).ne'
        (EReal.bot_lt_zero.trans_le (hb.ok _)).ne'
      have e := a.depth χ
      rwa [rules.depth,Scores.nu,d,show s.depth (A.inc χ) (g.op₂ b x y) = 0 from
        rules.incidence (fun t ht => k ht) x y χ hχ, add_zero] at e
    · rw [Ground.IntersectionRules.zero hχ,EReal.coe_ennreal_zero]
      exact hf.ok _

/-- If the products all die on the tube chart, and b is 1 along the diagonal,
then f itself dies on the tube chart. -/
theorem cancel_tube [g.GraphRules] {f b : g.Chart pairs}
    (diag : ∀ z, g.op₂ b z z = 1)
    (mul : ∀ p, f * (g.stage pairs).rowMap p b ∈ g.graphIdeal ⊤ eps) :
    f ∈ g.graphIdeal ⊤ eps := by
  obtain ⟨I,hI⟩ := f.cover
  obtain ⟨J,hJ⟩ := b.cover
  let B := g.stage pairs
  obtain ⟨p,hp⟩ := B.row_avoiding _ (Pool.finite_small I)
  refine GraphRules.mem_iff.mpr (rules.cancel ?_ ?_ (GraphRules.mem_iff.mp (mul p)))
  · intro z
    change g.model.move _ (g.op₂ b z z) = 1
    rw [diag,map_one]
  · intro x y
    simp only [op₂,map_mul]
    apply s.tensorPair (((B.mem_word _ _).mp hI).supp _)
      (((B.mem_word _ _).mp (B.rowMap_mem hJ p)).supp _)
    rw [Finset.disjoint_left]
    intro i hi e
    obtain ⟨j,-,rfl⟩ := Finset.mem_map.mp e
    exact hp j hi

end OperatorRules
end OAI.NumberTheory.Langlands.FundamentalCurve.Game

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sample

variable {A R S Y ι : Type} [CommRing A] [CommRing R] [CommRing S]
  [TopologicalSpace Y] [T2Space Y]

open PrimeSpectrum

/-- Constancy via cancellation. `row` and `diag` live on the quotient
but `cancel` works upstairs. -/
theorem constant_of_cancel (q : A →+* R) (surj : Function.Surjective q)
    (row : ι → (R →+* R)) (diag : R →+* S)
    (cancel : ∀ f b : A, diag (q b) = 1 → (∀ i, q f * row i (q b) = 0) → q f = 0)
    {u : PrimeSpectrum R → Y} (c : Continuous u) (a : Y)
    (hrow : ∀ i p, u (comap (row i) p) = u p)
    (hd : ∀ p, u (comap diag p) = a)
    (p) : u p = a := by
  by_contra h
  obtain ⟨U,V,o,v,hu,hv,d⟩ := t2_separation h
  obtain ⟨f,hf,hf'⟩ := gate c o.isClosed_compl isClosed_singleton
    (Set.disjoint_singleton_right.mpr (not_not.mpr hu))
  obtain ⟨b,hb,hb'⟩ := gate c v.isClosed_compl isClosed_singleton
    (Set.disjoint_singleton_right.mpr (not_not.mpr hv))
  obtain ⟨f,rfl⟩ := surj f
  obtain ⟨b,rfl⟩ := surj b
  have db : diag (q b) = 1 := by
    rw [eq_comm, ← sub_eq_zero]
    apply eq_zero
    intro x
    simpa using (hb' (comap diag x) (hd x)).map
  have z : q f = 0 := by
    apply cancel _ _ db
    intro i
    apply mul_zero_of_dark
    intro x
    by_cases e : u x ∈ U
    · right
      exact (hb (comap (row i) x) (by rw [hrow]; exact Set.disjoint_left.mp d e)).map
    · exact .inl (hf _ e)
  exact (hf' p rfl).notMem (by simp [z])

end OAI.NumberTheory.Langlands.FundamentalCurve.Sample

end
end

/-!
## FC:over:simple: diagonal detects tube values
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Sites CategoryTheory Context Shadow

variable {k : Type} [Field k] {G : Ground} (g : Game G k)
local notation "pairs" => two G.Z ⊤
local notation "eps" => (Pattern.single (1 : G.Z) 0)

namespace Tubing

local notation "F" => (g.curve true)
local notation "one" => free G.Z 1
local notation "pin" i => Label.toOne (coord pairs i)


private abbrev cut := Cut.quotient g (g.seam (coord pairs 0) (coord pairs 1))

private abbrev chart : (F).site.Test :=
  (F).test (cut g).fiber (g.good_close true (fun _ _ => trivial) _)

private abbrev incl : chart g ⟶ g.grid true pairs := (cut g).incl

private theorem glue : (F).Agree true (chart g) (pin 0) (pin 1) :=
  fun _ => (F).rel_of_contact (((cut g).contact_iff (coord pairs 0) (coord pairs 1)).mpr
    (Cut.ker_quotient _).ge)

variable [g.GraphRules]

private theorem seam : (cut g).ker = g.graphIdeal ⊤ eps := by
  refine (Cut.ker_quotient _).trans ?_
  change (g.duo (coord pairs 0) (coord pairs 1) eps).on (g.origin pairs) = _
  rw [g.duo_eval, pair_coord]
  exact (GraphRules.keep (fun _ _ => loosen_act _) _).map _

private theorem factor {X : (F).site.Test} (f : X ⟶ g.grid true pairs)
    (h : (F).Agree true X ((F).subst f ≫ (pin 0)) ((F).subst f ≫ (pin 1))) :
    ∃ a : X ⟶ chart g, (F).subst a = (F).subst f ∧
      (coeff (baseMap a)).comp (cut g).val = coeff (baseMap f) := by
  have := g.tubeLaw true
  let X' := (g.curve false).test ((F).fiber X) trivial
  have e := (g.seam_le_ker_iff f (coord pairs 0) (coord pairs 1)).mpr
    ((F).rel_iff.mp (h 0))
  obtain ⟨a,b,c⟩ := (cut g).exists_lift (X := X') f ((Cut.ker_quotient _).le.trans e)
  refine ⟨a,b,?_⟩
  rw [← (cut g).coeff_incl]
  exact (congrArg coeff (baseMap_comp a (cut g).incl)).symm.trans
    (congrArg (fun t => coeff (baseMap t)) c)

private theorem row (p : (g.stage pairs).Rows) :
    ∃ a : chart g ⟶ chart g, (F).subst a = 𝟙 pairs ∧
      (coeff (baseMap a)).comp (cut g).val = (cut g).val.comp ((g.stage pairs).rowMap p) := by
  let f := incl g ≫ g.gridRow p
  have hf : (F).subst f = 𝟙 pairs := Category.id_comp _
  obtain ⟨a,b,c⟩ := factor g f (by rw [hf,Category.id_comp,Category.id_comp]; exact glue g)
  refine ⟨a,b.trans hf,c.trans ?_⟩
  rw [← (cut g).coeff_incl, ← g.coeff_gridRow (res := true)]
  exact congrArg coeff (baseMap_comp (incl g) (g.gridRow p))

private def rep : one ⟶ pairs := ⟨fun _ => coord one 0, fun _ _ _ => (one).part.refl _⟩

private theorem rep_pin (i) : rep ≫ (pin i) = 𝟙 one := by
  refine Context.hom_ext fun j => ?_
  have : j = 0 := @Subsingleton.elim (Fin 1) _ _ _
  rw [this,comp_label,Label.toOne_label,Subst.pull_coord]
  rfl

private theorem diag :
    ∃ a : g.grid true one ⟶ chart g, (F).subst a = rep ∧
      (coeff (baseMap a)).comp (cut g).val = g.map (g.plan rep) := by
  obtain ⟨a,b,c⟩ := factor g (g.gridSub (g.plan rep)) (by
    rw [g.subst_gridSub,rep_pin,rep_pin]; apply Frame.agree_refl)
  exact ⟨a,b,c.trans (g.coeff_gridSub _)⟩

omit [g.GraphRules] in
private theorem rep_read (b) (h : g.map (g.plan rep) b = 1) (z) :
    g.op₂ b z z = 1 := by
  have e : (rep (G := G)).act (fun _ => z) = ![z,z] := by
    funext i
    change (1:G.Z)*z = _
    rw [one_mul]
    change Fin 2 at i
    fin_cases i <;> rfl
  have k := g.read_map (g.plan rep) (fun _ => z) b
  rw [h,map_one,e] at k
  exact g.model.move_injective _ (k.symm.trans (map_one _).symm)

variable {M : Type} [TopologicalSpace M] [T2Space M]

private theorem chart_value
    [G.Places] [G.IntersectionRules] {A : Arena G} {s : Scores A g.R} [s.Play g.model]
    (rules : g.OperatorRules s) (u : (F).TubeValue one M) (m)
    (h : ∀ ⦃X : (F).site.Test⦄ (i : (F).idx X ⟶ one) x,
      u.val ((F).agree_refl _ i) x = m) (x) :
    u.val (glue g) x = m := by
  choose a ha rowa using row g
  obtain ⟨d,hd,diagd⟩ := diag g
  refine Sample.constant_of_cancel (cut g).val.toRingHom (cut g).onto
    (fun p => (coeff (baseMap (a p))).toRingHom) (coeff (baseMap d)).toRingHom ?_
    (u.val (glue g)).continuous m ?_ ?_ x
  · intro f b db t
    have r : g.map (g.plan rep) b = 1 := by rw [← diagd]; exact db
    change f ∈ (cut g).ker
    rw [seam g]
    apply rules.cancel_tube (rep_read g b r)
    intro p
    rw [← seam g]
    change (cut g).val _ = 0
    rw [map_mul, ← AlgHom.comp_apply, ← rowa]
    exact t p
  · intro p y
    exact u.natural (a p) (by rw [ha,Category.id_comp]) (by rw [ha,Category.id_comp])
      (glue g) (glue g) y
  · intro y
    exact (u.natural d (by rw [hd,rep_pin]) (by rw [hd,rep_pin])
      ((F).agree_refl _ (𝟙 one)) (glue g) y).trans (h _ _)

private theorem same_cluster {X : (F).site.Test} [Nontrivial X.base.unop] {i j}
    (h : (F).Contact X i j) : ((F).idx X).part.r i.leg j.leg := by
  by_contra hn
  have hx := (g.good_iff g.playable _).mp ((F).ok X)
  obtain ⟨d,hd,r⟩ := hx (pair i j) hn eps
  change d ∈ (F).contactIdeal X i j at hd
  rw [show (F).contactIdeal X i j = ⊥ from h, Ideal.mem_bot] at hd
  exact r.ne_zero hd

omit [g.GraphRules] in
private theorem combine {c : Context G.Z} (i j : c ⟶ one)
    (h : c.part.r (i.label 0).leg (j.label 0).leg) :
    ∃ v : c ⟶ pairs, v ≫ (pin 0) = i ∧ v ≫ (pin 1) = j := by
  let v : c ⟶ pairs := ⟨![i.label 0,j.label 0], by
    intro (a : Fin 2) (b : Fin 2) _
    fin_cases a <;> fin_cases b
    · exact c.part.refl _
    · exact h
    · exact c.part.symm h
    · exact c.part.refl _⟩
  refine ⟨v,?_,?_⟩ <;>
    refine Context.hom_ext fun a => ?_ <;>
    rw [show a = 0 from @Subsingleton.elim (Fin 1) _ _ _,
      comp_label,Label.toOne_label,Subst.pull_coord] <;> rfl

private theorem to_chart {X : (F).site.Test} [Nontrivial X.base.unop] {i j : (F).idx X ⟶ one}
    (h : (F).Agree true X i j) :
    ∃ a : X ⟶ chart g, (F).subst a ≫ (pin 0) = i ∧ (F).subst a ≫ (pin 1) = j := by
  have := g.tubeLaw true
  obtain ⟨v,rfl,rfl⟩ := combine i j (same_cluster g ((F).rel_iff.mp (h 0)))
  let f : X ⟶ g.grid true pairs :=
    (F).forget (g.hit ((F).point false X v))
  obtain ⟨a,b,-⟩ := factor g f h
  change (F).subst a = v at b
  exact ⟨a, by rw [b], by rw [b]⟩

theorem cogen :
    ∃ (Y : (F).site.Test) (i j : (F).idx Y ⟶ one),
      (F).Agree true Y i j ∧
      ∀ {X : (F).site.Test} [Nontrivial X.base.unop] {i' j' : (F).idx X ⟶ one},
        (F).Agree true X i' j' →
        ∃ a : X ⟶ Y, (F).subst a ≫ i = i' ∧ (F).subst a ≫ j = j' :=
  ⟨_, _, _, glue g, to_chart g⟩

variable [G.Places] [G.IntersectionRules] {A : Arena G} {s : Scores A g.R} [s.Play g.model]

theorem detect (rules : g.OperatorRules s) : (F).TubeDetect one := by
  intro N _ _ u m e X i j h x
  have := PrimeSpectrum.nontrivial x
  obtain ⟨a,b,c⟩ := to_chart g h
  exact (u.natural a b c h (glue g) x).symm.trans
    (chart_value g rules u m e _)

theorem over (rules : g.OperatorRules s) (simple : SimpleSite (g.stack one)) :
    SimpleSite ((F).pow 1) := by
  refine (F).simple_of_detect (detect g rules) ((F).simple_y ?_ simple)
  exact g.good_close true (fun _ _ => @Subsingleton.elim (Fin 1) _ _ _)

end Tubing
end OAI.NumberTheory.Langlands.FundamentalCurve.Game

end
end
