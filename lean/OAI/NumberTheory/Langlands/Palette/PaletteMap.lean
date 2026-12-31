module

public import OAI.NumberTheory.Langlands.CohomBridge
public import OAI.NumberTheory.Langlands.Hyper.RingH.Cross

/-!
# Morphisms on the cohomology ring
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Palette

open CategoryTheory Hyper
variable {C D E : Type 1} [SmallCategory C] [SmallCategory D] [SmallCategory E]
  {σ τ υ : ℂ →+* ℂ} {A B R : Arena}
  {L L' L'' : Type} [AddCommGroup L] [Module ℂ L]
  [AddCommGroup L'] [Module ℂ L'] [AddCommGroup L''] [Module ℂ L'']
  {T : Trial ℂ C L} {U : Trial ℂ D L'} {W : Trial ℂ E L''}
  {P : Palette A L} {Q : Palette B L'} {S : Palette R L''} {X : C} {Y : D} {Z : E}
  {J : GrothendieckTopology C} {I : GrothendieckTopology D} {O : GrothendieckTopology E}
  {F : D ⥤ C} {G : E ⥤ D}

/-- Data for morphisms of coefficient algebras over a functor. -/
structure Arrow (σ : ℂ →+* ℂ) (P : Palette A L) (T : Trial ℂ C L)
    (Q : Palette B L') (U : Trial ℂ D L') (F : D ⥤ C) where
  base : Arena.SHom σ A B
  trial : Trial.Map σ (T.pull F) U
  compat (x) : Q.σ (base.grade 2 x) = trial.lab (P.σ x)

namespace Arrow
variable (f : Arrow σ P T Q U F)

abbrev m (Y) : T.M.obj (F.obj Y) →ₛₗ[σ] U.M.obj Y := f.trial.mid.app Y

lemma fiber (Y) : P.Bridge T Q U f.base (f.m Y) :=
  ⟨_, f.trial.proj Y, f.compat⟩

variable [RingHomIsometric σ]

def map : CDGA.SHom σ ((P.stage T).V.pull F) (Q.stage U).V where
  app Y := (f.fiber Y).map
  degree Y := (f.fiber Y).isMap.degree
  one Y := (f.fiber Y).isMap.one
  mul Y := (f.fiber Y).isMap.mul
  comm Y := (f.fiber Y).isMap.comm
  natural {Y Y'} u x := by
    change (Q.stage U).V.res u _ = (f.fiber Y).map ((P.stage T).V.res (F.map u) x)
    rw [← Bridge.res_map, ← Bridge.res_map, Bridge.map_map, Bridge.map_map]
    exact Bridge.congr _ _ (fun _ => rfl) (f.trial.mid.natural u) x

lemma map_app (Y) : f.map.app Y = (f.fiber Y).map := rfl

lemma internal (Y) :
    ((P.stage T).internal.gr (F.obj Y)).SDegree ((Q.stage U).internal.gr Y) 0 (f.map.app Y) :=
  (f.fiber Y).internal

lemma map_entry (Y x) : f.map.app Y ((P.stage T).entry.app (F.obj Y) x) =
    (Q.stage U).entry.app Y (f.trial.kern.app Y x) :=
  (f.fiber Y).entry (f.trial.incl Y x)

variable (p : Lifts F I J)

def onH := RingH.cross p f.map

lemma one : f.onH p 1 = 1 := RingH.cross_one ..

lemma mul (x y) : f.onH p (x*y) = f.onH p x * f.onH p y := RingH.cross_mul ..

lemma degree : ((P.stage T).ambient J).SDegree ((Q.stage U).ambient I).toGrade 0 (f.onH p) :=
  RingH.degree_cross ..

lemma diagonal {x} (hx : x ∈ (P.stage T).diagonal J) : f.onH p x ∈ (Q.stage U).diagonal I :=
  RingH.cross_diagonal p f.map _ _
    (fun t => ⟨umap σ t, Units.ext (Arena.SHom.inv _)⟩) f.internal hx

lemma on_mark (h : T.Good J) (g : U.Good I) (l) :
    f.onH p ((P.stage T).mark h l) = (Q.stage U).mark g (f.trial.lab l) := by
  rw [mark_apply, mark_apply]
  exact RingH.cross_entry p f.map f.trial h g _ _ (fun Y x => (f.map_entry Y x).symm) l

lemma on_base (x) : f.onH p ((P.stage T).base J x) = (Q.stage U).base I (f.base x) := by
  induction x using A.signed.induction with
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | homog _ _ hx =>
    rw [base_eq, base_eq]
    exact RingH.Rep.cross p f.map
      ((P.stage T).sections.rep J hx)
      ((Q.stage U).sections.rep I (f.base.homog hx)) (fun Y => (f.fiber Y).base _)

def hom (f : Arrow (.id ℂ) P T Q U F) (p : Lifts F I J) :
    ((P.stage T).ambient J).Hom ((Q.stage U).ambient I) where
  toAlgHom := AlgHom.ofLinearMap (f.onH p) (f.one p) (f.mul p)
  degree := (f.degree p).degree

lemma identity (f : Arrow (.id ℂ) P T P T (𝟭 C))
    (e : ∀ x, f.base x = x) (m : ∀ X x, f.m X x = x) (x) :
    f.onH (Lifts.id (J := J)) x = x :=
  RingH.cross_identity f.map (fun X y =>
    ((f.fiber X).congr (Bridge.id (X := X)) e (m X) y).trans (Bridge.id_map y)) x

def id (P : Palette A L) (T : Trial ℂ C L) : Arrow (.id ℂ) P T P T (𝟭 C) where
  base := Arena.SHom.id A
  trial := Trial.Map.id T
  compat _ := rfl

lemma id_onH (x) : (id P T).onH (Lifts.id (J := J)) x = x :=
  identity _ (fun _ => rfl) (fun _ _ => rfl) x

variable [RingHomIsometric τ] [RingHomCompTriple σ τ υ] [RingHomIsometric υ]

lemma comp (g : Arrow τ Q U S W G) (q : Lifts G O I) (h : Arrow υ P T S W (G ⋙ F))
    (e : ∀ x, g.base (f.base x) = h.base x)
    (m : ∀ Z x, g.m Z (f.m (G.obj Z) x) = h.m Z x) (x) :
    g.onH q (f.onH p x) = h.onH (p.comp q) x := by
  refine RingH.cross_cross p f.map q g.map h.map (fun Z y => ?_) x
  rw [map_app, map_app, Bridge.map_map]
  exact Bridge.congr ((g.fiber Z).comp (f.fiber (G.obj Z))) (h.fiber Z) e (m Z) y

variable {A' : Arena} {M : Type} [AddCommGroup M] [Module ℂ M] {T' : Trial ℂ C M}
  {P' : Palette A' M} {W' : Trial ℂ D L''}
  {ρ δ : ℂ →+* ℂ} [RingHomIsometric ρ] [RingHomIsometric δ] [RingHomCompTriple ρ δ υ]
  (b : Arrow τ Q U S W' (𝟭 D)) (a : Arrow ρ P T P' T' (𝟭 C)) (g : Arrow δ P' T' S W' F)
  (e : ∀ x, b.base (f.base x) = g.base (a.base x))
  (hm : ∀ Y x, b.m Y (f.m Y x) = g.m Y (a.m (F.obj Y) x))

include υ e hm

lemma square (x) : b.onH Lifts.id (f.onH p x) =
    g.onH p (a.onH Lifts.id x) := by
  refine RingH.cross_square p f.map b.map a.map g.map (fun Y y => ?_) x
  refine ((f.fiber Y).map_map (b.fiber Y) y).trans (Eq.trans ?_
    (((a.fiber (F.obj Y)).map_map (g.fiber Y) y).symm))
  exact Bridge.congr ((b.fiber Y).comp (f.fiber Y))
    ((g.fiber Y).comp (a.fiber (F.obj Y))) e (hm Y) y
end Arrow
variable (P T)

private lemma grade_sign : (A.spin (-1)).grade 2 = .id _ _ := by
  refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
  change A.gr.grade.scale (-1) x.val = x.val
  rw [x.prop]; norm_num

private lemma mapQ_sign (q) :
    (A.spin (-1)).mapQ q = -A.labelGr.scale (-1) q := by
  rw [Arena.SHom.mapQ, grade_sign]
  change A.gradQ.scale (-1) q = -(((-1:ℂ) ^ (1:ℤ)) • A.gradQ.scale (-1) q)
  simp

def sign : Arrow (.id ℂ) P T P T (𝟭 C) where
  base := A.spin (-1)
  trial := Trial.Map.id T
  compat x := by rw [grade_sign]; rfl

lemma signFiber (X) : P.Bridge T P T (A.spin (-1)) (.id (M := T.M.obj X)) :=
  (P.sign T).fiber X

lemma sign_packets (x : P.family.packets T X) :
    (P.signFiber T X).packets x = -(P.family.packetGr T X).scale (-1) x := by
  refine P.family.packets_ext T ?_ fun φ => ?_
  · rw [Bridge.label, mapQ_sign, map_neg (P.family.label T), Family.label_scale]
  · have : P.family.args.scale (-1) φ = -(A.spin (-1)).arg φ := by
      rw [A.testGr_scale]
      ext
      simp [Arena.SHom.arg_apply, Arena.spin_apply]
    rw [Bridge.valF, map_neg (P.family.valF T), LinearMap.neg_apply, Family.valF_scale, this, map_neg, neg_neg]
    rfl

lemma sign_map (x : (P.stage T).V.obj X) :
    (P.signFiber T X).map x = ((P.stage T).internal.gr X).scale (-1) x := by
  induction x using P.induction T X with
  | base x =>
    induction x using A.signed.induction with
    | homog i x hx =>
      rw [Bridge.base]
      change (P.stage T).sections.app X (A.signed.scale (-1) x) = _
      rw [hx, map_smul]
      exact (P.slot.internal_base T A.relation X hx (-1)).symm
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]
  | gen x =>
    induction x using (P.family.packetGr T X).induction with
    | homog i x hx =>
      have he : ((P.stage T).internal.gr X).Homog (i+1) (P.gen T X x) :=
        P.slot.internal_gen T A.relation X hx
      rw [Bridge.gen, sign_packets, he, hx, map_neg (P.gen T X), map_smul,
        zpow_add₀ (Units.ne_zero _)]
      simp
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul _ _ hx hy => rw [(P.signFiber T X).isMap.mul, hx, hy, (P.stage T).internal.mul]

lemma sign_onH (x : RingH J (P.stage T).V) :
    (P.sign T).onH Lifts.id x = RingH.post ((P.stage T).internal.actAlg (-1)) x := by
  rw [Arrow.onH, RingH.cross_linear, RingH.pull_id]
  let v : Cycle (P.stage T).V.coeff (P.stage T).V.coeff 0 :=
    (P.sign T).map.hom.cycle
  have : v = ((P.stage T).internal.actAlg (-1)).cycle :=
    Cycle.ext fun _ x => P.sign_map T x
  change RingH.ofH (H.post v (RingH.ofH.symm x)) = _
  rw [this]
  rfl

end OAI.NumberTheory.Langlands.Palette
