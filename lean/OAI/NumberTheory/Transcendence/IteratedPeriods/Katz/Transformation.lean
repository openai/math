module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Katz.SimultaneousJets
public import OAI.NumberTheory.Transcendence.Geo.Topos.Pull

/-! # Transformation law

The connecting maps descend from a simultaneous roof.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Katz

open CategoryTheory

variable {ι J : Type} [SmallCategory J] {S T : Sites.{0} J}
  {A B C : Coeffs.{0,0} S} (L : Roof ι A B)

abbrev atC (A : Coeffs.{0,0} S) (j z) := (A.obj j).stalk z

namespace Roof

variable [Fintype ι]

/-- Descent criterion for a chain map to C. f is proposed map on
the absolute summand (no need to show separately that it kills
Fil²), g that on the relative summands. -/
def Descends (f : A.Hom C) (g : ι → Graded B C) : Prop :=
  ∀ j z, ∃ π w, SplitExtension π w (point L.p j z) (fun i => point (L.q i) j z)
    (point L.ab j z) (fun i => (L.rel i).f j z) ∧
    ∀ i {n m} (e : n+1=m) x,
      (atC C j z).d e ((g i).f j z n (π.f n x)) =
        (g i).f j z m ((atC B j z).d e (π.f n x)) - eval f j z m (w i e x)

-- Auxiliary presentation
def both (f : A.Hom C) (g : ι → Graded B C) (j z n) :
    (atC A j z).E n × (ι → (atC B j z).E n) →+ (atC C j z).E n where
  toFun x := eval f j z n x.1 + ∑ i, (g i).f j z n (x.2 i)
  map_zero' := by simp
  map_add' := by
    intro x y; simp [Finset.sum_add_distrib]; abel
lemma both_eq (f : A.Hom C) (g : ι → Graded B C) (j z n x) :
    both f g j z n x = eval f j z n x.1 + ∑ i, (g i).f j z n (x.2 i) := rfl

lemma both_map (f : A.Hom C) (g : ι → Graded B C) (j n) :
    (((A.obj j).sheets n).prod (Sheets.pi fun _ : ι => (B.obj j).sheets n)).Map
      ((C.obj j).sheets n) (fun z => both f g j z n) := by
  classical
  intro U x hx
  simp only [both_eq]
  apply Sheets.Additive.add inferInstance ((f.app j).map n hx.1)
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Sheets.good_zero _ _
  | @insert i s h ih =>
    simp only [Finset.sum_insert h]
    exact Sheets.Additive.add inferInstance ((g i).map j n (hx.2 i)) ih

lemma both_move (f : A.Hom C) (g : ι → Graded B C) {j k} (e : j ⟶ k) (z n x) :
    (C.atPt e z).f n (both f g k (S.map e z) n x) =
      both f g j z n ((A.atPt e z).f n x.1, fun i => (B.atPt e z).f n (x.2 i)) := by
  simp [both_eq,eval,point,f.commute_apply,Graded.commute]

namespace Descends
variable {L} {f : A.Hom C} {g : ι → Graded B C}
  (h : L.Descends f g)
include h

lemma surj (j z n) : Function.Surjective (both L.ab L.rel j z n) := by
  obtain ⟨_,_,s,_⟩ := h j z
  intro x
  obtain ⟨a,e⟩ := s.decompose x
  exact ⟨(a,_),e⟩

lemma ker (j z n) : (both L.ab L.rel j z n).ker ≤ (both f g j z n).ker := by
  classical
  obtain ⟨π,w,s,E⟩ := h j z
  rintro ⟨x,y⟩ e
  change (point L.ab j z).f n x +
      SplitExtension.lift (fun i => (L.rel i).f j z) y = 0 at e
  obtain rfl : y = 0 := by
    funext i
    have t := congrArg ((point (L.q i) j z).f n) e
    rwa [map_add,s.q_ab,s.q_lift,zero_add,map_zero] at t
  simp only [SplitExtension.lift,Pi.zero_apply,map_zero,Finset.sum_const_zero,add_zero] at e
  change both f g j z n (x,0) = 0
  simp only [both_eq,Pi.zero_apply,map_zero,Finset.sum_const_zero,add_zero]
  obtain ⟨a,rfl⟩ := (s.first (sub_add_cancel n 1) x).mp (by rw [← s.p_ab,e,map_zero])
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  simpa [(s.second _ a).mp e i] using (E i (sub_add_cancel n 1) (a i)).symm

def map (j z n) := (both L.ab L.rel j z n).liftOfSurjective (h.surj j z n)
  ⟨both f g j z n,h.ker j z n⟩

lemma map_both (j z n x) :
    h.map j z n (both L.ab L.rel j z n x) = both f g j z n x :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..

def graded : Graded L.K C where
  f := h.map
  map j n := (both_map L.ab L.rel j n).of_surjective (fun z => h.surj j z n) (by
    simp only [map_both]
    exact both_map f g j n)
  commute e z n x := by
    obtain ⟨y,rfl⟩ := h.surj _ _ _ x
    rw [map_both,both_move,both_move,map_both]

lemma map_ab (j z n x) :
    h.map j z n (eval L.ab j z n x) = eval f j z n x := by
  simpa [both_eq] using h.map_both j z n (x,0)

lemma map_rel (i j z n x) :
    h.map j z n ((L.rel i).f j z n x) = (g i).f j z n x := by
  classical
  simpa [both_eq,apply_ite] using h.map_both j z n (0,fun k => if k=i then x else 0)

lemma generators {j z n} {M : (atC L.K j z).E n → Prop}
    (add : ∀ x y, M x → M y → M (x+y))
    (ab : ∀ x, M (eval L.ab j z n x))
    (rel : ∀ i x, M ((L.rel i).f j z n x)) x : M x := by
  obtain ⟨a,rfl⟩ := h.surj _ _ _ x
  exact add _ _ (ab _) (Finset.sum_induction _ _ add (by simpa using ab 0) (fun i _ => rel ..))

lemma d (j z) {n m} (e : n+1=m) x :
    (atC C j z).d e (h.map j z n x) = h.map j z m ((atC L.K j z).d e x) := by
  obtain ⟨π,w,s,E⟩ := h j z
  induction x using h.generators with
  | add x y hx hy => simp [hx,hy]
  | ab x => rw [map_ab,(point f j z).comm,(point L.ab j z).comm,map_ab]
  | rel i x =>
    obtain ⟨y,rfl⟩ := s.surj n x
    rw [map_rel,E,s.diff,map_sub,map_ab,map_rel]

def hom : L.K.Hom C := Katz.hom h.graded h.d

lemma hom_ab (j z n x) :
    eval h.hom j z n (eval L.ab j z n x) = eval f j z n x := h.map_ab ..

lemma hom_rel (i j z n x) :
    eval h.hom j z n ((L.rel i).f j z n x) = (g i).f j z n x := h.map_rel ..

end Descends
end Roof

namespace Graded
variable (f : Graded A B) (p : T.Map S)

lemma aux {j k} (e : j ⟶ k) (z n y)
    (a : atC A k y ⟶ₖ atC A j z) (b : atC B k y ⟶ₖ atC B j z)
    (h : y = S.map e z) (ha : HEq a (A.atPt e z)) (hb : HEq b (B.atPt e z)) x :
    b.f n (f.f k y n x) = f.f j z n (a.f n x) := by
  subst y
  rw [eq_of_heq ha, eq_of_heq hb]
  exact f.commute e z n x

def pull : Graded (p.pullCoeffs A) (p.pullCoeffs B) where
  f j z := f.f j (p.app j z)
  map j n := (p.app j).pull_map (f.map j n)
  commute {j k} e z n x :=
    aux f e (p.app j z) n (p.app k (T.map e z))
      ((p.pullCoeffs A).atPt e z) ((p.pullCoeffs B).atPt e z)
      (congrArg (fun u => u z) (p.naturality e).symm)
      (CxSh.Arrow.app_heq_of_eq ((p.pullArrow A).naturality e) z)
      (CxSh.Arrow.app_heq_of_eq ((p.pullArrow B).naturality e) z) x

end Graded

def Roof.pull (p : T.Map S) : Roof ι (p.pullCoeffs A) (p.pullCoeffs B) where
  K := p.pullCoeffs L.K
  p := L.p.pull p
  q i := (L.q i).pull p
  ab := L.ab.pull p
  rel i := (L.rel i).pull p

end OAI.NumberTheory.Transcendence.IteratedPeriods.Katz

/-! ## Transformation law for roof connections -/

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Katz

open CategoryTheory CDGACoeffs

variable {ι J : Type} [SmallCategory J] {S T : Sites.{0} J}
  {A B C : Coeffs.{0,0} S}

def Graded.pre (g : Graded B C) (f : A.Hom B) : Graded A C where
  f j z n := (g.f j z n).comp (eval f j z n)
  map j n _ _ h := g.map j n ((f.app j).map n h)
  commute e z n x := by simp [eval,point,g.commute,f.commute_apply]

lemma eval_comp (g : B.Hom C) (f : A.Hom B) (j z n x) :
    eval (g.comp f) j z n x = eval g j z n (eval f j z n x) := rfl

lemma by_eval {f g : A.Hom B} (h : ∀ j z n x, eval f j z n x = eval g j z n x) : f = g :=
  Coeffs.Hom.ext fun j => CxSh.Hom.ext fun z => Cx.Hom.ext (h j z)

variable [Fintype ι]

lemma eval_sum (f : ι → A.Hom B) (j z n x) :
    eval (∑ i, f i) j z n x = ∑ i, eval (f i) j z n x :=
  map_sum (⟨⟨fun h : A.Hom B => eval h j z n x,rfl⟩,fun _ _ => rfl⟩ : _ →+ _) f _

lemma hcell_sum (f : ι → A.Hom B) (W : Cell J) (d x) :
    (∑ i, f i).hcell W d x = ∑ i, (f i).hcell W d x :=
  map_sum (⟨⟨fun h : A.Hom B => h.hcell W d x,by rw [Coeffs.Hom.hcell_zero]; rfl⟩,
    fun _ _ => DFunLike.congr_fun (Coeffs.Hom.hcell_add ..) x⟩ : _ →+ _) f _

namespace Roof

variable {X Y : CDGACoeffs.{0,0} S} {D : CDGACoeffs.JetData X Y}

def Transforms (L : Roof ι A B) (G : D.Good)
    (f : A.Hom X.cx) (g : B.Hom Y.cx) (c : ι → B.Hom Y.cx) : Prop :=
  ∀ j z, ∃ π w, SplitExtension π w (point L.p j z) (fun i => point (L.q i) j z)
    (point L.ab j z) (fun i => (L.rel i).f j z) ∧
    (∀ n x, eval D.π.cxHom j z n (eval f j z n x) =
      eval g j z n (π.f n x)) ∧
    ∀ i {n m} (e : n+1=m) x, eval f j z m (w i e x) =
      (G j z).incl e (eval (c i) j z n (π.f n x))

namespace Transforms
variable {L : Roof ι A B} {G : D.Good}
  {f : A.Hom X.cx} {g : B.Hom Y.cx} {c : ι → B.Hom Y.cx}
  (h : L.Transforms G f g c)
include h

lemma desc : L.Descends (G.unit.comp f) (fun i => (relOne G).pre (c i)) := by
  intro j z
  obtain ⟨π,w,s,_,E⟩ := h j z
  refine ⟨π,w,s,?_⟩
  intro i n m e x
  apply Prod.ext
  · let a : (atC X.cx j z).E m := (G j z).incl e (eval (c i) j z n (π.f n x))
    change ((atC X.cx j z).d e 0 - a) =
      (0 - eval f j z m (w i e x))
    rw [map_zero, E]
  · change (atC Y.cx j z).d e (eval (c i) j z n (π.f n x)) =
      eval (c i) j z m _ - 0
    rw [sub_zero,(point (c i) j z).comm]

lemma p : G.p.comp h.desc.hom = g.comp L.p := by
  apply by_eval
  intro j z n x
  obtain ⟨π,w,s,E,_⟩ := h j z
  rw [eval_comp,eval_comp]
  induction x using h.desc.generators with
  | add x y hx hy => simp [hx,hy]
  | ab x =>
    rw [Descends.hom_ab,s.p_ab]
    exact E n x
  | rel i x =>
    rw [Descends.hom_rel,s.p_rel,map_zero]
    exact map_zero (eval D.π.cxHom j z n)

lemma q : G.q.comp h.desc.hom = ∑ i, (c i).comp (L.q i) := by
  classical
  apply by_eval
  intro j z n x
  obtain ⟨π,w,s,_⟩ := h j z
  rw [eval_comp]
  induction x using h.desc.generators with
  | add x y hx hy => simp [hx,hy]
  | ab x =>
    rw [Descends.hom_ab,eval_sum]
    symm
    exact Finset.sum_eq_zero fun i _ => by rw [eval_comp,s.q_ab,map_zero]
  | rel i x =>
    rw [Descends.hom_rel,eval_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [eval_comp,s.q_rel,ite_eq_left rfl]; rfl
    · intro k _ n
      rw [eval_comp,s.q_rel,ite_eq_right n,map_zero]

lemma conn (r : D.Regular) (W : Cell J) (d x) :
    D.conn W d (g.hcell W d (L.p.hcell W d x)) =
      ∑ i, (c i).hcell W d ((L.q i).hcell W d x) := by
  rw [← AddMonoidHom.comp_apply, ← Coeffs.Hom.hcell_comp, ← h.p,
    Coeffs.Hom.hcell_comp, AddMonoidHom.comp_apply, CDGACoeffs.JetData.conn_p r,
    ← AddMonoidHom.comp_apply, ← Coeffs.Hom.hcell_comp,h.q,hcell_sum]
  simp [Coeffs.Hom.hcell_comp]

end Transforms
end Roof

lemma hcell_pull (p : T.Map S) (f : A.Hom B) (W : Cell J) (d x) :
    (f.pull p).hcell W d ((p.pullArrow A).hcell W d x) =
      (p.pullArrow B).hcell W d (f.hcell W d x) := by
  rw [← Coeffs.Hom.hcell_arrow, ← Coeffs.Hom.hcell_arrow f]
  exact Coeffs.Arrow.hcell_square (f.pull_square p) _ _ _

variable {N : Coeffs.{0,0} T}

def desc (u : A.Arrow N) : (u.base.pullCoeffs A).Hom N :=
  (u.base.isPull_pullArrow A).descend u rfl

lemma desc_eval (u : A.Arrow N) (j z n x) :
    eval (desc u) j z n x = ((u.app j).app z).f n x :=
  let e := (u.base.isPull_pullArrow A).descend_comp u rfl
  DFunLike.congr_fun (congrArg (fun f => Cx.Hom.f f n) (eq_of_heq
    (CxSh.Arrow.app_heq_of_eq (congrArg (fun f => f.app j) e) z))) x

lemma hcell_desc (u : A.Arrow N) (W : Cell J) (d x) :
    (desc u).hcell W d ((u.base.pullArrow A).hcell W d x) =
      u.hcell W d x := by
  rw [← Coeffs.Hom.hcell_arrow, ← AddMonoidHom.comp_apply,
    ← Coeffs.Arrow.hcell_comp,desc,(u.base.isPull_pullArrow A).descend_comp u rfl]

variable {X Y : CDGACoeffs.{0,0} T} {D : CDGACoeffs.JetData X Y}
  {R : Type} [CommRing R] [Y.cx.Scalar R]
  {L : Roof ι A B} {u : B.Arrow Y.cx} {c : ι → R}

lemma transform_pull {f : (u.base.pullCoeffs A).Hom X.cx}
    (r : D.Regular)
    (h : (L.pull u.base).Transforms r.good f (desc u)
      (fun i => (Y.cx.smulMap (c i)).comp (desc u)))
    (W : Cell J) (d x) :
    D.conn W d (u.hcell W d (L.p.hcell W d x)) =
      ∑ i, c i • u.hcell W d ((L.q i).hcell W d x) := by
  have a : D.conn W d ((desc u).hcell W d ((L.p.pull u.base).hcell W d
      ((u.base.pullArrow L.K).hcell W d x))) =
      ∑ i, ((Y.cx.smulMap (c i)).comp (desc u)).hcell W d
        (((L.q i).pull u.base).hcell W d ((u.base.pullArrow L.K).hcell W d x)) :=
    h.conn r W d ((u.base.pullArrow L.K).hcell W d x)
  simpa only [hcell_pull,Coeffs.Hom.hcell_comp,AddMonoidHom.comp_apply,
    Coeffs.hcell_smulMap,hcell_desc] using a

end OAI.NumberTheory.Transcendence.IteratedPeriods.Katz
