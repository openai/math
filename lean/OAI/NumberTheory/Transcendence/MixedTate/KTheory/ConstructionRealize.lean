module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ConstructionAdditivity

/-!
# Realization in the input

For a functor `P` from probed categories to complexes, we apply it to
a simplicial probed category X then take the direct-sum total complex:
`Realize.obj P X`. This preserves degreewise homotopy cartesian squares.

This file proves a criterion `k_qiso`: if f : X → Y between inputs
with biproducts induces an equivalence of the raw diagonal spaces
in each degree (as X ranges simplicially), then it induces an
equivalence of k after realization in the input direction. Equivalence
here means rational homology equivalence.

Also: criteria about cartesian squares, for the relative arguments.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits Opposite Simplicial

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction.Realize
open Cx SC

abbrev Input := SimplicialObject PCat
abbrev Recipe := PCat ⥤ Cx.{0}

variable {C D : PCat} {A B X Y Z : Input} {P Q : Recipe}

def faces (P : Recipe) (X : Input) :
    BackSemi (fun n => P.obj (X.obj (op ⦋n⦌))) where
  face j := P.map (X.δ j)
  face_face h := by
    change P.map _ ≫ P.map _ = P.map _ ≫ P.map _
    simp only [← P.map_comp, X.δ_comp_δ h]

abbrev tower (P : Recipe) (X : Input) := (faces P X).tower
abbrev obj (P : Recipe) (X : Input) := (tower P X).tot

def towerMap (P : Recipe) (f : X ⟶ Y) : (tower P X).Hom (tower P Y) :=
  (faces P X).hom (faces P Y) (fun _ => P.map (f.app _)) fun j => by
    change P.map _ ≫ P.map _ = P.map _ ≫ P.map _
    rw [← P.map_comp, ← P.map_comp, SimplicialObject.δ, SimplicialObject.δ, f.naturality]


def map (P : Recipe) (f : X ⟶ Y) : obj P X ⟶ obj P Y :=
  (towerMap P f).tot

lemma map_comp (P : Recipe) (f : X ⟶ Y) (g : Y ⟶ Z) :
    map P (f ≫ g) = map P f ≫ map P g := by
  have e : towerMap P (f ≫ g) = (towerMap P g).comp (towerMap P f) :=
    BackTower.Hom.ext fun _ => P.map_comp _ _
  rw [map, e]
  exact BackTower.Hom.tot_comp ..

lemma map_qiso (P : Recipe) (f : X ⟶ Y)
    (h : ∀ a, (P.map (f.app a)).Qiso) : (map P f).Qiso :=
  (towerMap P f).qiso_tot fun _ => h _

lemma cart (P : Recipe) (t : A ⟶ B) (l : A ⟶ X) (r : B ⟶ Y) (b : X ⟶ Y)
    (h : ∀ a, IsCart (P.map (t.app a)) (P.map (l.app a))
                          (P.map (r.app a)) (P.map (b.app a))) :
    IsCart (map P t) (map P l) (map P r) (map P b) :=
  BackTower.Hom.isCart_tot _ _ _ _ fun _ => h _

lemma map_vanish (P : Recipe) (f : X ⟶ Y)
    (h : ∀ a, P.map (f.app a) = 0) : map P f = 0 := by
  ext
  simp [map, towerMap, h]


abbrev constant (C : PCat) : Input := (Functor.const _).obj C

def constMap (t : C ⟶ D) : constant C ⟶ constant D := (Functor.const _).map t

def unit (P : Recipe) (C : PCat) : P.obj C ⟶ obj P (constant C) :=
  (tower P (constant C)).ι

lemma unit_natural (P : Recipe) (t : C ⟶ D) :
    unit P C ≫ map P (constMap t) = P.map t ≫ unit P D :=
  BackTower.tot_ι (towerMap P (constMap t))

lemma unit_qiso : (unit P C).Qiso := by
  have e : faces P (constant C) = BackSemi.const (P.obj C) :=
    BackSemi.ext (by funext _ _; exact P.map_id _)
  change (faces P (constant C)).tower.ι.Qiso
  rw [e]
  exact BackSemi.qiso_const_ι _

def includeMap (P : Recipe) (f : constant C ⟶ X) : P.obj C ⟶ obj P X :=
  unit P C ≫ map P f

lemma include_qiso (P : Recipe) (f : constant C ⟶ X)
    (h : ∀ a, (P.map (f.app a)).Qiso) : (includeMap P f).Qiso :=
  (map_qiso _ _ h).comp unit_qiso

lemma include_natural (P : Recipe) {t : C ⟶ D} {l : constant C ⟶ X}
    {r : constant D ⟶ Y} {b : X ⟶ Y}
    (h : l ≫ b = constMap t ≫ r) :
    includeMap P l ≫ map P b = P.map t ≫ includeMap P r := by
  rw [includeMap, Category.assoc, ← map_comp, h, map_comp,
    ← Category.assoc, unit_natural, Category.assoc]
  rfl


lemma include_cart (P : Recipe) (t : C ⟶ D) (l : constant C ⟶ X)
    (r : constant D ⟶ Y) (b : X ⟶ Y)
    (h : ∀ a, IsCart (P.map t) (P.map (l.app a)) (P.map (r.app a)) (P.map (b.app a))) :
    IsCart (P.map t) (includeMap P l) (includeMap P r) (map P b) :=
  (IsCart.of_vert (unit_natural P t).symm unit_qiso unit_qiso).paste_vert
    (cart P (constMap t) l r b h)

/-! ## Closure properties -/

def towerPost (u : P ⟶ Q) (X : Input) : (tower P X).Hom (tower Q X) :=
  (faces P X).hom (faces Q X) (fun _ => u.app _) fun _ => (u.naturality _).symm

def post (u : P ⟶ Q) (X : Input) : obj P X ⟶ obj Q X := (towerPost u X).tot

lemma natural (u : P ⟶ Q) (f : X ⟶ Y) :
    map P f ≫ post u Y = post u X ≫ map Q f :=
  BackTower.Hom.square_tot (BackTower.Hom.ext fun _ => u.naturality _)

variable {f : X ⟶ Y}

def Good (f : X ⟶ Y) (P : Recipe) : Prop := (map P f).Qiso

lemma good_iff (u : P ⟶ Q)
    (l : ∀ a, (u.app (X.obj a)).Qiso)
    (r : ∀ a, (u.app (Y.obj a)).Qiso) :
    Good f P ↔ Good f Q :=
  qiso_iff_square (natural u f).symm
    ((towerPost u X).qiso_tot fun _ => l _)
    ((towerPost u Y).qiso_tot fun _ => r _)


lemma qiso_acyclic {S T : Cx.{0}} {u : S ⟶ T}
    (s : S.Acyclic) (t : T.Acyclic) : u.Qiso :=
  fun _ => ⟨fun _ _ _ => (s _).allEq _ _, fun _ => ⟨0, (t _).allEq _ _⟩⟩

lemma good_acyclic (h : ∀ C, (P.obj C).Acyclic) : Good f P :=
  map_qiso _ _ fun _ => qiso_acyclic (h _) (h _)

lemma good_exact {R : Recipe} (u : P ⟶ Q) (v : Q ⟶ R)
    (h : ∀ C, ShortExact (u.app C) (v.app C)) :
    (Good f Q → Good f R → Good f P) ∧
    (Good f P → Good f R → Good f Q) ∧
    (Good f P → Good f Q → Good f R) := by
  have s (Z) : ShortExact (post u Z) (post v Z) :=
    BackTower.Hom.shortExact_tot _ _ fun _ => h _
  have m := (s X).maps (s Y) _ _ _ (natural u f) (natural v f)
  exact ⟨m.left, m.mid, m.right⟩

lemma Good.pos (h : Good f P) : Good f (shiftF P 1) :=
  (good_exact (coneF.ι (𝟙 P)) (coneF.π _) (fun _ => cone.shortExact _)).2.2 h
    (good_acyclic fun _ => cone.acyclic_iff.mpr Hom.qiso_id)

lemma Good.neg (h : Good f P) : Good f (shiftF P (-1)) :=
  (good_exact (fiberF.ι (𝟙 P)) (fiberF.π _) (fun _ => fiber.shortExact _)).1
    (good_acyclic fun _ => fiber.acyclic_iff.mpr Hom.qiso_id) h

lemma good_cone (u : P ⟶ Q) (p : Good f P) (q : Good f Q) : Good f (coneF u) :=
  (good_exact (coneF.ι u) (coneF.π u) (fun _ => cone.shortExact _)).2.1 q p.pos

section
variable {I : Type} (R : I → Recipe)

def distribute (X : Input) :
    sum (fun a => obj (R a) X) ⟶ obj (sumF R) X :=
  sum.desc fun a => post (sumF.ι R a) X

lemma distribute_proj (a : I) :
    distribute R X ≫ post (sumF.π R a) X = sum.π _ a := by
  refine sum.hom_ext fun b => ?_
  rw [distribute, comp_eq, Hom.comp_assoc, sum.desc_ι]
  obtain rfl|h := eq_or_ne a b
  · ext; simp [post, towerPost]
  · ext; simp [post, towerPost, h]

lemma distribute_qiso : (distribute R X).Qiso := by
  refine Hom.qiso_of_bijective _ fun i => ⟨?_, ?_⟩
  · intro x y h
    refine sum.ext fun a => ?_
    rw [← distribute_proj]; simp [h]
  · intro x
    change x ∈ ((distribute R X).f i).range
    induction x using BackTower.induction with
    | zero => exact zero_mem _
    | add _ _ p q => exact add_mem p q
    | entry n y =>
      induction y using sum.induction with
      | zero => rw [map_zero]; exact zero_mem _
      | add _ _ p q => rw [map_add]; exact add_mem p q
      | incl a y =>
        refine ⟨(sum.ι _ a).f _ ((tower (R a) X).entry n rfl y), ?_⟩
        rw [distribute, sum.desc_ι_f]
        exact BackTower.Hom.tot_entry ..


lemma good_sum (h : ∀ a, Good f (R a)) : Good f (sumF R) := by
  refine (qiso_iff_square ?_ (distribute_qiso R) (distribute_qiso R)).mp
    (sum.qiso_map _ h)
  refine sum.hom_ext fun a => ?_
  rw [distribute, distribute, Hom.comp_assoc, sum.desc_ι, Hom.comp_assoc, sum.map_ι,
    ← Hom.comp_assoc, sum.desc_ι]
  exact (natural _ f).symm

end

lemma Good.repeatChain {T : PChain} (h : Good f T.toFunctor) :
    Good f T.repeatChain.toFunctor :=
  good_sum (fun _ : ℕ => T.toFunctor) (fun _ => h)

/-- Have finite biproducts in each degree. -/
structure Additive (X : Input) : Prop where
  zero (a) : HasZeroObject (X.obj a)
  binary (a) : HasBinaryBiproducts (X.obj a)

lemma k_of_raw (hx : Additive X) (hy : Additive Y)
    (hr : Good f raw.toFunctor) : Good f k.toFunctor := by
  have ht : Good f raw.twice.toFunctor := by
    refine (good_iff raw.left.nat ?_ ?_).mpr hr
    · intro a; have := hx.binary a
      exact raw.qiso PCat.Twice.equiv_left
    · intro a; have := hy.binary a
      exact raw.qiso PCat.Twice.equiv_left
  have hs : Good f raw.select.toFunctor :=
    good_cone raw.delta.nat ht.repeatChain hr.repeatChain
  have hw := (good_iff interimProj.val.nat
    (fun _ => interimProj.property _) (fun _ => interimProj.property _)).mp hs
  refine (good_iff sw.unit.nat ?_ ?_).mp hw.neg
  · intro a; have := hx.zero a
    exact sw.qiso PCat.Adjoin.unit_equiv
  · intro a; have := hy.zero a
    exact sw.qiso PCat.Adjoin.unit_equiv


/-! ## Criterion via bisimplicial sets -/

@[implicit_reducible] def diagFunctor : PCat ⥤ SSet where
  obj := Raw.diag
  map := Raw.diagMap
  map_id _ := rfl
  map_comp _ _ := rfl

@[implicit_reducible] def sheet (X : Input) : Bi Type :=
  Functor.uncurry.obj (X ⋙ diagFunctor)

def sheetMap (f : X ⟶ Y) : sheet X ⟶ sheet Y :=
  Functor.uncurry.map (Functor.whiskerRight f diagFunctor)

/-- Evaluate the diagonal at a fixed simplex degree; simplicial direction is the input one. -/
@[implicit_reducible] def column (X : Input) (n : ℕ) : SSet :=
  (sheet X).swap.row n

def columnMap (f : X ⟶ Y) (n : ℕ) : column X n ⟶ column Y n :=
  Bi.rowMap (Bi.swapMap (sheetMap f)) n

def align (X : Input) (n : ℕ) :
    Raw.diag (X.obj (op ⦋n⦌)) ⟶ (sheet X).row n where
  app _ := 𝟙 _
  naturality _ _ α := by
    change _ = 𝟙 _ ≫ ((Raw.diagMap (X.map (𝟙 _))).app _ ≫ (Raw.diag _).map α)
    rw [X.map_id]
    rfl

lemma align_face {n} (i : Fin (n+2)) :
    align X _ ≫ (sheet X).rows.δ i = Raw.diagMap (X.δ i) ≫ align X _ := rfl


lemma align_map (f : X ⟶ Y) (n : ℕ) :
    align X n ≫ Bi.rowMap (sheetMap f) n = Raw.diagMap (f.app _) ≫ align Y n := rfl

abbrev linear (X : Input) := Bi.linearize ℚ (sheet X)
abbrev linearMap (f : X ⟶ Y) := Bi.linearizeMap ℚ (sheetMap f)

def rowCompare (X : Input) (n : ℕ) :
    raw.obj (X.obj (op ⦋n⦌)) ⟶ chains ((sheet X).row n) :=
  Raw.compare _ ≫ chainMap ℚ (align X n)

lemma row_natural {n m : ℕ} (t : X.obj (op ⦋n⦌) ⟶ Y.obj (op ⦋m⦌))
    (r : (sheet X).row n ⟶ (sheet Y).row m)
    (e : align X n ≫ r = Raw.diagMap t ≫ align Y m) :
    rowCompare X n ≫ chainMap ℚ r = raw.map t ≫ rowCompare Y m := by
  rw [rowCompare, rowCompare, ← Category.assoc (raw.map t),
    Raw.compare_natural, Category.assoc, Category.assoc]
  congr 1
  exact ((chainMap_comp _ _ _).symm.trans (congrArg _ e)).trans (chainMap_comp ..)

def bridge (X : Input) : (tower raw.toFunctor X).Hom (linear X).tower :=
  (faces raw.toFunctor X).hom (linear X).faces (rowCompare X) fun i =>
    row_natural (X.δ i) ((sheet X).rows.δ i) (align_face i)

lemma bridge_qiso : (bridge X).tot.Qiso :=
  (bridge X).qiso_tot fun n => show (rowCompare X n).Qiso from
    (qiso_chainMap ℚ (align X n) (fun _ => Function.bijective_id)).comp
      (Raw.compare_qiso (C := X.obj (op ⦋n⦌)))



lemma bridge_square (f : X ⟶ Y) :
    (Bi.towerMap (linearMap f)).comp (bridge X) =
      (bridge Y).comp (towerMap raw.toFunctor f) :=
  BackTower.Hom.ext fun n =>
    row_natural (f.app (op ⦋n⦌)) (Bi.rowMap (sheetMap f) n) (align_map f n)

lemma raw_iff (f : X ⟶ Y) :
    Good f raw.toFunctor ↔ (chainMap ℚ (Bi.diagMap (sheetMap f))).Qiso :=
  (qiso_iff_square (BackTower.Hom.square_tot (bridge_square f)) bridge_qiso bridge_qiso).trans
    (Bi.ez_qiso_iff (linearMap f)).symm

theorem k_qiso (f : X ⟶ Y) (hx : Additive X) (hy : Additive Y)
    (h : ∀ n, (chainMap ℚ (columnMap f n)).Qiso) : (map k.toFunctor f).Qiso :=
  k_of_raw hx hy ((raw_iff f).mpr
    (Bi.diag_chain_qiso ℚ (Bi.swapMap (sheetMap f)) h))

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction.Realize

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction.Relative
open Cx

/-! ## Two criteria about squares -/

section
open Function

variable {A B C D E T : Cx.{0}} {i j : ℤ}

lemma surj_delta {l : A ⟶ C} (d : i+1=j) (h : Injective (l.H j)) :
    Surjective (fiber.δ l d) := by
  intro x
  apply ((fiber.les l).left d x).mp
  apply h
  rw [map_zero, (fiber.les l).mid]
  exact ⟨x,rfl⟩

variable {t : A ⟶ B} {l : A ⟶ C} {r : B ⟶ D} {b : C ⟶ D}

/-- If the vertical arrows admit compatible retractions, and the bottom
arrow admits an inverse modulo their images, we have a cartesian square. -/
lemma cart (sq : t ≫ r = l ≫ b)
    (p : C ⟶ A) (q : D ⟶ B) (w : D ⟶ C)
    (lp : l ≫ p = 𝟙 _) (rq : r ≫ q = 𝟙 _) (pt : p ≫ t = b ≫ q)
    (left : ∀ i x, l.H i (p.H i x) + w.H i (b.H i x) = x)
    (right : ∀ i x, r.H i (q.H i x) + b.H i (w.H i x) = x) :
    IsCart t l r b := by
  have linv i x : p.H i (l.H i x) = x := by simpa using Hom.congr_H lp x
  have rinv i x : q.H i (r.H i x) = x := by simpa using Hom.congr_H rq x
  refine IsCart.flip ⟨sq.symm, fun j => ?_⟩

  obtain ⟨i,d⟩ : ∃ i, i+1=j := ⟨j-1, by omega⟩
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x h
    obtain ⟨x,rfl⟩ := surj_delta d (LeftInverse.injective (linv j)) x
    rw [← fiber.naturality, (fiber.les r).right] at h
    obtain ⟨y,hy⟩ := h
    have he : t.H i (p.H i x) = y := by simpa [← hy, rinv] using Hom.congr_H pt x
    have hb : b.H i (l.H i (p.H i x)) = b.H i x := by
      simpa [he, hy] using Hom.congr_H sq.symm (p.H i x)
    rw [(fiber.les l).right]
    exact ⟨p.H i x, by simpa [linv, hb, left] using (left i (l.H i (p.H i x))).symm⟩
  · intro x
    obtain ⟨x,rfl⟩ := surj_delta d (LeftInverse.injective (rinv j)) x
    refine ⟨fiber.δ l d (w.H i x), ?_⟩
    rw [← fiber.naturality, eq_comm, ← sub_eq_zero, ← map_sub, (fiber.les r).right]
    exact ⟨_, eq_sub_of_add_eq (right i x)⟩

/-- If also given B → E and E → T ← D comparing the two right targets,
with C acyclic and two strict zero composites, get a fiber sequence. -/
lemma fiber_of_cart (sq : IsCart t l r b) (ac : C.Acyclic)
    (f : B ⟶ E) (u : D ⟶ T) (v : E ⟶ T)
    (hu : u.Qiso) (hv : v.Qiso) (e : r ≫ u = f ≫ v)
    (z : t ≫ f = 0) (w : b ≫ u = 0) :
    FiberSeq t f (.ofEq z) := by
  have q : (fiber.π l).Qiso := (fiber.les l).bijective_f_iff.mpr ac
  have su : (r ≫ u).comp (𝟙 B) = u.comp r := rfl
  have sv : (r ≫ u).comp (𝟙 B) = v.comp f := e
  constructor
  apply q.cancel_right
  apply (fiber.qiso_map sv Hom.qiso_id hv).cancel_left
  have qq := (fiber.qiso_map su Hom.qiso_id hu).comp sq.flip.qiso
  refine Eq.mpr (congrArg Hom.Qiso ?_) qq
  ext i x
  · rfl
  · simp
    simpa using (Hom.congr_f w (fiber.snd x)).symm

end

open PCat

variable {A B C D E : PCat}
open CategoryTheory.Functor (whiskeringRight)

def after (J : Type) [SmallCategory J] (f : C ⟶ D) : dia J C ⟶ dia J D :=
  ⟨_, f.exact.after⟩

lemma after_emb (J : Type) [SmallCategory J] {f : C ⟶ D} (h : Embedding f) :
    Embedding (after J f) := by
  have := h.full
  have := h.faithful
  exact
    ⟨inferInstanceAs (((whiskeringRight J _ _).obj f.F).Full),
     inferInstanceAs (((whiskeringRight J _ _).obj f.F).Faithful),
     SC.injective_comp f.F h.inj _,
     fun t => (ses_app_iff ..).mpr fun s => h.reflect (t.app s)⟩

def Extension (f g h : C ⟶ D) : Prop :=
  ∃ (u : f.F ⟶ g.F) (v : g.F ⟶ h.F), SES u v

def Pieces (g f h : C ⟶ D) : Prop := Extension f g h ∨ Extension h g f

variable {f g h : C ⟶ D} {b : D ⟶ E}

lemma Extension.pre (m : Extension f g h) (a : A ⟶ C) :
    Extension (a ≫ f) (a ≫ g) (a ≫ h) :=
  let ⟨_,_,s⟩ := m
  ⟨_,_, (IsExactFn.before a.F).map s⟩

lemma Pieces.pre (m : Pieces g f h) (a : A ⟶ C) :
    Pieces (a ≫ g) (a ≫ f) (a ≫ h) :=
  Or.imp (·.pre a) (·.pre a) m


lemma extension_reflect (hb : Embedding b)
    (m : Extension (f ≫ b) (g ≫ b) (h ≫ b)) : Extension f g h := by
  obtain ⟨u,v,s⟩ := m
  change ((after C b).F.obj f.F ⟶ (after C b).F.obj g.F) at u
  change ((after C b).F.obj g.F ⟶ (after C b).F.obj h.F) at v
  have H := after_emb C hb
  have := H.full
  obtain ⟨_,rfl⟩ := (after C b).F.map_surjective u
  obtain ⟨_,rfl⟩ := (after C b).F.map_surjective v
  exact ⟨_,_, H.reflect s⟩

lemma pieces_reflect (hb : Embedding b)
    (m : Pieces (g ≫ b) (f ≫ b) (h ≫ b)) : Pieces g f h :=
  Or.imp (extension_reflect hb) (extension_reflect hb) m

lemma Pieces.add [IsExact C] [IsExact D] (m : Pieces g f h) (i : ℤ) :
    (k.map g).H i = (k.map f).H i + (k.map h).H i := by
  rcases m with ⟨_,_,s⟩|⟨_,_,s⟩
  · exact k_additive s i
  · rw [k_additive s i, add_comm]

theorem cart_k [IsExact C] [IsExact D]
    {t : A ⟶ B} {l : A ⟶ C} {r : B ⟶ D} {b : C ⟶ D}
    (sq : t ≫ r = l ≫ b) (hb : Embedding b)
    (p : C ⟶ A) (q : D ⟶ B)
    (lp : l ≫ p = 𝟙 _) (rq : r ≫ q = 𝟙 _) (pt : p ≫ t = b ≫ q)
    (m : ∃ w : D ⟶ C, Pieces (𝟙 D) (q ≫ r) (w ≫ b)) :
    IsCart (k.map t) (k.map l) (k.map r) (k.map b) := by
  obtain ⟨w,m⟩ := m
  have n : Pieces (𝟙 C) (p ≫ l) (b ≫ w) := by
    apply pieces_reflect hb
    rw [Category.assoc, ← sq, ← Category.assoc, pt]
    exact m.pre b
  refine cart ?_ (k.map p) (k.map q) (k.map w) ?_ ?_ ?_ ?_ ?_
  · rw [← k.map_comp, sq, k.map_comp]
  · rw [← k.map_comp, lp, k.map_id]
  · rw [← k.map_comp, rq, k.map_id]
  · rw [← k.map_comp, pt, k.map_comp]
  · intro i x; simpa using DFunLike.congr_fun (n.add i).symm x
  · intro i x; simpa using DFunLike.congr_fun (m.add i).symm x

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction.Relative
