module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Harvest
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! # Cost comparison on the slicing chart -/

public noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Basket
open Wall AG Space Cup GD

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [Good (pt k)] [FlatBasic k] {X Y : Space k}

private lemma mass_iso (p : X ⟶ pt k) [IsIso p] (x : X.Pt) (a : CH X) :
    massAt x a = ptDeg k (push p a) := by
  have term (z : (pt k).Pt) : z = basePt k := by
    cases z with
    | point A _ q =>
      exact (point_map (fromBase A) (X := pt k) () q).trans
        (congrArg _ (show (primeMap (fromBase A) q : PrimeSpectrum k) = _ from
          Subsingleton.elim ..))
  let f := locus.incl ({x} : Set X.Pt)
  have hf : IsIso f := by
    let g := locus.lift (t := {x}) (𝟙 X) fun z => by
      have e : ptMap p z = ptMap p x := (term _).trans (term _).symm
      simpa [← ptMap_comp] using congrArg (ptMap (inv p)) e
    exact ⟨g, hom_ext fun _ _ => Subtype.ext rfl, rfl⟩
  have := (BRep.iso p).source
  have := (BRep.iso f).source
  rw [massAt_eq, flatOp_iso f, chDeg, LinearMap.comp_apply,
    ← push_push_eq (.iso f) (.iso p) (Subsingleton.elim ..), Op.eval, BEquiv.push_op]

lemma cost_part [Good X] [Good Y] {b : CH Y} {n : ℤ} (hb : Duality b n)
    {x : pt k ⟶ X} {f : X ⟶ Y} {y : pt k ⟶ Y}
    (s : IsPullback (𝟙 _) x y f) {d : Op y} (h : d.eval b = ptClass k)

    (a : CH X) : localDegree f x a b = ptDeg k (d.act s a) := by
  obtain rfl : y = x ≫ f := s.w
  rw [localDegree_act hb, hb.ext ((hb.fromClass_eval _ _).trans h.symm)]
  let t := (pb.isPullback f (x ≫ f)).flip
  let e := t.isoIsPullback _ _ s
  rw [mass_iso e.hom, d.act_transport t s (b := e.hom) (Subsingleton.elim ..) (by simp [e])]

variable {R : Roster} {S : Shape R} {O : Layer S} {M : Farm O}
variable {m : ℤ} {f : M.space ⟶ O.space} {s : Stroke M.gd}

/-- Factor vertical expenses through a thin shelf. -/
structure Shelf (M : Farm O) where
  C : Space R.k
  map : C ⟶ O.sp
  W : Space R.k
  sales : W ⟶ C
  incl : W ⟶ M.special.space
  gd : GD W
  mapGD : Map gd M.special.gd incl

namespace Shelf

variable (H : Shelf M)

@[expose] def showO : H.C ⟶ O.space := H.map ≫ O.spIncl
@[expose] def showM : H.W ⟶ M.space := H.incl ≫ M.spIncl

structure Stock (f : M.space ⟶ O.space) (s : Stroke M.gd) (m : ℤ) : Prop where
  lies : LiesOver M f m
  special : Stage O.spAct.gd M.special.gd M.special.map
  spIncl : ClosedImm M.spIncl
  sheet : IsPullback H.incl H.sales M.special.map H.map
  stage : Stage M.special.gd H.gd H.incl
  thin : Thin O.spAct.gd (S.overhead O.level) H.map
  cart : Cart H.mapGD
  dim : DimLE H.W m
  incl : ClosedImm H.incl
  zeros : s.zeros ⊆ Set.range (ptMap H.showM)

variable {H}

lemma Stock.cartesian (h : H.Stock f s m) :
    IsPullback H.showM H.sales f H.showO :=
  h.sheet.paste_horiz h.lies.special

lemma Stock.showM (h : H.Stock f s m) : ClosedImm H.showM :=
  h.incl.comp h.spIncl

end Shelf

variable [NeZero O.level]
  {x : S.atlas O.level (baseAlg R.k)} {c : Comb x} {y : O.sp (baseAlg R.k)}
  {p : Pocket O c} {B : Booth M p} {H : Shelf M}

/-- Match wing coordinates on the pulled back shelf, with
unambiguous site in the cut. -/
structure Tag (H : Shelf M) (p : Pocket O c) where
  V : Space R.k
  left : V ⟶ H.C
  loc : V ⟶ p.E
  site : V (baseAlg R.k)

structure Tag.Fit (t : Tag H p) (y : O.sp (baseAlg R.k)) : Prop where
  square : IsPullback t.left t.loc H.showO p.layer
  site : here t.site ≫ t.loc = here p.site ≫ p.cut
  lands : H.map.app (t.left.app t.site) = y
  matchWing :
    let g := t.left ≫ H.map ≫ O.spBase
    g ≫ Shape.wing (g.app t.site) = t.loc ≫ p.W
  through : IsPullback (here t.site) (here p.site) t.loc p.cut
  chart : PQPChart t.left

private lemma corner {C : Type*} [Category* C] {Z A V E M G W O : C}
    {u : Z ⟶ A} {v : Z ⟶ V} {b : A ⟶ E} {e : V ⟶ E}
    {a : A ⟶ M} {m : M ⟶ O} {c : E ⟶ O}
    {d : V ⟶ G} {i : G ⟶ O} {p : W ⟶ M} {q : W ⟶ G}
    (s : IsPullback u v b e) (t : IsPullback a b m c)
    (k : IsPullback d e i c) (w : IsPullback p q m i) :
    ∃ l : Z ⟶ W, IsPullback l u p a ∧ IsPullback l v q d := by
  have r := s.paste_horiz t
  rw [← k.w] at r
  have r' := s.flip.paste_horiz k
  rw [← t.w] at r'
  let l := w.lift (u ≫ a) (v ≫ d) (by rw [r.w, Category.assoc])
  have h : l ≫ p = u ≫ a := w.lift_fst ..
  have h' : l ≫ q = v ≫ d := w.lift_snd ..

  rw [← h] at r
  rw [← h'] at r'
  exact ⟨l, r'.of_right h w.flip, r.of_right h' w⟩

variable {t : Tag H p}

lemma tray (h : H.Stock f s m) (ht : t.Fit y) (hb : B.Fit f) :
    ∃ (Z : Space R.k) (u : Z ⟶ B.U) (v : Z ⟶ t.V) (l : Z ⟶ H.W) (a : B.F ⟶ Z),
      IsPullback u v B.chart t.loc ∧
      IsPullback l u H.showM B.showM ∧
      IsPullback l v H.sales t.left ∧
      IsPullback a B.site u B.cut ∧
      IsPullback a (toPt _) v (here t.site) := by
  have w := pb.isPullback B.chart t.loc
  obtain ⟨l, p, q⟩ := corner w hb.ambient ht.square h.cartesian
  obtain ⟨a, r, z⟩ := corner hb.at_site.flip hb.square ht.through w
  exact ⟨_, _, _, l, a, w, p, q, r, z⟩

lemma snip (hp : p.Fit (O.spIncl.app y)) (ht : t.Fit y) :
    IsPullback (𝟙 _) (here t.site) (earth _ _) (t.loc ≫ p.W) :=
  ht.through.flip.paste_horiz hp.cuts

@[expose] def realLine {K : Type} [Field K] {Y : Space K} {G : GD Y} (L : ELine G) :
    G.lineR := RealCoeff.of L.cls

@[expose] def pack {K : Type} [Field K] [ChowBM K] [Biv (Space K)] [Orientation K]
    {Y : Space K} {G : GD Y} (xs : List (ELine G)) : A Y :=
  (xs.map (fun L => c1 L.val)).prod

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChernAPI R.k]
  [Good B.P] [Good B.F]

lemma charge_pack (s : Stroke M.gd) (xs : List (ELine M.special.gd)) (z : CH B.P) :
    B.charge s (xs.map realLine) z =
      (chDeg B.F (A.cap B.spec (pack xs) ((B.stamp s).eval z)) : ℝ) := by
  let g (L : ELine M.special.gd) := L.val.pull B.spec
  have eg (L : ELine M.special.gd) : B.bill (realLine L) = issue (g L) := by
    rw [Booth.bill, LinearMap.comp_apply, realLine, RealCoeff.map_of]
    exact send_issue ..
  have e : (xs.map realLine).map B.bill = (xs.map g).map issue := by
    rw [List.map_map, List.map_map]; exact List.map_congr_left (fun L _ => eg L)
  have h : ((xs.map g).map c1).prod = A.pull B.spec (pack xs) := by
    simp only [pack, map_list_prod, List.map_map]
    exact congrArg _ (List.map_congr_left (fun _ _ => c1_pull ..))
  rw [Booth.charge, e, tax_issues, h, ← A.cap_id, A.cap_pull, Category.id_comp]

variable [CycleAPI R.k] [FlatAPI R.k] [TotalChowAPI R.k]
  [Good (R.meadow (S.Wing O.level))] [Good (pt R.k)] [CarrierAPI R.k]

lemma cost_tray (h : H.Stock f s m) (hp : p.Fit (O.spIncl.app y)) (ht : t.Fit y) (hb : B.Fit f)
    [Good t.V] [Good B.U] {Z : Space R.k} [Good Z]
    {u : Z ⟶ B.U} {v : Z ⟶ t.V} {l : Z ⟶ H.W} {a : B.F ⟶ Z}
    (pv : BProper v) (w : IsPullback u v B.chart t.loc)
    (r : IsPullback l u H.showM B.showM)
    (sa : IsPullback a B.site u B.cut)
    (sb : IsPullback a (toPt _) v (here t.site))
    (xs : List (ELine M.special.gd)) (c : CH B.U) :
    B.charge s (xs.map realLine) ((Booth.notch R _).act hb.wing c) =
      (ptDeg R.k ((Booth.notch R _).act (snip hp ht)
        (push v (A.cap l (A.pull H.incl (pack xs)) ((eulerAt s.s _).act r c)))) : ℝ) := by
  let := h.spIncl.mono
  have e : a ≫ l ≫ H.incl = B.spec := by
    rw [← cancel_mono M.spIncl, Category.assoc, Category.assoc, hb.comm]
    change a ≫ l ≫ H.showM = _
    rw [r.w, ← Category.assoc, sa.w, Category.assoc]
    rfl
  have q : B.stamp s = (eulerAt s.s _).base (sa.paste_horiz r) :=
    (eulerAt_base s.L.isLine s.s h.showM.carries h.zeros _).symm
  rw [Op.natural _ (sa.flip.paste_horiz hb.wing) (snip hp ht) pv (b := toPt _)
    (by rw [← Category.assoc, ← w.w, Category.assoc]) rfl sb.w.symm,
    A.cap_pull, A.act_cap, e, ← Op.comm _ _ (.of_good _) r hb.wing sa,
    charge_pack, q, Op.base_eval]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Basket
