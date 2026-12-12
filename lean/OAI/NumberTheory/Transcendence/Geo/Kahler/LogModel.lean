module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.PureHol
public import OAI.NumberTheory.Transcendence.Geo.Kahler.PuncturedGerm

/-!
# A criterion for purity of a holomorphic logarithmic complex

Combines
* filtered comparison and Kähler purity on closed subspaces,
* the abstract criterion `opposed_of_split`,
* punctured chart coordinates for stalk cohomology and the fact that
  they are realized by the logarithmic symbols.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic.LogModel

open Form Punctured
open Function Set Filter Topology TopologicalSpace

variable {X Y I : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]

abbrev Logs (X : Type) [TopologicalSpace X] [Plots X] := PrelogSh.{0,0,0} (HolSheaf X)
abbrev A (P : Logs X) := (DiffSh.hol P).cdga
abbrev L (P : Logs X) := (A P).cx
abbrev diff (P : Logs X) (x : X) := (DiffSh.hol P).stalk x

variable {P : Logs X} {j : C(Y,X)} {hj : ∀ y, HolAt j y} {m : ℤ}
variable (φ : P.Map (holLog Y) (HolSheaf.map j hj))

abbrev allows := DiffSh.allows_hol (HolSheaf.map_isHol j hj) φ

abbrev openArrow : (L P).Arrow (L (holLog Y)) := (allows φ).map.cx

abbrev smoothArrow : (L P).Arrow (smooth Y) :=
  (shOfHol Y).cx.comp (openArrow φ)

abbrev R (j : C(Y,X)) := Punctured.derived (TopSite.map j)
abbrev conj (j : C(Y,X)) := Punctured.derivedConj (TopSite.map j)
abbrev compare : (L P).Hom (R j) :=
  (TopSite.map j).Radjoint (smoothArrow φ) (Geom.comp_id _)

variable {x : X} {U : Opens X}

/-! ## Symbol maps -/

abbrev coeff (P : Logs X) (x : X) (z : ℂ) : (A P).stalk x :=
  ((DiffSh.hol_over P).constMap.app x z).val.val

abbrev smoothMap (y : Y) : (A P).stalk (j y) →+* (sh Y).stalk y :=
  (ofHol y).f.comp (allows φ y).map.f

lemma smoothMap_coeff (y : Y) (z : ℂ) :
    smoothMap φ y (coeff P (j y) z) = algebraMap ℂ (stalk y) z := by
  have h : (allows φ y).map.f (coeff P (j y) z) = holValue y z := by
    refine ((allows φ y).map_of (algebraMap ℂ _ z)).trans ?_
    exact congrArg _ ((HolOs.pull j (hj y)).commutes z)
  rw [smoothMap,RingHom.comp_apply,h]
  exact congrArg (fun t => t.val.val) ((shOfHol_const Y).app y z)

lemma smoothMap_dlog (z : X → ℂ) (hz : HolOn z U)
    (hn : ∀ y ∈ pre (TopSite.map j) U, z (j y) ≠ 0)
    (y : Y) (hy : y ∈ pre (TopSite.map j) U)
    (n : P.M (j y)) (he : P.α _ n = holGerm (j y) z) :
    smoothMap φ y ((diff P (j y)).Dlog n) =
      germ hy (dlog (z ∘ j) (fun t ht => ((hz ht).comp (hj t)).smoothAt) hn) := by
  rw [smoothMap, RingHom.comp_apply, Diff.Allows.map_Dlog]
  refine ofHol_Dlog_holGerm hy (fun t ht => (hz ht).comp (hj t)) hn ?_
  exact (φ.comm y n).trans ((congrArg (HolOs.pull j (hj y)) he).trans
    (HolOs.pull_holGerm j _ (hz hy)))

variable [LinearOrder I] {S : Finset I}

abbrev word (n : I → P.M x) (s : Powers S m) (z : ℂ) : (A P).stalk x :=
  coeff P x z * wedge (fun i => (diff P x).Dlog (n i)) s

lemma word_degree (n : I → P.M x) (s : Powers S m) (z : ℂ) :
    word n s z ∈ ((A P).stalk x).deg m := by
  conv_lhs => rw [← zero_add m]
  apply GA.mul_mem _ ((DiffSh.hol_over P).constMap.app x z).val.property
  exact powers_induction _ s (fun i a => a ∈ ((A P).stalk x).deg i) (GA.one_mem _)
    (fun _ _ _ _ => GA.mul_mem _ (Diff.Dlog_mem _ _))

def symbol (n : I → P.M x) (s : Powers S m) (z : ℂ) : ((L P).stalk x).E m :=
  ⟨word n s z,word_degree n s z⟩

lemma cycle_symbol (n : I → P.M x) (s : Powers S m) (z : ℂ) :
    Cx.Cycle _ (symbol n s z) := by
  have mul {a b} (ha : ((A P).stalk x).d a = 0) (hb : ((A P).stalk x).d b = 0) :
      ((A P).stalk x).d (a*b) = 0 := by rw [CDGA.d_mul,ha,hb,zero_mul,mul_zero,add_zero]
  exact (CDGA.cycle_iff _).mpr (mul ((DiffSh.hol_over P).constMap.app x z).property
    (powers_induction _ s (fun _ a => ((A P).stalk x).d a = 0)
      (CDGA.d_one _) (fun _ _ _ _ => mul (Diff.d_Dlog ..))))

lemma good_symbol {n : ∀ b, I → P.M b} (hn : ∀ i, P.Good (U := U) (fun b _ => n b i))
    (s : Powers S m) (z : ℂ) :
    ((L P).sheets m).Good (U := U) (fun b _ => symbol (n b) s z) := by
  have aux (l : List I) :
      (A P).sheets.Good (U := U) (fun b _ => (l.map (fun i => (diff P b).Dlog (n b i))).prod) := by
    induction l with
    | nil => exact Sheets.good_one ..
    | cons i l ih =>
      simp only [List.map_cons,List.prod_cons]
      exact ((DiffSh.hol P).map_Dlog (hn i)).mul ih
  have c : (A P).sheets.Good (U := U) (fun b _ => coeff P b z) :=
    (DiffSh.hol_over P).constMap.global z U
  exact c.mul (aux (s.val.sort _))

abbrev image (n : I → P.M x) (s : Powers S m) (z : ℂ) :=
  ((compare φ).app x).H m (Cx.cl _ (symbol n s z))

omit [Plots X] in
lemma radjoint_cl' {L : CxSh (TopSite X)} (u : L.Arrow (smooth Y)) {g}
    (e : u.base = g) (h : x ∈ U)
    {s} (hs : (L.sheets m).Good (U := U) s) (hc : (L.stalk x).Cycle (s x ⟨h⟩))
    {α : Form Y (pre g U)} (hd : α.HasDeg m) (ha : d α = 0)
    (he : ∀ y (hy : u.base y ∈ U) (hy' : y ∈ pre g U),
      ((u.app y).f m (s _ ⟨hy⟩)).val = germ hy' α) :
    ((g.Radjoint u e).app x).H m ((L.stalk x).cl (s x ⟨h⟩)) =
      (classMap g h).H m (cls m α) := by
  cases e
  exact Radjoint_cl u h hs hc hd ha (fun _ h => he _ h h)

lemma image_period (hx : x ∈ U) {n : ∀ b, I → P.M b}
    (hn : ∀ i, P.Good (U := U) (fun b _ => n b i))
    {t : I → Form Y (pre (TopSite.map j) U)}
    (hd : ∀ i ∈ S, (t i).HasDeg 1) (hc : ∀ i ∈ S, d (t i) = 0)
    (he : ∀ y (hy : y ∈ pre (TopSite.map j) U) i, i ∈ S →
      smoothMap φ y ((diff P (j y)).Dlog (n (j y) i)) = germ hy (t i))
    (s : Powers S m) (z : ℂ) :
    image φ (n x) s z = period (TopSite.map j) hx t s z := by
  rw [period, gen, ← cls_smul m z (wedge_closed hc s)]
  refine radjoint_cl' (smoothArrow φ) _ hx (good_symbol hn s z) (cycle_symbol ..)
    ((wedge_degree hd s).smul z) (by rw [map_smul,wedge_closed hc s,smul_zero]) ?_
  intro y _ hy
  change smoothMap φ y (word (n (j y)) s z) = _
  rw [word,map_mul,smoothMap_coeff,map_smul,Algebra.smul_def,map_wedge,map_wedge]
  exact congrArg _ (wedge_congr (fun i hi => he y hy i (s.property.1 hi)))

def Charted (j : C(Y,X)) (S : Finset I) (n : I → P.M x) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (f : S → ι) (e : Chart X (ι → ℂ)),
    Injective f ∧ x ∈ e.source ∧ (∀ i, e x (f i) = 0) ∧
    (∀ᶠ b in 𝓝 x, b ∈ range j ↔ ∀ i, e b (f i) ≠ 0) ∧
    ∀ i : S, P.α x (n i) = holGerm x (fun b => e b (f i))

def IsOpen (j : C(Y,X)) : Prop :=
  Nonempty Y → ∃ c : Chart Y X, c.source = univ ∧ (c : Y → X) = j

variable [Fintype I] [MetrizableSpace Y] [HasBump Y]

lemma basis (calcP : Calculation) (ho : IsOpen j)
    {n : I → P.M x} (h : Charted j S n) (m : ℤ) :
    Bijective (fun v : Powers S m → ℂ => ∑ s, image φ n s (v s)) ∧
    ∀ (s : Powers S m) z, ((conj j).app x).H m (image φ n s z) =
      image φ n s (Cx.sign m • starRingEnd ℂ z) := by
  obtain ⟨ι,_,f,e,hf,hx,hz,hr,he⟩ := h
  choose w hw we using fun i => P.sheets.exists_regAt (n i)
  let coord (i : S) (b : X) := e b (f i)
  have ha : ∀ᶠ b in 𝓝 x, ∀ i : S,
      P.α b (w i b) = holGerm b (coord i) :=
    eventually_all.mpr fun i => (P.good.regAt (hw i)).eventuallyEq
      (HolSheaf.regAt_germ ((e.regOn hx).apply (f i))) (by rw [we]; exact he i)
  obtain ⟨U,hu,hU⟩ := TopSite.exists_open_forall
    (ha.and (hr.and ((e.open_source.eventually_mem hx).and
      (eventually_all.mpr fun i => (hw i).eventually))))
  have gw (i) : P.Good (U := U) (fun b _ => w i b) :=
    Sheets.RegOn.good (fun _ h => (hU _ h).2.2.2 i)
  have hc (i) : HolOn (coord i) U :=
    fun _ h => (e.regOn (hU _ h).2.2.1).apply _
  let V := pre (TopSite.map j) U
  have sd (i) : SmoothOn (coord i ∘ j) V :=
    fun _ h => ((hc i h).comp (hj _)).smoothAt
  have hn (i) : ∀ y ∈ V, coord i (j y) ≠ 0 :=
    fun y h => (hU _ h).2.1.mp ⟨y,rfl⟩ i
  let d (i : S) := dlog (coord i ∘ j) (sd i) (hn i)
  let t (i : I) := if hi : i ∈ S then d ⟨i,hi⟩ else 0
  have ht (i : S) : IsDlog (t i) (coord i ∘ j) :=
    ⟨sd i,hn i,dite_eq_left i.property⟩
  have hcoord : Coordinates (TopSite.map j) S hu t m :=
    coordinates_of_chart calcP hu ho e hf hx hz hr ht
  have eq (s : Powers S m) (z) : image φ n s z = period (TopSite.map j) hu t s z := by
    rw [← funext we]
    refine image_period (n := fun b i => w i b) φ hu gw
      (fun i hi => (ht ⟨i,hi⟩).hasDeg) (fun i hi => (ht ⟨i,hi⟩).closed) ?_ s z
    intro y hy i hi
    rw [show t i = d ⟨i,hi⟩ from dite_eq_left hi]
    exact smoothMap_dlog φ _ (hc _) (hn _) y hy _ ((hU _ hy).1 ⟨i,hi⟩)
  simp only [eq]
  exact ⟨hcoord.bijective,hcoord.bar⟩

/-! ## Splitting from residues -/

open CxSh CxSh.Log CxSh.Arrow

abbrev Subsets (I : Type) (m : ℤ) := {t : Finset I // (t.card : ℤ) = m}

abbrev shiftedHol (Z : Type) [TopologicalSpace Z] [Plots Z] (m : ℤ) :=
  (holDiff Z).cdga.cx.shift (-m)

structure Decomp (I : Type) (W : (L P).WFil) (m : ℤ) where
  Z : Subsets I m → Type
  [top : ∀ t, TopologicalSpace (Z t)]
  [plots : ∀ t, Plots (Z t)]
  [manifold : ∀ t, CManifold (Z t)]
  [compact : ∀ t, CompactSpace (Z t)]
  [hausdorff : ∀ t, T2Space (Z t)]
  kahler (t) : Nonempty (Kahler.KForm (Z t))
  res (t) : (gr W m).Arrow (shiftedHol (Z t) m)
  closed (t) : IsClosedEmbedding (res t).base
  partition : Partition res

namespace Decomp

attribute [instance] top plots manifold compact hausdorff

variable {W : (L P).WFil} (d : Decomp I W m)

abbrev split [FilteredComparison] : Split W m where
  J := Subsets I m
  Y := d.Z
  A t := shiftedHol (d.Z t) m
  B t := (smooth (d.Z t)).shift (-m)
  res := d.res
  map t := (shOfHol (d.Z t)).cxHom.shift (-m)
  bar t := (Cx.sign m • conjugate (d.Z t)).shift (-m)
  part := d.partition
  closed := d.closed
  pure t := (Kahler.pure_hol _ (d.kahler t).some).twist m

abbrev constant {Z : Type} [TopologicalSpace Z] [Plots Z] (q : Z) (m : ℤ) (z : ℂ) :
    ((shiftedHol Z m).stalk q).E m :=
  Cx.shift.mk (add_neg_cancel m)
    (((holDiff Z).stalk q).base (algebraMap ℂ _ z))

structure Compatible (S : Finset I) (n : I → P.M x) : Prop where
  range (t) : x ∈ range (d.res t).base ↔ t.val ⊆ S
  residue (s : Powers S m) (z : ℂ) (hz : symbol n s z ∈ W m x m)
    (t) (q) (e : (d.res t).base q = x) :
    ((d.res t).appAt e).f m ((project W x m).f m ⟨symbol n s z,hz⟩) =
      constant q m (if s.val = t.val then z else 0)

variable {d} {n : I → P.M x}

abbrev Compatible.idx (h : d.Compatible S n) (k : FiberIndex d.res x) :
    Powers S m :=
  ⟨k.1.val,(h.range _).mp ⟨_,k.2.property⟩,k.1.property⟩

omit [Fintype I] in
lemma Compatible.idx_bijective (h : d.Compatible S n) : Bijective h.idx := by
  constructor
  · rintro ⟨t,q⟩ ⟨u,r⟩ e
    obtain rfl : t = u := Subtype.ext (congrArg (fun a : Powers S m => a.val) e)
    obtain rfl : q = r :=
      Subtype.ext ((d.closed t).injective (q.property.trans r.property.symm))
    rfl
  · intro s
    obtain ⟨q,e⟩ := (h.range ⟨s.val,s.property.2⟩).mpr s.property.1
    exact ⟨⟨_,q,e⟩,rfl⟩

private lemma val_mk {D : CDGA} {i j n : ℤ} (h : i + n = j) (a : D.cx.E j) :
    (Cx.shift.val (Cx.shift.mk h a)).val = a.val := by
  subst j; rfl

lemma val_constant {Z : Type} [TopologicalSpace Z] [Plots Z] (q : Z) (m : ℤ) (z : ℂ) :
    (Cx.shift.val (constant q m z)).val = holValue q z :=
  val_mk _ _

variable [FilteredComparison]

lemma residue_coords (hW : Models W) (h : d.Compatible S n)
    (s : Powers S m) (z : ℂ) (k : FiberIndex d.res x) :
    d.split.coords hW x (Cx.cl _ (symbol n s z)) k =
      residueClass (X := d.Z k.1) k.2.val m (if h.idx k = s then z else 0) := by
  rw [Split.coords_apply, hW.grClass_cl (cycle_symbol n s z)]
  have hc := cycle_symbol n s z
  have hz := hW.le m x m (mem_trunc hc)
  have ha := cycle_project hc hz
  rw [Cx.Hom.H_cl _ ha]
  refine residueClass_of_hol (ha.map (fiberMap d.res x k)) _ ?_
  rw [fiberMap,h.residue,val_constant]
  simp only [show h.idx k = s ↔ s.val = k.1.val from eq_comm.trans Subtype.ext_iff]

lemma split_local (calcP : Calculation) (ho : IsOpen j) (hW : Models W)
    (hc : Charted j S n) (h : d.Compatible S n) :
    d.split.Local hW (compare φ) (conj j) x :=
  let b := basis φ calcP ho hc m
  d.split.local_of_generators hW x h.idx h.idx_bijective
    (fun k => residueClass (X := d.Z k.1) k.2.val m)
    (fun k => residueClass_bijective (X := d.Z k.1) k.2.val m)
    (fun _ => map_zero _)
    (fun s z => Cx.cl _ (symbol n s z))
    (image φ n)
    b.1 (fun _ _ => rfl)
    (residue_coords hW h)
    _ b.2 (fun k => bar_residueClass (X := d.Z k.1) _ _ _)

end Decomp

theorem opposed [FilteredComparison] (calcP : Calculation) (ho : IsOpen j)
    (W : (L P).WFil)
    (bot : ∀ x m i, m < 0 → W m x i = ⊥)
    (top : ∀ x m i, i ≤ m → W m x i = ⊤)
    (residue : ∀ m, ∃ d : Decomp I W m, ∀ x : X,
      ∃ (S : Finset I) (n : I → P.M x), Charted j S n ∧ d.Compatible S n) :
    Opposed W (compare φ) (conj j) := by
  choose d hd using residue
  refine opposed_of_split (fun m => (d m).split) ?_ bot top ?_
  · intro x i hi
    have e := top x i i le_rfl
    rw [bot x i i hi] at e
    have z (a) : a ∈ (⊥ : AddSubgroup (((L P).stalk x).E i)) := by rw [e]; trivial
    exact ⟨fun a b => (show a = 0 from z a).trans (show b = 0 from z b).symm⟩
  · intro hW m x
    obtain ⟨_,_,hc,h⟩ := hd m x
    exact Decomp.split_local φ calcP ho hW hc h

end OAI.NumberTheory.Transcendence.Analytic.LogModel
