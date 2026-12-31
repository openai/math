module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.DrumPic
public import OAI.NumberTheory.Langlands.LatticeModifications.BSCourt

public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.EmbeddingAPI

import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Grass.Pre

import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.CourtAPI.CourtClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Gallery markings produce Markers

* `Marking.has_marker`: a product of Bott-Samelson towers with marking as in
  dep:marked gives a Marker. Gallery and longest-word convention see `Gallery.lean`.
* `Parade.eventually_canMark`: such markings exist upon supplying the
  auxiliary projective factors of suitable dimensions.
* `Drum.full_change`: the Pic-spanning hypothesis can even be checked
  after arbitrary specialization or extension to a field.
* We work in positive total dimension, over a PID.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto
open AG _root_.CategoryTheory

variable {k : Type} [CommRing k]
open Space

variable {X : Space k} {ι : Type*} (L : ι → QC.Line X)

open scoped TensorProduct

abbrev QPic (X : Space k) := ℚ ⊗[ℤ] Pic X
def into : Pic X →ₗ[ℤ] QPic X := TensorProduct.mk ℤ _ _ 1
def FullMark := Submodule.span ℚ (Set.range fun i => into (L i).cls) = ⊤

open scoped nonZeroDivisors

local instance : IsLocalizedModule ℤ⁰ (into (X := X)) := 
  IsLocalization.tensorProduct_isLocalizedModule ℤ⁰ ℚ

lemma in_gen (x : Pic X) :
    into x ∈ Submodule.span ℚ (Set.range fun i => into (L i).cls) ↔
      PicGenerated L x := by
  constructor
  · change into x ∈ Submodule.span ℚ (Set.range (into ∘ fun i => (L i).cls)) → _
    rw [Set.range_comp,
        ← Submodule.localized'_span ℚ ℤ⁰, Submodule.mem_localized']
    rintro ⟨y, hy, s, e⟩
    have h : PicGenerated L y := by
      clear e
      induction hy using Submodule.span_induction with
      | mem z h => obtain ⟨i,rfl⟩ := h; exact .line i
      | zero => exact .zero
      | add _ _ _ _ a b => exact .add a b
      | smul _ _ _ a => exact .zsmul a _
    rw [IsLocalizedModule.mk'_eq_iff] at e
    have eq : into y = into (s.val • x) := by rw [map_zsmul]; exact e
    obtain ⟨t,ht⟩ := IsLocalizedModule.exists_of_eq (S := ℤ⁰) eq
    exact .root s.val (nonZeroDivisors.ne_zero s.property)
      (.root t.val (nonZeroDivisors.ne_zero t.property)
        (show PicGenerated L (t • (s.val • x)) from ht ▸ h.zsmul t.val))
  · intro h
    induction h with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | line i => exact Submodule.subset_span ⟨i,rfl⟩
    | add _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
    | root n ne _ ih =>
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ,
          Submodule.smul_mem_iff _ (Int.cast_ne_zero.mpr ne)] at ih
      exact ih

lemma full_gen : FullMark L ↔ ∀ x, PicGenerated L x := by
  unfold FullMark
  simp only [← in_gen]
  constructor
  · intro e
    rw [e]
    exact fun _ => trivial
  intro h
  refine top_unique fun x _ => ?_
  induction x using TensorProduct.inductionOn with
  | add _ _ a b => exact Submodule.add_mem _ (a trivial) (b trivial)
  | tmul q y =>
    simpa only [show into y = (1 : ℚ) ⊗ₜ[ℤ] y from rfl, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
      Submodule.smul_mem _ q (h y)

variable {d : ℕ}

lemma Drum.full_change [IsDomain k] [IsPrincipalIdealRing k]
    {l : Type} [CommRing l] [IsDomain l] [IsPrincipalIdealRing l]
    (σ : k →+* l) (h : Drum X d) :
    FullMark (fun i => (L i).baseChange σ) ↔ FullMark L := by
  rw [full_gen, full_gen]
  let f := AddEquiv.ofBijective (Pic.baseChange σ) (h.pic_change σ)
  constructor
  · intro g x
    obtain ⟨y,rfl⟩ := f.symm.surjective x
    refine PicGenerated.maps f.symm.toAddMonoidHom ?_ (g y)
    intro i
    change PicGenerated L (f.symm (f (L i).cls))
    rw [AddEquiv.symm_apply_apply]
    exact .line i
  intro g y
  obtain ⟨x,rfl⟩ := f.surjective y
  exact PicGenerated.maps (Pic.baseChange σ) (fun i => .line i) (g x)

variable {n : ℕ} {E : Type} {I J : Type} {P : Profile n E} {a : Mosaic P.word}

namespace Room
variable (f : I → P.Aux) (k : Type) [CommRing k]

def row := Space.pi (fun i => P.sash k (f i))

def tile (i : I) : QC.Line (row f k) :=
  (ProjB.O1 _).pull (Space.pi.π _ i ≫ (P.sashIso k (f i)).hom)

variable {k}

def select : P.trimDress k ⟶ row f k := Space.pi.lift (fun i => Space.pi.π _ (f i))

variable [Fintype I]

def dim := ∑ i, P.dim (f i)

lemma palace : Palace (row f k) (dim f) (picSpan (tile f k)) := by
  refine Palace.pi fun i => .iso (P.sashIso k (f i)) ?_
  refine .congr_dim (zero_add _) (.step _ (rank_warpBundle ..) (.start _) 0 ?_)
  rw [map_zero, add_zero]
  exact PicGenerated.line i

lemma sep [CourtAPI] {Y : Space k} (g : row f k ⟶ Y) : Separated g :=
  .of_comp (g := toPt Y) (CourtAPI.court (palace f)).projective.proper.separated

lemma tiny (h : dim f = 0) (A : CommAlgCat.{0} k) (x y : row f k A) : x = y := by
  refine funext fun i => QuotientPoint.ext ?_
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h i
    (Finset.mem_univ i)
  have aux (q : QuotientPoint A (Fin (P.dim (f i)+1) → A) 1) : q.kernel = ⊥ := by
    have rk := q.hasRank_kernel (rank_warpBundle k (P.dim (f i)+1) (A := A) ())
    rw [(Nat.add_sub_cancel _ _).trans z] at rk
    have := rk.subsingleton
    exact le_bot_iff.mp fun a ha => (Subtype.ext_iff.mp (Subsingleton.elim (⟨a,ha⟩ : q.kernel) 0))
  erw [aux, aux]

end Room

section
variable [IsDomain k] [IsPrincipalIdealRing k]

lemma Drum.pic_large (h : Drum X d) (pos : 0 < d) : Nontrivial (Pic X) := by
  induction h with
  | pt => cases pos
  | iso e _ ih =>
    have := ih pos
    exact (pic_iso e).1.nontrivial
  | step M rk s hs h => exact (h.accord_bijective rk s hs).1.nontrivial

lemma Drum.room_positive (h : Drum X d) (pos : 0 < d)
    [Fintype I] {f : I → P.Aux} {r : X ⟶ Room.row f k} (closed : ClosedImm r) :
    0 < Room.dim f := by
  by_contra! hn
  let := closed.mono
  obtain ⟨s⟩ := h.has_site
  have inv : toPt X ≫ s = 𝟙 _ := by
    rw [← cancel_mono r]
    ext A x
    exact Room.tiny f (Nat.eq_zero_of_le_zero hn) _ _ _
  let e : Space.pt k ≅ X := ⟨s, toPt X, rfl, inv⟩
  have := h.pic_large pos
  obtain ⟨x,y,ne⟩ := exists_pair_ne (Pic X)
  exact ne ((pic_iso e).1 ((Dial.pt_zero _).trans (Dial.pt_zero _).symm))

end

structure Roster (P : Profile n E) (I J : Type) where
  places : I ⊕ J ≃ P.Aux

namespace Roster
variable (r : Roster P I J)

def front (i : I) := r.places (.inl i)
def rear (j : J) := r.places (.inr j)

open Room

def split (k : Type) [CommRing k] :
    P.trimDress k ≅ row r.front k ×ₛ row r.rear k :=
  let a : P.trimDress k ⟶ row r.front k ×ₛ row r.rear k :=
    prod.lift (select _) (select _)
  letI : IsIso a := (isIso_iff_bijective a).mpr fun A =>
    ((Equiv.piCongrLeft' (fun i => P.sash k i A) r.places.symm).trans
      (Equiv.sumPiEquivProdPi _)).bijective
  asIso a

def Balance [Fintype I] [Fintype J] := dim r.front = dim r.rear

end Roster

variable [Fintype I] [Fintype J]
open Room

/-- Data to mark a product of gallery towers.
`pin` includes slots at fixed points if any.
`Roster` plus `Balance` allows any splitting (paired or otherwise). -/
structure Marking (r : Roster P I J) (g : Parade a k) where
  pin : g.B ⟶ row r.front k
  closed : ClosedImm pin
  full : FullMark (fun i => (tile r.front k i).pull pin)
  balance : r.Balance

namespace Marking
variable {r : Roster P I J} {g : Parade a k} (m : Marking r g)

def strip := P.castDress a k ≫ (r.split k).hom

def graph : g.B ×ₛ row r.rear k ⟶ P.castSpace a k :=
  prod.lift (prod.fst ≫ g.map) (prod.map m.pin (𝟙 _) ≫ (r.split k).inv)

lemma graph_strip :
    m.graph ≫ strip = prod.map m.pin (𝟙 _) := by
  unfold strip
  rw [← Category.assoc]
  change (_ ≫ (r.split k).inv) ≫ _ = _
  simp

lemma closed_graph [CourtAPI] : ClosedImm m.graph := by
  refine .of_comp (g := strip (r := r)) ?_ (.of_comp (g := toPt _)
    (P.cast_court a k).projective.proper.separated)
  rw [m.graph_strip]
  exact BaseStable.base (P := ClosedImm) (a := prod.fst) (g := prod.fst) m.closed
    (.flip (.of_right (prod.isPullback ..).flip rfl (prod.isPullback ..).flip))

set_option backward.isDefEq.respectTransparency.types false in
lemma half (m : Marking r g) :
    2 * (a.dim + dim r.rear) = P.totalDim := by
  rw [Profile.totalDim, Fintype.sum_sum_type]
  simp only [Profile.panelDim_inl, Profile.panelDim_inr]
  rw [← a.dim_twice, ← Equiv.sum_comp r.places P.dim, Fintype.sum_sum_type]
  change _ = 2 * a.dim + (dim r.front + dim r.rear)
  have : dim r.front = dim r.rear := m.balance
  omega

lemma positive [IsDomain k] [IsPrincipalIdealRing k] (m : Marking r g)
    (h : 0 < P.totalDim) : 0 < dim r.rear := by
  rw [← m.half] at h
  by_cases ha : 0 < a.dim
  · rw [← show dim r.front = dim r.rear from m.balance]
    exact g.drum.room_positive ha m.closed
  omega

def marker [CourtAPI] (pos : 0 < dim r.rear) : P.Marker a k where
  C := g.B ×ₛ row r.rear k
  ι := m.graph
  m := a.dim + dim r.rear
  half := m.half
  pos := by omega
  closed := m.closed_graph
  palace := by
    refine Palace.product g.drum.palace (palace _) (fun x _ => ?_)
      (PicGenerated.maps _ (fun j => ?_))
    · refine PicGenerated.maps _ ?_ ((full_gen _).mp m.full x)
      intro i
      convert PicGenerated.line (Sum.inr (r.front i)) using 1
      change Pic.pull (prod.map m.pin (𝟙 _) ≫ prod.fst) (tile r.front k i).cls = _
      rw [← m.graph_strip]
      rfl
    · convert PicGenerated.line (Sum.inr (r.rear j)) using 1
      change Pic.pull (prod.map m.pin (𝟙 _) ≫ prod.snd) _ = _
      rw [← m.graph_strip]
      rfl

end Marking

open QC

variable {w : List (Step n E)} {b : Mosaic w}
open Filter

section
variable [EmbeddingAPI]

lemma arrange {J : Line X} (hX : ProjMap (toPt X))
    {s : Fin d → J.sheaf.Sec} (hs : Embeds (toPt X) J s)
    (i : P.Aux) (hd : d ≤ P.dim i + 1) :
    ∃ f : X ⟶ P.sash k i, ClosedImm f ∧
      ((ProjB.O1 _).pull (f ≫ (P.sashIso k i).hom)).cls = J.cls := by
  classical
  let l := P.dim i + 1
  let t : Fin l → J.sheaf.Sec := fun j => if h : j.val < d then s ⟨_,h⟩ else 0
  have ht : Embeds (toPt X) J t := hs.span fun j =>
    Submodule.subset_span ⟨j.castLE hd, by simp [t]⟩
  let b : free (pt k) (Fin l) ≅ warpBundle k l :=
    isoOfEquiv (fun _ => Finsupp.linearEquivFunOnFinite ..) (fun _ _ _ => rfl)
  let g := ProjSpace.lift (toPt X) _ _ ht.generates
  refine ⟨g ≫ (Grass.congr 1 b).hom ≫ (P.sashIso k i).inv,
    (ht.closedImm hX.proper.universallyClosed).comp (BaseStable.of_iso ClosedImm _), ?_⟩
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Line.cls_eq_iff]
  exact ⟨(pull g).mapIso (Grass.preIso 1 (Surjective.of_isIso b.inv)) ≪≫
    ProjSpace.liftIso (toPt X) _ _ ht.generates⟩

lemma Drum.bright [CourtAPI] [AmpleAPI] [IsDomain k] [IsPrincipalIdealRing k]
    (h : Drum X d) :
    ∃ L : Fin (d+1) → Line X, FullMark L ∧ ∀ i, VeryAmple (toPt X) (L i) := by
  have proj := (CourtAPI.court h.palace).projective
  obtain ⟨G,hG⟩ := h.supply
  obtain ⟨H,amp⟩ := proj.exists_ample .pt
  choose m hm using fun i => (amp.eventually_line (G i)).exists
  let K : Fin (d+1) → Line X := Fin.cons H (fun i => (G i).mul (H.pow (m i)))
  have ha (i) : Ample (K i) := by
    cases i using Fin.cases with
    | zero => exact amp
    | succ i => simpa [K] using hm i
  choose a pos hv using fun i => (ha i).exists_veryAmple proj.finiteType .pt
  let L i := (K i).pow (a i)
  refine ⟨L, (full_gen _).mpr fun x => PicGenerated.maps (AddMonoidHom.id _) ?_ (hG x), hv⟩
  have key (i) : PicGenerated L (K i).cls := .root (a i) (pos i).ne'
    (by rw [← Line.cls_pow]; exact .line i)
  intro i
  simpa [K] using (key i.succ).add ((key 0).zsmul (m i)).neg

def Marking.Bright {r : Roster P I J} {g : Parade a k} (m : Marking r g) :=
  ∀ i, ClosedImm (m.pin ≫ Space.pi.π _ i) ∧
    VeryAmple (toPt _) ((tile r.front k i).pull m.pin)

lemma bright_marking [CourtAPI] [Nonempty I] (r : Roster P I J) (bal : r.Balance)
    (g : Parade a k)
    (hx : X = g.B) (L : I → Line X) (full : FullMark L)
    (hv : ∀ i, ∃ d, d ≤ P.dim (r.front i) + 1 ∧
      ∃ s : Fin d → _, Embeds (toPt _) (L i) s) :
    ∃ m : Marking r g, m.Bright := by
  subst X
  choose d hd s hs using hv
  have proj := (CourtAPI.court g.drum.palace).projective
  choose f cf line using fun i => arrange proj (hs i) _ (hd i)
  let pin : g.B ⟶ row r.front k := Space.pi.lift f
  have eq (i) : ((tile r.front k i).pull pin).cls = (L i).cls := line i
  have closed : ClosedImm pin := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact .of_comp (g := Space.pi.π _ i) (cf i) (sep ..)
  have marks : FullMark (fun i => (tile r.front k i).pull pin) := by
    simpa only [FullMark, eq] using full
  let m : Marking r g := ⟨pin, closed, marks, bal⟩
  refine ⟨m, fun i => ⟨cf i, ?_⟩⟩
  obtain ⟨e⟩ := (Line.cls_eq_iff ..).mp (eq i)
  exact (hs i).veryAmple.of_iso e.symm

def floorPlan (b : Mosaic w) (D : ℕ) : Profile n E where
  word := w
  m := (b.dim+1) + (b.dim+1)
  dim _ := D

def paired (b : Mosaic w) (D : ℕ) :
    Roster (floorPlan b D) (Fin (b.dim+1)) (Fin (b.dim+1)) :=
  ⟨finSumFinEquiv⟩

def CanMark (g : Parade b k) (D : ℕ) : Prop :=
  (0 < Room.dim (paired b D).rear) ∧ ∃ m : Marking (paired b D) (a := b) g, m.Bright

lemma Parade.canMark [CourtAPI] [AmpleAPI] [IsDomain k] [IsPrincipalIdealRing k]
    (g : Parade b k) :
    ∀ᶠ D in atTop, CanMark g D := by
  obtain ⟨K, full, hv⟩ := g.drum.bright
  choose d s hs using hv
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (Finset.univ.sup d)] with D hd bound
  constructor
  · exact Finset.sum_pos (fun _ _ => hd) Finset.univ_nonempty
  refine bright_marking (a := b) (paired b D) (X := g.B) rfl g rfl K full fun i =>
    ⟨d i, ?_, s i, hs i⟩
  exact (Finset.le_sup (f := d) (Finset.mem_univ i)).trans (bound.trans (Nat.le_succ D))

end

theorem Marking.has_marker {r : Roster P I J} {g : Parade a k}
    (m : Marking r g) (pos : 0 < Room.dim r.rear) :
    ∃ z : P.Marker a k,
      (⟨z.C, z.ι⟩ : Σ C, C ⟶ P.castSpace a k) = ⟨_, m.graph⟩ := by
  have := CourtAPI.proved
  exact ⟨m.marker pos, rfl⟩

theorem Parade.eventually_canMark [IsDomain k] [IsPrincipalIdealRing k]
    (g : Parade b k) :
    ∀ᶠ D in atTop, CanMark g D := by
  have := CourtAPI.proved
  have := ampleAPI
  have := embeddingAPI
  exact g.canMark

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto
