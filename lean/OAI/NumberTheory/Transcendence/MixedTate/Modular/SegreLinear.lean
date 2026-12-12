module

import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage
import OAI.NumberTheory.Transcendence.Geo.Deligne.Detect
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegreCut
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Sub
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Vanish
import OAI.NumberTheory.Transcendence.MumfordTate.Refine.OpenMV
import OAI.NumberTheory.Transcendence.MumfordTate.Refine.SupportLift
import OAI.NumberTheory.Transcendence.MixedTate.Cell.TensorCoh

/-!
# Linear diagrams lemma

After shrinking, a linear-projective Cell admits a cellular filtration
up to equivalence (`linear_open`).

For a Cell on the category of split injective matrices we would like
to prove that after shrinking the base, gauges can be controlled on
the cohomology of the associated projective-space diagram. Using only
Mayer–Vietoris and affine-space invariance, we prove that diagram is
equivalent to one filtered in which the layers are "good" in the
corresponding degree (see Rules). This is the cellular tool to which
we can apply relative cobar.

We first prove this after passing to a compatible diagram of affine
chart intersections. We descend in the height of the Cell: the
max over nodes of degree plus dimension. At each step we salvage
a closed part at each node, including all incoming arrows, the rest
being "good" in the current height by the cutting lemma. Height thus
drops for the salvaged part, until this vanishes altogether.

To reduce to diagrams of chart intersections, take a compatible open
cover of the entire diagram by these. Then fatten the Cell into its
product with the punctured cube of this covering. That doesn't affect
cellular cohomology by Mayer–Vietoris.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

open Filter CategoryTheory AlgebraicGeometry
open Classical
open Cell

variable {J : Type} [SmallCategory J]
variable {K : Type} [Field K] {P : Shrink K}

section

open ZArrow SFT.Locus
open FreeAbelianGroup (of)

variable {S : Scheme.{0}} [IsLocallyNoetherian S]
variable {A : Cell (SFT S)} {n : ℤ}

/-- Controlled for the cell restricted to a system of loci (if it exists). -/
def LocCtrl (A : Cell (SFT S)) (n : ℤ) (L : ∀ i, (A.X i).Locus) : Prop :=
  ∀ d : ∀ i j, (L i).sub ⟶ℤ (L j).sub,
    (∀ i j, comp (d i j) (of (L j).imm) = comp (of (L i).imm) (A.d i j)) →
    ∀ de dd, Controlled n (Cell.mk A.ι A.deg _ d de dd)

variable {L N : ∀ i, (A.X i).Locus}

lemma LocCtrl.empty (h : ∀ i, L i = ⊥) : LocCtrl A n L := by
  intro d _ de dd
  refine .zero _ _ (fun F t => ?_)
  apply Cell.acyclic
  exact fun i => t.empty (show IsEmpty (L i).sub.X by rw [h]; infer_instance)

lemma LocCtrl.step (h : LocCtrl A (n-1) N)
    (pair : ∀ i, PurePair (n - A.deg i) (L i) (N i))
    (catching : ∀ i j, ∃ f, comp f (of (N j).imm) = comp (of (L i).imm) (A.d i j)) :
    LocCtrl A n L := by
  intro d comm de dd
  let B := Cell.mk A.ι A.deg _ d de dd
  let l (i) : N i ≤ L i := (pair i).le
  have fac (i j) : ∃ f, comp f (of (incl (l j))) = d i j := by
    obtain ⟨f, e⟩ := catching i j
    refine ⟨f, (cancel_of_mono (L j).imm).mp ?_⟩
    rw [ZArrow.assoc, of_comp_of, incl_imm, comm, e]
  let C : Subcell B := {
    X := fun i => (N i).sub
    f := fun i => incl (l i)
    mono := fun i => by dsimp [B]; infer_instance
    stable := by
      intro i j
      obtain ⟨f, e⟩ := fac i j
      exact ⟨comp (of (incl (l i))) f, (ZArrow.assoc ..).trans
        (congrArg (comp (of (incl (l i)))) e)⟩
  }
  have c : C.Catches := fac
  refine .step C.incl (h C.d ?_ C.cell.d_deg C.cell.dd)
    (.span _ _ _ c.sum_id ?_)
  · intro i j
    have e : comp (C.d i j) (of (incl (l j))) = comp (of (incl (l i))) (d i j) := C.d_f i j
    rw [← incl_imm (l j), ← of_comp_of, ← ZArrow.assoc, e,
      ZArrow.assoc, comm, ← ZArrow.assoc, of_comp_of, incl_imm]
  · intro i
    simpa only [sub_add_cancel] using (pair i).good.shift (A.deg i)

end

section

open ZArrow SFT.Locus
open FreeAbelianGroup (of)

variable {S : Scheme.{0}} [IsLocallyNoetherian S]
variable (A : Cell J) (X : J ⥤ SFT S)

lemma catching_map (L N : ∀ i, (X.obj (A.X i)).Locus) (i j : A.ι)
    (h : A.deg i = A.deg j + 1 → ∀ f, L i ≤ (N j).pull (X.map f)) :
    ∃ f, comp f (of (N j).imm) = comp (of (L i).imm) ((A.map X).d i j) := by
  by_cases e : A.deg i = A.deg j + 1
  · rw [map_d]
    induction A.d i j using FreeAbelianGroup.induction_on with
    | zero => exact ⟨0, by simp⟩
    | of f =>
      refine ⟨of ((X.map f).restrictLocus _ _ (h e f)), ?_⟩
      rw [of_comp_of, SFT.Hom.restrictLocus_imm, mapZ_of, of_comp_of]
    | neg f ih =>
      obtain ⟨g, hg⟩ := ih
      exact ⟨-g, by simp [hg]⟩
    | add _ _ ih k =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨f, hf⟩ := k
      exact ⟨g+f, by simp [hg,hf]⟩
  exact ⟨0, by rw [(A.map X).d_deg i j e, comp_zero, zero_comp]⟩

variable (L : ∀ j, (X.obj j).Locus)
  (h : ∀ {j k} (f : j ⟶ k), L j ≤ (L k).pull (X.map f))

@[implicit_reducible]
def restrictDiag : J ⥤ SFT S where
  obj j := (L j).sub
  map f := (X.map f).restrictLocus _ _ (h f)
  map_id j := by rw [← cancel_mono (L j).imm]; simp
  map_comp {j k t} _ _ := by rw [← cancel_mono (L t).imm]; simp

def diagImm : restrictDiag X L h ⟶ X where
  app j := (L j).imm
  naturality _ _ f := SFT.Hom.restrictLocus_imm _ _ _ (h f)

lemma restrictCtrl (n : ℤ) (p : LocCtrl (A.map X) n (fun i => L (A.X i))) :
    Controlled n (A.map (restrictDiag X L h)) :=
  p _ (fun i j => naturality (diagImm X L h) (A.d i j)) _ _

end

namespace Scene

/-! The recursion: the height bound is degree plus projective dimension.
At each step we can cut independently at each node; we enforce that
the new pieces catch all old incoming pieces. This is possible precisely
because of the degree drop. -/

variable (M : Scene P J) (A : Cell J)

abbrev Shapes := ∀ a : A.ι, Pack K (M.Idx (A.X a))

def Fits (s : M.Shapes A) (n : ℤ) : Prop :=
  ∀ a, SmallDim (s a) (n - A.deg a)

def Lands (s t : M.Shapes A) : Prop :=
  ∀ a b, A.deg a = A.deg b + 1 → ∀ (f : A.X a ⟶ A.X b),
    ∀ V ∈ s a, Caught (push (M.mat f) V) (t b)

variable {M A} (d : M.Opens)

abbrev zones (s : M.Shapes A) (i : P.I) (a : A.ι) :=
  P.region i (d.del (A.X a)) (s a)

variable [FinCategory J]

lemma lands_zones {s t : M.Shapes A} (h : M.Lands A s t) :
    ∀ᶠ i in P.l, ∀ (a b : A.ι), A.deg a = A.deg b + 1 →
      ∀ f, zones d s i a ≤ (zones d t i b).pull ((M.space i).map f) := by
  refine eventually_all.mpr fun a => eventually_all.mpr fun b =>
    eventually_all.mpr fun e => eventually_all.mpr fun f => ?_
  filter_upwards [d.ok, (t b).eventually_all.mpr fun _ _ => M.flat_ar f _] with i ok p
  intro x hx
  refine ⟨?_, ok f _ hx.2⟩
  obtain ⟨V, v, hv⟩ := (P.mem_total i _ _).mp hx.1
  obtain ⟨W, w, l⟩ := h _ _ e f V v
  exact P.summand i w ((p W w x).mpr (P.mono i (push_le.mp l) hv))

variable [Infinite K] (hd : ∀ a : A.ι, (d.del (A.X a)).Nonempty)
include hd

lemma smaller_lemma (s : M.Shapes A) (n : ℤ) (h : M.Fits A s n) (k : M.Lands A s s) :
    ∃ t, M.Fits A t (n-1) ∧ M.Lands A s t ∧ M.Lands A t t ∧
      ∀ᶠ i in P.l, ∀ a, PurePair (n - A.deg a) (zones d s i a) (zones d t i a) := by
  let u (b) := (Finset.univ.filter (fun a => A.deg a = A.deg b + 1)).biUnion fun a =>
    Finset.univ.biUnion fun f : A.X a ⟶ A.X b => (s a).image (push (M.mat f))
  have mem (b W) : W ∈ u b ↔ ∃ a, A.deg a = A.deg b + 1 ∧
      ∃ f, ∃ V ∈ s a, push (M.mat f) V = W := by simp [u]
  have inc (b) : Inside (u b) (s b) := by
    intro W w
    obtain ⟨a, e, f, V, v, rfl⟩ := (mem b W).mp w
    exact k a b e f V v
  have sm (b) : SmallDim (u b) (n - A.deg b - 1) := by
    intro W w ne
    obtain ⟨a, e, f, V, v, rfl⟩ := (mem b W).mp w
    have hn : V ≠ ⊥ := by rintro rfl; exact ne (Submodule.map_bot _)
    apply (pdim_push _ _).trans
    exact (h a V v hn).trans (by omega)
  choose t fit sub su pp using fun b => P.lower (hd b) (d.hypers _) (h b) (sm b) (inc b)
  have l : M.Lands A s t := fun a b e f V v =>
    su b _ ((mem b _).mpr ⟨a, e, f, V, v, rfl⟩)
  refine ⟨t, fun a => by rw [sub_right_comm]; exact fit a, l, ?_, eventually_all.mpr pp⟩
  intro a b e f W w
  obtain ⟨V, v, vw⟩ := sub a W w
  exact (l a b e f V v).smaller (push_mono _ vw)

lemma zones_ctrl_aux (m : ℕ) (s : M.Shapes A) (n : ℤ) (h : M.Fits A s n) (k : M.Lands A s s)
    (bound : ∀ a, n - A.deg a < m) :
    ∀ᶠ i in P.l, LocCtrl (A.map (M.space i)) n (zones d s i) := by
  induction m generalizing s n with
  | zero =>
    exact Eventually.of_forall fun i => LocCtrl.empty
      (fun a => P.region_bot i (h a) (by simpa using bound a))
  | succ m ih =>
    obtain ⟨t, fit, st, tt, pp⟩ := smaller_lemma d hd s n h k
    have j := ih t (n-1) fit tt (fun a => by have := bound a; omega)
    filter_upwards [j, pp, lands_zones d st] with i c p l
    exact c.step p (fun a b => catching_map A (M.space i)
      (zones d s i) (zones d t i) a b (l a b))

abbrev Opens.chart (w : M.Opens) (i : P.I) (j : J) :=
  SFT.Locus.opens _ (w.opens i j)

abbrev Opens.charts (w : M.Opens) (i : P.I) (o : w.Ok i) :=
  restrictDiag (M.space i) (w.chart i) (fun f _ hx => o f _ hx)

lemma charts_ctrl : ∃ n, ∀ᶠ i in P.l, ∀ o,
    Controlled n (A.map (d.charts i o)) := by
  let s : M.Shapes A := fun _ => {⊤}
  obtain ⟨n, hn⟩ := (Set.finite_range (fun a =>
    pdim (⊤ : Plane K (M.Idx (A.X a))) + A.deg a)).bddAbove
  obtain ⟨k, hk⟩ := (Set.finite_range (fun a => n - A.deg a)).bddAbove
  have fit : M.Fits A s n := by
    intro a V v _
    obtain rfl := Finset.mem_singleton.mp v
    exact le_sub_iff_add_le.mpr (hn ⟨a, rfl⟩)
  have land : M.Lands A s s := fun _ _ _ _ _ _ =>
    ⟨⊤, Finset.mem_singleton_self _, le_top⟩
  have c := zones_ctrl_aux d hd (k.toNat+1) s n fit land
    (fun a => (hk ⟨a, rfl⟩).trans_lt (by omega))
  refine ⟨n, ?_⟩
  filter_upwards [c] with i ci o
  apply restrictCtrl
  convert ci using 1
  funext a
  unfold zones Shrink.region patch
  simp only [s, Shrink.total_singleton, Shrink.flat_top, SFT.Locus.closed_top, top_inf_eq]

end Scene

section

open SFT.Locus

variable {S : Scheme.{0}} [IsLocallyNoetherian S] (X : SFT S)

abbrev onOpen : X.X.Opens ⥤ SFT S where
  obj U := (opens X U).sub
  map f := incl (leOfHom f)
  map_id _ := incl_self _
  map_comp _ _ := (incl_incl ..).symm

lemma onOpen_open {U V} (f : U ⟶ V) : IsOpenImmersion ((onOpen X).map f).hom :=
  isOpen_incl U (inf_eq_right.mpr (show opens X U ≤ opens X V from leOfHom f)).symm
    (leOfHom f)

lemma range_onOpen {U V} (f : U ⟶ V) :
    Set.range ((onOpen X).map f).hom = (opens X V).imm.hom ⁻¹' U :=
  range_incl (show opens X U ≤ opens X V from leOfHom f)

lemma onOpen_pb {U V W T} (i : U ⟶ T) (j : V ⟶ T) (a : W ⟶ U) (b : W ⟶ V)
    (h : W = U ⊓ V) :
    IsPullback ((onOpen X).map a).hom ((onOpen X).map b).hom
      ((onOpen X).map i).hom ((onOpen X).map j).hom := by
  subst W
  have := onOpen_open X i
  have := onOpen_open X b
  apply IsOpenImmersion.isPullback
  · rw [← SFT.comp_hom, ← SFT.comp_hom, ← Functor.map_comp, ← Functor.map_comp,
      Subsingleton.elim (b ≫ j) (a ≫ i)]
  · apply SetLike.coe_injective
    change ((onOpen X).map j).hom ⁻¹' Set.range ((onOpen X).map i).hom =
      Set.range ((onOpen X).map b).hom
    apply Set.ext
    intro x
    rw [Set.mem_preimage, range_onOpen, range_onOpen, Set.mem_preimage,
      ← Scheme.Hom.comp_apply, ← SFT.comp_hom, show
      (onOpen X).map j ≫ (opens X T).imm = (opens X V).imm from
        incl_imm (show opens X V ≤ opens X T from leOfHom j)]
    exact (and_iff_left ((opens X V).mem_imm x)).symm

lemma onOpen_exc {U V T} (i : U ⟶ T) (j : V ⟶ T) (h : T = U ⊔ V) :
    IsMVExcision ((onOpen X).map i).hom ((onOpen X).map j).hom := by
  have := onOpen_open X i
  have := onOpen_open X j
  apply Or.inr
  apply IsOpenExcision.of_or
  subst T
  rw [range_onOpen, range_onOpen]
  exact fun x => (opens X (U ⊔ V)).mem_imm x

variable (F : (SFT S)ᵒᵖ ⥤ Cx)

lemma onOpen_mv (h : Test F) : Cube.BinaryMV ((onOpen X).op ⋙ F) :=
  fun _ _ => h.square (onOpen_exc X _ _ rfl) (onOpen_pb X _ _ _ _ rfl)

variable {ι : Type} [LinearOrder ι] [Fintype ι]

lemma qiso_cube (h : Test F) (U : ι → X.X.Opens) (cover : (⨆ i, U i) = ⊤) :
    (pull ((Cube.opens U ⋙ onOpen X).op ⋙ F) (Cube.augBase ι)).Qiso := by
  apply (Cube.qiso_pull_augBase _).mpr
  refine Cube.acyclic_opens U _ cover (onOpen_mv X F h) ?_
  exact h.empty (inferInstance : IsEmpty (⊥ : X.Locus).sub.X)

end

section

variable {S : Scheme.{0}}
variable {C : Type} [SmallCategory C]

lemma uEquiv_tensor_right (G : J × C ⥤ SFT S) (A : Cell J)
    {B B' : Cell C} (f : B ⟶ B')
    (h : ∀ F, Test F → ∀ j,
      (pull (((Prod.sectR j C ⋙ G).op) ⋙ F) f).Qiso) :
    UEquiv (tensorMap G (𝟙 A) f) := by
  intro F t
  have e := flatten_naturality G F (𝟙 A) f
  rw [pull_id, Category.id_comp] at e
  apply (Cx.qiso_iff_square e.symm (Cx.iso_qiso _) (Cx.iso_qiso _)).mp
  apply qiso_cohTrans
  exact fun _ => h F t _

lemma uEquiv_full {X Y : J ⥤ SFT S} (A : Cell J)
    (t : X ⟶ Y) (imm : ∀ j, IsImmersion (t.app j).hom)
    (full : ∀ j, Set.range (t.app j).hom = Set.univ) :
    UEquiv (A.mapTrans t) := by
  intro F h
  apply (Cx.qiso_iff_square (cohMapIso_trans F t).symm (Cx.iso_qiso _) (Cx.iso_qiso _)).mpr
  apply qiso_cohTrans
  intro i
  have : IsClosedImmersion (t.app (A.X i)).hom :=
    IsClosedImmersion.of_isPreimmersion _ (by rw [full]; exact isClosed_univ)
  exact h.toMV.qiso_closed_full _ (full _)

end

namespace Scene

/-! Replacing the scene by its cell of open intersections, from finite
cubical descent. -/

variable {ι : Type}
variable (M : Scene P J)

abbrev cubeScene (ι : Type) := M.pull (CategoryTheory.Prod.fst J (Cube ι))

variable {M} (d : ι → M.Opens)

def cubeDel : (M.cubeScene ι).Opens where
  del x := x.2.unop.biUnion (fun a => (d a).del x.1)
  hypers x _ h := by
    obtain ⟨a, _, l⟩ := Finset.mem_biUnion.mp h
    exact (d a).hypers x.1 _ l
  compat f V h := by
    obtain ⟨a, m, l⟩ := Finset.mem_biUnion.mp h
    obtain ⟨W, w, e⟩ := (d a).compat f.1 _ l
    exact ⟨W, Finset.mem_biUnion.mpr ⟨_, Cube.subset f.2 m, w⟩, e⟩

variable (i : P.I)

lemma cube_open (j : J) (x : Cube ι) :
    (cubeDel d).opens i (j,x) = (Cube.opens (fun a => (d a).opens i j)).obj x := by
  let s := x.unop
  let c := s.biUnion fun a => (d a).del j
  change P.exterior i c = ⨅ a ∈ s, (d a).opens i j
  apply le_antisymm
  · refine le_iInf₂ fun a m y hy bad => hy ?_
    exact P.inside i (Inside.subset (s := (d a).del j)
      (fun _ v => Finset.mem_biUnion.mpr ⟨a, m, v⟩)) bad
  · intro y hy bad
    obtain ⟨V, v, hv⟩ := (P.mem_total i c y).mp bad
    obtain ⟨a, m, e⟩ := Finset.mem_biUnion.mp v
    have : y ∈ (d a).opens i j := (iInf₂_le (f := fun a _ => (d a).opens i j) a m) hy
    exact this (P.summand i e hv)

variable (o : (cubeDel d).Ok i)

lemma cube_functor (j : J) :
    Prod.sectR j (Cube ι) ⋙ (cubeDel d).charts i o =
      Cube.opens (fun a => (d a).opens i j) ⋙ onOpen ((M.space i).obj j) := by
  let W := Cube.opens (fun a => (d a).opens i j)
  have uniqueHom (x y : ((M.space i).obj j).X.Opens) :
      Subsingleton (x ⟶ y) := inferInstance
  let V : Cube ι ⥤ ((M.space i).obj j).X.Opens := {
    obj := fun x => (cubeDel d).opens i (j,x)
    map := fun f => eqToHom (cube_open d i j _) ≫ W.map f ≫
      eqToHom (cube_open d i j _).symm
    map_id := fun _ => @Subsingleton.elim _ (uniqueHom _ _) _ _
    map_comp := fun _ _ => @Subsingleton.elim _ (uniqueHom _ _) _ _
  }
  have e : V = W := CategoryTheory.Functor.ext (cube_open d i j)
    (fun _ _ _ => Subsingleton.elim ..)
  change _ = W ⋙ _
  rw [← e]
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  let L (x : Cube ι) : ((M.space i).obj j).Locus := SFT.Locus.opens _ (V.obj x)
  have l : L x ≤ L y := leOfHom (V.map f)
  have k : L x ≤ (L y).pull ((M.space i).map (𝟙 j)) := by
    rwa [(M.space i).map_id, SFT.Locus.pull_id]
  change ((M.space i).map (𝟙 j)).restrictLocus _ _ k =
    𝟙 _ ≫ SFT.Locus.incl l ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id, (M.space i).map_id]
  exact SFT.Hom.restrictLocus_id _ _ l

def collapse :
    Prod.sectL J (Cube.empty (ι := ι)) ⋙ (cubeDel d).charts i o ⟶ M.space i :=
  Functor.whiskerLeft (Prod.sectL J (Cube.empty (ι := ι))) (diagImm _ _ _)

variable (A : Cell J)

lemma collapse_equiv : UEquiv (A.mapTrans (collapse d i o)) := by
  let L (j : J) := (cubeDel d).chart i (j, Cube.empty)
  apply uEquiv_full
  · intro j
    exact inferInstanceAs (IsImmersion (L j).imm.hom)
  · intro j
    change Set.range (L j).imm.hom = _
    rw [SFT.Locus.range_imm]
    unfold L Opens.chart
    rw [cube_open, Cube.opens_empty]
    rfl

variable [LinearOrder ι] [Fintype ι]

abbrev fat (ι : Type) [LinearOrder ι] [Fintype ι] (A : Cell J) :=
  tensor (𝟭 (J × Cube ι)) A (Cube.punctBase ι)

lemma from_fat (cov : ∀ j x, ∃ a, x ∈ (d a).opens i j)
    {n : ℤ} (h : Controlled n ((fat ι A).map ((cubeDel d).charts i o))) :
    Controlled n (A.map (M.space i)) := by
  let G := (cubeDel d).charts i o
  have p : Controlled n (tensor G A (Cube.punctBase ι)) :=
    (Controlled.iso_iff (mapTensorIso (𝟭 _) G _ _)).mp h
  refine .replace _ ?_ (collapse_equiv d i o A)
  apply (Controlled.iso_iff (tensorSingleRight G A Cube.empty)).mp
  refine .replace (tensorMap G (𝟙 A) (Cube.augBase ι)) p (uEquiv_tensor_right G A _ ?_)
  intro F t j
  unfold G
  rw [cube_functor]
  apply qiso_cube _ _ t
  refine top_unique fun x _ => ?_
  obtain ⟨a, ha⟩ := cov j x
  exact (le_iSup (fun a => (d a).opens i j) a) ha

lemma cubeDel_ne (h : ∀ a, (d a).onCharts)
    (x : (fat ι A).ι) : ((cubeDel d).del ((fat ι A).X x)).Nonempty := by
  let j := A.X x.1
  have : x.2.val.unop.Nonempty := x.2.property
  obtain ⟨a, m⟩ := this
  obtain ⟨D, k⟩ := h a j
  exact ⟨_, Finset.mem_biUnion.mpr ⟨_, m, k⟩⟩

variable (M) [FinCategory J] [Infinite K]

lemma scene_ctrl : ∃ n, ∀ᶠ i in P.l, Controlled n (A.map (M.space i)) := by
  obtain ⟨m, d, ok, cov⟩ := M.cover
  let : FinCategory (J × Cube (Fin m)) := {
    fintypeHom := fun x y => inferInstanceAs (Fintype ((x.1 ⟶ y.1) × (x.2 ⟶ y.2)))
  }
  obtain ⟨n, h⟩ := charts_ctrl (cubeDel d) (cubeDel_ne d A ok)
  refine ⟨n, ?_⟩
  filter_upwards [h, cov, (cubeDel d).ok] with i c u o
  exact from_fat d i o A u (c o)

end Scene

public theorem linear_controlled {K : Type} [Field K] [Infinite K] {P : Shrink K}
    {R : Type} [CommRing R] (c : Coeff P R) (A : Cell (PMat R)) :
    ∃ n, ∀ᶠ i in P.l, Controlled n (A.map (PMat.proj (P.S i) (c.atStage i))) := by
  let M : Scene P A.Supp := { R := R, coeff := c, diag := A.suppIncl }
  obtain ⟨n, h⟩ := M.scene_ctrl A.suppCell
  refine ⟨n, ?_⟩
  filter_upwards [h] with i k
  rw [← A.suppCell_map]
  exact (Controlled.iso_iff (mapCompIso ..)).mp k

variable (Y : Scheme.{0}) [IsIntegral Y]

abbrev Nhds := {U : Y.Opens // genericPoint Y ∈ U}

local instance : Nonempty (Nhds Y) := ⟨⟨⊤, trivial⟩⟩

local instance : IsCodirectedOrder (Nhds Y) :=
  ⟨fun u v => ⟨⟨u.val ⊓ v.val, u.property, v.property⟩,
    (inf_le_left : u.val ⊓ v.val ≤ u.val), (inf_le_right : u.val ⊓ v.val ≤ v.val)⟩⟩

lemma in_rng (i : Nhds Y) : genericPoint Y ∈ (i.val.ι ''ᵁ ⊤) := by simp [i.property]

def nhGen (i : Nhds Y) : Γ(i.val.toScheme, ⊤) →+* Y.functionField :=
  (Y.presheaf.germ _ _ (in_rng Y i)).hom

variable [IsLocallyNoetherian Y]

def nhShrink : Shrink Y.functionField where
  I := Nhds Y
  S i := i.val.toScheme
  ln _ := by infer_instance
  red _ := by infer_instance
  gen := nhGen Y
  inj i := by
    let U := i.val.ι ''ᵁ ⊤
    have : Nonempty U.toScheme := ⟨⟨_, in_rng Y i⟩⟩
    exact Y.germToFunctionField_injective U
  l := atBot
  eventual a := by
    obtain ⟨U, h, s, e⟩ := Y.presheaf.exists_germ_eq a
    filter_upwards [eventually_le_atBot (⟨U,h⟩ : Nhds Y)] with i le
    have k : i.val.ι ''ᵁ ⊤ ≤ U := by simpa using (show i.val ≤ U from le)
    exact ⟨_, (Y.presheaf.germ_res_apply (homOfLE k) _ (in_rng Y i) s).trans e⟩

def nhCoeff : Coeff (nhShrink Y) Γ(Y, ⊤) where
  gen := (Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom
  atStage := fun (i : Nhds Y) => i.val.ι.appTop.hom
  agrees i := RingHom.ext fun a =>
    Y.presheaf.germ_res_apply (homOfLE le_top) _ (in_rng Y i) a

public theorem linear_open (S : Scheme.{0}) [IsIntegral S] [IsLocallyNoetherian S]
    [Infinite Γ(S, ⊤)] (A : Cell (PMat Γ(S, ⊤))) :
    ∃ U : S.Opens, IsAffineOpen U ∧ Nonempty U.toScheme ∧
      ∃ n, Controlled n (A.map (PMat.proj U.toScheme U.ι.appTop.hom)) := by
  let top : S.Opens := ⊤
  have : Nonempty top.toScheme := ⟨⟨genericPoint S, trivial⟩⟩
  have : Infinite S.functionField :=
    Infinite.of_injective _ (S.germToFunctionField_injective top)
  obtain ⟨n, h⟩ := linear_controlled (nhCoeff S) A
  change ∀ᶠ i : Nhds S in atBot, Controlled n
    (A.map (PMat.proj i.val.toScheme i.val.ι.appTop.hom)) at h
  obtain ⟨V, hv⟩ := eventually_atBot.1 h
  obtain ⟨U, aff, mem, sub⟩ := exists_isAffineOpen_mem_and_subset V.property
  exact ⟨U, aff, ⟨⟨_, mem⟩⟩, n, hv ⟨U, mem⟩ sub⟩

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre
