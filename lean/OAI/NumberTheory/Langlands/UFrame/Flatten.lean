module

public import OAI.NumberTheory.Langlands.UFrame.BrewWindow
public import OAI.NumberTheory.Langlands.Cloud.Spree.Whole.SpreeWhole
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
Flatten an iterated brew into a brew over bind.

`U.flatten V P`: embedding over the evident inclusion of double families.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open CategoryTheory.Langlands

open scoped Ac

open Filter Cloud Wires
open scoped Topology

variable [Serre.Available.{0}] [Brew]
variable {I : Type} (U : UFrame I)
variable {J : I → Type} (V : ∀ i, UFrame (J i)) (P : ∀ i, J i → Cloud)

local notation "Q" => (fun i => brew (V i) (P i))
local notation "A" => U.brew Q
local notation "R" => (fun k : Sigma J => P (Sigma.fst k) (Sigma.snd k))
local notation "B" => brew (U.bind V) R
local notation "both" => U.bind V
local notation "hi" => U.pass Q

omit [Serre.Available.{0}] [Brew] in
private lemma limits (f : Sigma J → ℝ) (g : I → ℝ) (x : ℝ)
    (h : Tendsto g U.f (𝓝 x))
    (hf : ∀ i, Tendsto (fun j => f ⟨i,j⟩) (V i).f (𝓝 (g i))) :
    Tendsto f (both).f (𝓝 x) := by
  intro s hs
  obtain ⟨t, ht, ho, hm⟩ := mem_nhds_iff.mp hs
  change ∀ᶠ i in U.f, ∀ᶠ j in (V i).f, f ⟨i,j⟩ ∈ s
  filter_upwards [h.eventually (ho.eventually_mem hm)] with i hi'
  exact ((hf i).eventually (ho.eventually_mem hi')).mono fun _ => fun hz => ht hz

@[expose, instance_reducible]
def flattenF : TFun (A).N (B).N where
  obj X := (both).feed R (fun k => (V k.1).pass (P k.1) k.2 (hi k.1 X)) (by
    obtain ⟨z,hz⟩ := exists_gt ((A).W.rank X)
    refine ⟨z, ?_⟩
    exact (limits U V _ _ _ (U.tendsto_brew_rank Q X)
      (fun i => (V i).tendsto_brew_rank (P i) (hi i X))).eventually (ge_mem_nhds hz))
  map f := (both).feedMor _ _ _ fun k => ((V k.1).pass _ k.2).map ((hi k.1).map f)
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl
  mul _ _ := IsoA.refl _
  unit := IsoA.refl _
  mul_nat _ _ := by apply StrictTFun.mul_nat; rfl
  assoc _ _ _ := by apply StrictTFun.assoc; rfl
  braid _ _ := by apply StrictTFun.braid; rfl
  lunit _ := by apply StrictTFun.lunit; rfl
  runit _ := by apply StrictTFun.runit; rfl

local notation "F" => U.flattenF V P

namespace Flatten

abbrev Raw (d : ℝ) (X : (A).N) :=
  (both).RawCut R d (F X)

@[expose]
def nest (d : ℝ) (X : (A).N) (f : Raw U V P d X) :=
  U.bsub Q d X (fun i =>
    (V i).bsub (P i) d (hi i X) (fun j => f ⟨i,j⟩))

lemma nest_surjective (d : ℝ) (X : (A).N) :
    Function.Surjective (nest U V P d X) := by
  intro a
  obtain ⟨g,rfl⟩ := U.bsub_surjective Q d X a
  choose f hf using fun i => (V i).bsub_surjective (P i) d (hi i X) (g i)
  exact ⟨fun k => f k.1 k.2, congrArg (U.bsub Q d X) (funext hf)⟩

section
variable (d : ℝ) (X : (U.brew fun i => (V i).brew (P i)).N)

local notation "N" => nest U V P d X
local notation "T" => bsub both R d (F X)

private lemma nest_len (f : Raw U V P d X) :
    (len (B).C).sb (T f) = (len (A).C).sb (N f) :=
  tendsto_nhds_unique ((both).bsub_len _ d _ f)
    (limits U V _ _ _ (U.bsub_len Q d X _)
      (fun i => (V i).bsub_len (P i) d (hi i X) _))

private lemma nest_inf (f g : Raw U V P d X) :
    N (fun k => f k ⊓ g k) = N f ⊓ N g := by
  unfold nest
  rw [← bsub_inf]
  exact congrArg _ (funext fun i => (V i).bsub_inf (P i) d (hi i X) _ _)

private lemma nest_le {f g : Raw U V P d X} (h : N f ≤ N g) :
    T f ≤ T g := by
  refine inf_eq_left.mp ((len_faithful _).sb_eq inf_le_left ?_)
  rw [← bsub_inf, nest_len, nest_len, nest_inf, inf_eq_left.mpr h]

private def sp (p : Sb ((A).W.eval d X)) : Sb ((B).W.eval d (F X)) :=
  T (nest_surjective U V P d X p).choose

private lemma sp_nest (f : Raw U V P d X) :
    sp U V P d X (N f) = T f := by
  have h := (nest_surjective U V P d X (N f)).choose_spec
  exact le_antisymm (nest_le _ _ _ _ _ h.le) (nest_le _ _ _ _ _ h.ge)

private lemma nest_bot : N (fun _ => ⊥) = ⊥ := by
  unfold nest
  refine Eq.trans ?_ (U.bsub_bot Q d X)
  exact congrArg _ (funext fun i => (V i).bsub_bot (P i) d (hi i X))

private lemma nest_top : N (fun _ => ⊤) = ⊤ := by
  unfold nest
  refine Eq.trans ?_ (U.bsub_top Q d X)
  exact congrArg _ (funext fun i => (V i).bsub_top (P i) d (hi i X))

end

abbrev Edge (d c : ℝ) (X Y : (A).N) :=
  (both).RawEdge R d c (F X) (F Y)

section
variable (d c : ℝ) (X Y : (U.brew fun i => (V i).brew (P i)).N)

@[expose]
def edge (f : Edge U V P d c X Y) :=
  U.bedge Q d c X Y (fun i =>
    (V i).bedge (P i) d c (hi i X) (hi i Y) (fun j => f ⟨i,j⟩))

local notation "edgeXY" => edge U V P d c X Y

private lemma nest_pull (f : Edge U V P d c X Y) (p : Raw U V P c Y) :
    nest U V P d X (fun k => (f k).pull (p k)) =
      (edgeXY f).pull (nest U V P c Y p) := by
  unfold nest edge
  rw [← bsub_pull]
  exact congrArg _ (funext fun i => (V i).bsub_pull (P i) d c (hi i X) (hi i Y) _ _)

private lemma sp_pull (f : Edge U V P d c X Y) (p : Sb ((A).W.eval c Y)) :
    sp U V P d X ((edgeXY f).pull p) =
      ((both).bedge R d c (F X) (F Y) f).pull (sp U V P c Y p) := by
  obtain ⟨p,rfl⟩ := nest_surjective U V P c Y p
  rw [← nest_pull, sp_nest, sp_nest, bsub_pull]

end

private lemma mono {d} {X : (A).N} : Monotone (sp U V P d X) := by
  intro p q h
  obtain ⟨p,rfl⟩ := nest_surjective U V P d X p
  obtain ⟨q,rfl⟩ := nest_surjective U V P d X q
  rw [sp_nest, sp_nest]
  exact nest_le _ _ _ _ _ h

local notation "passF" => pass both R

private def spree : (A).Spree B (F).toAF where
  scale := 1
  pos := zero_lt_one
  sp := sp U V P _ _
  sp_bot d X := by rw [← nest_bot, sp_nest, bsub_bot]
  sp_top d X := by rw [← nest_top, sp_nest, bsub_top]
  inc {d X Y} u _ q h := by
    rw [Mor.push_le_iff] at h ⊢
    exact (mono _ _ _ h).trans_eq (sp_pull U V P d d X Y
      (fun k => ((R k).W.eval d).map ((passF k).map ((F).map u))) q)
  len_sp {d X} p := by
    obtain ⟨p,rfl⟩ := nest_surjective U V P d X p
    rw [sp_nest, nest_len, one_mul]
  sp_pull_down {c d X} h p :=
    sp_pull U V P d c X X (fun k => (R k).W.down h _) p

variable [ExtensionKit.{0,0}]

private lemma nest_cyl (d : ℝ) (X : (A).N) (f : Raw U V P d X) (Z : (A).N) :
    nest U V P d (X ⊗ₒ Z) (fun k => (R k).R.cyl (passF k (F Z)) (f k)) =
      (A).R.cyl Z (nest U V P d X f) := by
  unfold nest
  rw [← bsub_cyl]
  exact congrArg _ (funext fun i => (V i).bsub_cyl (P i) d (hi i X) _ (hi i Z))

private lemma whole : Spree.Whole F (spree U V P) where
  scale := rfl
  clean {d X} p q := by
    obtain ⟨p,rfl⟩ := nest_surjective U V P d X p
    obtain ⟨q,rfl⟩ := nest_surjective U V P d X q
    simp only [Spree.Clean,spree, ← nest_inf, sp_nest, bsub_inf]
  whisk Z := by
    intro d X p
    obtain ⟨p,rfl⟩ := nest_surjective U V P d X p
    have mul : ((F).mul X Z).hom = aid _ := rfl
    simp only [mul, AF.map_aid, Mor.aid_push, spree, ← nest_cyl, sp_nest]
    exact (both).bsub_cyl R d (F X) p (F Z)

def over : EmbOver A B F :=
  (whole U V P).over

end Flatten

variable [ExtensionKit.{0,0}]
open Flatten

/-- Flatten into one brew over the bind ultrafilter. -/
@[expose, instance_reducible]
def flatten : Emb A B :=
  (over U V P).emb

lemma flatten_F : (U.flatten V P).F = F := rfl

lemma flatten_sub_nest (d) (X : (A).N) (f : Raw U V P d X) :
    (U.flatten V P).sub (nest U V P d X f) = (both).bsub R d (F X) f :=
  ((whole U V P).sub _).trans (sp_nest ..)

omit [ExtensionKit.{0,0}] in
private lemma edge_graph (d) (X Y : (A).N) (f : Edge U V P d d X Y) :
    nest U V P d (bip X Y) (fun k => ((R k).W.eval d).graphSb (f k)) =
      ((A).W.eval d).graphSb (edge U V P d d X Y f) := by
  unfold nest edge
  rw [← bsub_graph]
  exact congrArg _ (funext fun i => (V i).bsub_graph (P i) d (hi i X) (hi i Y) _)

private lemma flatten_arr_eq (d) (X Y : (A).N) (f : Edge U V P d d X Y) :
    (U.flatten V P).arr (edge U V P d d X Y f) =
      (both).bedge R d d (F X) (F Y) f := by
  refine ((U.flatten V P).rel_arr _).unique ?_
  rw [Spree.Rel, Emb.spree_sp, ← edge_graph, flatten_sub_nest]
  exact (both).bsub_graph R d (F X) (F Y) f

omit [ExtensionKit.{0,0}] in
private lemma edge_down {d b} (c) (h : d ≤ b) (X Y : (A).N) (f : Edge U V P d c X Y) :
    edge U V P b c X Y (fun k => (R k).W.down h _ ≫ₐ f k) =
      (A).W.down h X ≫ₐ edge U V P d c X Y f := by
  unfold edge
  rw [← bedge_down, ← bedge_seq]
  exact congrArg _ (funext fun i => (V i).bedge_seq (P i) b d (hi i X) (hi i X) (b := c)
    (Z := hi i Y) (fun _ => Wires.down _ h _) _)

lemma flatten_arr_edge (d c) (X Y : (A).N) (f : Edge U V P d c X Y) :
    (U.flatten V P).arr (edge U V P d c X Y f) =
      (both).bedge R d c (F X) (F Y) f := by
  choose g hg using fun k => (R k).W.X_arrow (f k) (le_max_left d c) (le_max_right d c)
  apply ((B).W.down_epic (le_max_left d c) (F X)).cancel.mp
  have ed {d b} (h : d ≤ b) :
      (U.flatten V P).arr ((A).W.down h X) = (B).W.down h (F X) :=
    (U.flatten V P).arr_down _ _
  conv_lhs =>
    erw [← ed, ← Emb.arr_seq, ← edge_down, funext hg, edge_down,
      Emb.arr_seq, ed, flatten_arr_eq]
  erw [← bedge_down, ← bedge_seq, ← bedge_down, ← bedge_seq, funext hg]

lemma flatten_bmat (X Y : (A).N) (f : (both).JarRaw R (F X) (F Y)) :
    (U.flatten V P).mat
        (U.bmat Q X Y (fun i =>
          (V i).bmat (P i) (hi i X) (hi i Y) (fun j => f ⟨i,j⟩))) =
      (both).bmat R (F X) (F Y) f := by
  apply coeff_ext
  intro d
  rw [← Emb.arr_coeff]
  exact U.flatten_arr_edge V P d d X Y (fun k => (R k).W.coeff (f k) d)

lemma flatten_central [∀ i j, (P i j).Central] :
    (U.flatten V P).Central := by
  intro t X
  apply coeff_ext
  intro d
  rw [← Emb.arr_coeff, coeff_scalar, coeff_scalar]
  exact U.flatten_arr_edge V P d d X X (fun _ => tau t _)

private lemma nest_move (d) (X : (A).N) (p : Raw U V P d X) (m : ∀ k, (R k).S.Move) :
    nest U V P d X (fun k => (R k).R.moveSb (m k) (p k)) =
      (A).R.moveSb (U.bmove Q (fun i => (V i).bmove (P i) (fun j => m ⟨i,j⟩)))
        (nest U V P d X p) := by
  unfold nest
  rw [← bsub_move]
  exact congrArg _ (funext fun i => (V i).bsub_move (P i) d (hi i X) _ _)

lemma flatten_move (m : ∀ k, (R k).S.Move) :
    (U.flatten V P).Move
      (U.bmove Q (fun i => (V i).bmove (P i) (fun j => m ⟨i,j⟩))) ((both).bmove R m) := by
  apply (whole U V P).move
  intro d X p
  obtain ⟨p,rfl⟩ := nest_surjective U V P d X p
  rw [← nest_move]
  simp only [spree, sp_nest]
  exact (both).bsub_move R d (F X) p m

end OAI.NumberTheory.Langlands.UFrame
