module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rig.Solo
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionFormBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor

/-!
# Why the fresh diagonal misses old torsion

Follow a torsion object from the old scene. Degree is positive length there,
so measures loss on passing to a subobject (acting by a negative line).
Motion in the new axis keeps the object fixed up to iso; hence translating
the line does not change the loss. But losses are superadditive for disjoint profiles,
and by compact support we can always have a disjoint translate.
As total loss is bounded, there can be no loss at all.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rig

open scoped Ac
open ArithmeticIntersections Arith FundamentalCurve Vertical Tower

section
variable {R : Arith} (u v w : R.UnitForm)

/-- Degree loss acting with a negative line. -/
def loss (X : R.C) (u : R.UnitForm) : ℝ := R.deg (reduce u X)

lemma loss_eq (X) : loss X u = R.deg X - R.deg (u.eclipse (⊤ : Sb X)).obj := by
  have h := R.deg_exact ((red u).app X).short_factor
  rw [red_ker, (red_epic _ _).range, R.deg_top] at h
  unfold loss
  change R.deg X = _ at h
  linarith

lemma loss_le (X) [IsTorsion X] : loss X u ≤ R.deg X := by
  rw [loss_eq]
  exact sub_le_self _ (R.deg_nonneg _)

lemma dry (X) [IsTorsion X] (h : loss X u ≤ 0) : IsZeroA (reduce u X) := by
  have : IsTorsion (reduce u X) := by
    change IsTorsion (_ ⊗ₒ X)
    infer_instance
  exact by_contra fun ne => (R.deg_pos ne).not_ge h

lemma loss_disjoint (X) [IsTorsion X]
    (hu : u ≤ 0) (hv : v ≤ 0) (join : IsLUB {u,v} 0) (meet : IsGLB {u,v} w) :
    loss X u + loss X v ≤ loss X w := by
  have j : u.eclipse (⊤ : Sb X) ⊔ v.eclipse ⊤ = ⊤ := by
    have a : R.unit.shadow u ⊔ R.unit.shadow v = ⊤ :=
      (R.unit.shadow_lub hu hv join).symm.trans R.unit.shadow_self
    unfold Form.eclipse
    rw [← Mor.push_sup, ← Sb.sup_tensor, a, Sb.top_tensor_top, Mor.push_top,
      (tLUnit X).hom_epic.range]
  have k : w.eclipse (⊤ : Sb X) ≤ u.eclipse ⊤ ⊓ v.eclipse ⊤ := by
    unfold Form.eclipse
    rw [R.unit.shadow_glb hu hv meet]
    exact le_inf ((Mor.push_mono _) (Sb.tensor_mono inf_le_left le_rfl))
      ((Mor.push_mono _) (Sb.tensor_mono inf_le_right le_rfl))
  rw [loss_eq, loss_eq, loss_eq]
  have e := R.deg_sup_add_deg_inf (u.eclipse (⊤ : Sb X)) (v.eclipse ⊤)
  rw [j, R.deg_top] at e
  have d := R.deg_strictMono.monotone k
  linarith

end

theorem maps {R R' : Arith} (f : TMap R R') (u : R.UnitForm) (h : u ≤ 0) :
    MapsIdeal u (f.unitForm u) f.c := by
  have w := (f.form_mono h).trans_eq (f.form_bundle R.unit)
  have sh : f.tc.unit.hom.push (R'.unit.shadow (f.unitForm u)) =
      (f.bundle R.unit).shadow (f.form u) := by
    erw [TMap.unitForm,
      ← Bundle.push_shadow (f.bundle R.unit) w R'.unit f.tg.unit.symm _ f.unit_inv,
      ← Mor.seq_push, IsoA.inv_hom, Mor.aid_push]
  intro X
  erw [Form.eclipse, Form.eclipse, f.exactC.sub_push,
    f.cT.sub_tensor f.exactC.rightExact, ← f.cT.lunit X,
    Mor.seq_push, Mor.seq_push, Sb.push_tensor, Mor.aid_push, sh,
    f.sub_shadow R.unit h, AF.sub_top]
  rfl

variable [Serre.Available.{0}]
  {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas} [A.Valid]
  {I J : Type} [Finite I] [Finite J] {x : I} {y : J}

variable (D : Rig A)

lemma unique {m : Move T x y} {f g} (hf : D.Tracks m f) (hg : D.Tracks m g) :
    Nonempty (f.Iso g) :=
  ((D.good.scene _ _ _).rigid f g
    (fun _ p => Screen.see_injective _ ((hf.cut p).trans (hg.cut p).symm))
    (fun i => (hf.line i).trans (hg.line i).symm)).1

abbrev soloLine (x : I) (p) := (D.scene (some x)).line (solo T x p)

lemma solo_nonpos (x : I) (p) : D.soloLine x p ≤ 0 := by
  rw [← (D.ok _).lines.zero]
  exact ((D.ok _).lines.le_iff _ _).mpr fun i =>
    Filter.Eventually.of_forall ((solo T x p).negative (by simp) i)

variable (X : (D.scene x).R.C)

/-- A motion of the new axis fixes the old object. -/
lemma sway_fixed {z f} (hf : D.Tracks (sway T x z) f) :
    Nonempty (IsoA (f.c ((D.fresh x).c X)) ((D.fresh x).c X)) := by
  have t := D.tracks (add I) (x := x) rfl
  have s := t.seq hf
  rw [sway_after] at s
  exact ⟨(D.unique s t).some.c.app X⟩

lemma sway_loss (p z) :
    loss ((D.fresh x).c X) (D.soloLine x p) =
    loss ((D.fresh x).c X) (D.soloLine x (p.right z)) := by
  obtain ⟨f,hf⟩ : ∃ f, D.Tracks (sway T x z) f := (D.good.lifts _ _ _).map
  have e : f.unitForm (D.soloLine x p) = D.soloLine x (p.right z) :=
    (hf.line _).trans (congrArg _ (sway_solo ..))
  have i := maps f.toTMap _ (D.solo_nonpos x p)
  rw [e] at i
  obtain ⟨b,_⟩ := i.compare f.exactC
  let a := (b.app ((D.fresh x).c X)).trans ((reduce _).iso (D.sway_fixed X hf).some)
  refine Eq.trans ?_ ((D.scene _).R.deg_iso a)
  rw [AF.seq_obj, hf.deg, sway_factor, one_mul]
  rfl

omit [Serre.Available] in
private lemma double_trick {ι : Type} (g : ι → ℝ) (b : BddAbove (Set.range g))
    (d : ∀ p, ∃ q, g p + g p ≤ g q) (p) : g p ≤ 0 := by
  have : Nonempty ι := ⟨p⟩
  have : ⨆ i, g i ≤ (⨆ i, g i)/2 := ciSup_le fun i => by
    obtain ⟨q,h⟩ := d i
    linarith [le_ciSup b q]
  linarith [le_ciSup b p]

theorem fresh_loss [IsTorsion X] (p) :
    loss ((D.fresh x).c X) (D.soloLine x p) ≤ 0 := by
  have := map_tors (D.fresh x).toMap X
  refine double_trick (fun p => loss _ (D.soloLine x p))
    ⟨(D.scene _).R.deg ((D.fresh x).c X), ?_⟩ ?_ p
  · rintro _ ⟨q,rfl⟩
    exact loss_le _ _
  · intro r
    obtain ⟨z,h⟩ := translate T r
    refine ⟨r ⊔ r.right z, ?_⟩
    nth_rw 1 [D.sway_loss X r z]
    rw [add_comm]
    apply loss_disjoint _ _ _ _ (D.solo_nonpos _ _) (D.solo_nonpos _ _)
    · have j := (D.ok (some x)).lines.lub (solo T x r) (solo T x (r.right z))
      rw [solo_disjoint _ _ _ h, (D.ok _).lines.zero] at j
      exact j
    · unfold soloLine
      rw [solo_pair]
      exact (D.ok _).lines.glb ..

theorem clean (x : I) (p) :
    Clean (D.fresh x).toMap (D.soloLine x p) p.mass where
  nonpos := D.solo_nonpos _ _
  depth := ((D.ok _).lines.weight _).trans (solo_weight ..)
  dry Y _ :=
    have := map_tors (D.fresh x).toMap Y
    dry _ _ (D.fresh_loss Y p)

theorem ideal (p) {e : I ↪ J} (he : e x = y) :
    MapsIdeal (D.soloLine x p) (D.soloLine y p) (D.raise _ (extra_maps he)).c := by
  have i := maps (D.raise _ (extra_maps he)).toTMap _ (D.solo_nonpos x p)
  unfold soloLine at i
  rw [(D.tracks _ (extra_maps he)).line, extra_solo T p he] at i
  exact i

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rig
