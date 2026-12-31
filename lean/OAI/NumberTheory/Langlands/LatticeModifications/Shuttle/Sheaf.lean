module
import OAI.NumberTheory.Langlands.DG.TwHull
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.LeaguePlay
import OAI.NumberTheory.Langlands.Cuts.IntegralEuler
import OAI.NumberTheory.Langlands.DG.Pointwise

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Gauze
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.SunReturn

/-!
# Crops supplying ignition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG


open Functor Probe Pane

variable {ι : Type} {d : ι → ℕ} {m : ℤ} {r : Run ι m}
variable {S C : Type} [Category.{0} S] [Preadditive S] [Linear ℚ S]
variable [Category.{0} C] [Preadditive C] [Linear ℚ C]

/-- Extend stable through complexes. -/
lemma planted {P} (h : (cpx C).triCat.Stable P) (p : ∀ a, P ((cpx.ι _).obj a)) : ∀ X, P X :=
  tw.ι_gen _ h p

lemma planted_map (i : S ⥤ C) [i.Additive] {P} (h : (cpx C).triCat.Stable P)
    (p : ∀ a, P ((cpx.ι _).obj (i.obj a))) : ∀ X, P ((cpx.map i).obj X) :=
  planted (h.comap (cpx.map i).exact) (fun a => by
    change P (((cpx.ι S ⋙ (cpx.map i).h)).obj a)
    rw [cpx.ι_map]; exact p a)

/-- Families of cells and thresholds of goodness. -/
structure Crop (d : ι → ℕ) (r : Run ι m) (i : S ⥤ C) where
  cell : ℕ → C → Prop
  good : C → SubLine d r.patch → Prop
  seed a x : good (i.obj a) x
  top a x : (∀ j, r.floor j + r.slope ≤ x.level j) → good a x
  early n a : cell n a → ∃ y, (∀ j, y j < r.center (n+1) j) ∧ ∀ x, y ≤ x.level → good a x

namespace Crop

variable {i : S ⥤ C} (t : Crop d r i)

abbrev pantry (t : Crop d r i) : Pantry (cpx C).triCat :=
  ⟨fun n X => r.Hot n ∧ ∃ a, t.cell n a ∧
    X = (cpx C).triCat.shift ((cpx.ι _).obj a) (-r.degree (n+1))⟩

variable {M : DGCat.{0}}
variable {F : (cpx C ⇉ M).Obj}

def Order (F : (cpx C ⇉ M).Obj) : Prop :=
  ∀ n a, t.cell n a → ∀ b, ((∃ j, j < n ∧ t.cell j b) ∨ ∃ x, i.obj x = b) →
    Paired F ((cpx.ι _).obj a) ((cpx.ι _).obj b)

variable [i.Additive]

lemma Order.fresh [Stable M] [StrictifyLaw] {t : Crop d r i} (o : t.Order F)
    (Y : ℕ ⥤ (cpx S).Obj) :
    t.pantry.Fresh F ∧ t.pantry.FreshTo F (Y ⋙ (cpx.map i).h) := by
  constructor
  · rintro n k h _ _ ⟨_,a,x,rfl⟩ ⟨_,b,y,rfl⟩
    exact Matches.stable_shift (paired_stable ..).2
      (Matches.stable_shift (paired_stable ..).1 (o n a x b (.inl ⟨k,h,y⟩)) _) _
  · rintro n _ ⟨_,a,x,rfl⟩ k
    exact Matches.stable_shift (paired_stable ..).2
      (planted_map i (paired_stable ..).1
        (fun b => o n a x _ (.inr ⟨_,rfl⟩)) (Y.obj k)) _

variable {A B D : DGCat.{0}} [Stable A]
variable {Q : Price A.triCat} {P : B.Obj → Prop} {J : (A ⇉ B).Obj}
variable {Ω : D.Obj ⥤ (Probe.cat ℚ d A).Obj}
variable {L : (cpx C).Obj ⥤ D.Obj}
variable {G : M.Obj ⥤ (SubLine.cat d r.patch B).Obj}

-- For elaboration performance at definitional equalities through stacked diagrams.
set_option backward.isDefEq.lazyProjDelta false


/-- Comparison on the good-pair locus. -/
def Dawn (P : B.Obj → Prop) (X Y : C ⥤ SubLine d r.patch ⥤ B.Obj) : Prop :=
  (∀ a x, t.good a x → P ((X.obj a).obj x)) ∧ Nonempty (Gauze t.good X Y)

variable [Stable B]

lemma dawn [MoritaLaw] [Finite ι] [SubLine.TipAPI.{0}]
    (l : Lens P (𝟭 B.Obj))
    (high : ∀ X, P (J.h.obj X) → Q.High (-1) X)
    (sl : Rig L) (so : Rig Ω) (sg : Rig G)
    (da : t.Dawn P
      (cpx.ι _ ⋙ F.h ⋙ G ⋙ dial d r.patch B)
      (cpx.ι _ ⋙ L ⋙ Ω ⋙ ray d r.patch A ⋙ act J.h _)) (Y : ℕ ⥤ (cpx S).Obj) :
    t.pantry.Refund r Ω J L F G (Y ⋙ (cpx.map i).h) ∧
    t.pantry.Fit r Q Ω L := by
  constructor
  · let H := (L ⋙ Ω) ⋙ view d r.patch J
    have b : t.Dawn P ((cpx.ι _ ⋙ F.h ⋙ G) ⋙ dial d r.patch B)
        ((cpx.ι _ ⋙ H) ⋙ dial d r.patch B) := by
      unfold H view
      simp only [CategoryTheory.Functor.assoc,dial_restrict,ray_post]
      exact da
    let w j := r.floor j + r.slope
    have m : Summit (Set.Icc w r.ceiling) r.patch :=
      ⟨_,_,fun j => by unfold w Ramp.ceiling; linarith [r.up], le_rfl, fun _ h => h.2⟩
    obtain ⟨n,u,h⟩ := b.2.some.lift l (fun _ => global_view ..) b.1 m
      (Set.Icc_subset_Icc (fun _ => le_add_of_nonneg_right r.up.le) le_rfl)
      (fun a x d => t.top a x d.1)
    have f : Rig (F.h ⋙ G) := (Rig.enh _).comp sg
    have g : Rig H := (sl.comp so).comp ((Rig.enh _).comp (Rig.strict _))
    obtain ⟨v,c,e⟩ := f.liftCone g (cpx.control _) n u
    apply Pantry.refund_nat c
    · rintro k _ ⟨_,a,b,rfl⟩
      apply Matches.stable_shift (c.sunny _)
      obtain ⟨y,ly,p⟩ := t.early k a b
      rw [e]; exact ⟨_, ly, fun x k => h _ _ (p x k)⟩
    · exact fun k => planted_map i c.iso
        (fun a => by rw [e]; exact isIso_of_atV _ (fun x => h _ x (t.seed a x))) (Y.obj k)
  · rintro n _ ⟨hot,a,b,rfl⟩ x k z
    rw [min_eq_right hot]
    let tₓ : SubLine d r.patch := .mk _ x ⟨fun j => (r.floor_lt _ j).le.trans (k j),z⟩
    obtain ⟨y,ly,p⟩ := t.early n a b
    have good := p tₓ (fun j => (ly j).le.trans (k j))
    let H := L ⋙ Run.eval Ω x
    have h := high (H.obj ((cpx.ι _).obj a))
      (l.stays (da.2.some.atPair a tₓ good) (da.1 a tₓ good))
    have f : Rig H := sl.comp (so.comp (Rig.strict _))
    have b := (Q.high_shift_int (-r.degree (n+1))).mpr h
    rw [Int.cast_neg,add_comm] at b
    exact Q.high_iso b (f.exact.shift ..).some.symm

end Crop
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
