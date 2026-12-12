module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Godement
public import OAI.NumberTheory.Transcendence.Geo.Topos.ExactTool
public import OAI.NumberTheory.Transcendence.Geo.Cx.QisoLE

/-!
# Exactness of Godement cohomology

* Preservation of short exact sequences (even degreewise exactness),
  termwise lower bounds, quasi-isomorphisms, low vanishing and low
  quasi-isomorphisms, **without boundedness assumptions**.
* For sections on a sheaf U we can weaken stalk hypotheses to points
  meeting U (e.g. `qiso_onCochains`).

Method: each Godement step is a product on sections, hence preserves
various kinds of exactness; iterate by the stalk property as filtered
colimit of sections. Product totalization is also exact in the needed senses.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

variable {S : Site}

lemma Sh.often_hom (U : Sh S) {p} (x : U p) :
    Site.OftenChart p fun V => Nonempty ((S.yon V).Hom U) := by
  intro V y
  obtain ⟨W,z,i,w,s,hs,_⟩ := U.sheets.exists_good_over y x
  exact ⟨W,z,i,w,⟨⟨s,hs.map⟩⟩⟩

namespace CxSh

variable {A : CxSh S} {B : CxSh S} {C : CxSh S}

section

variable {X : S.pt → Cx} {Y : S.pt → Cx} {Z : S.pt → Cx}

lemma extractEval_bijective' (X : S.pt → Cx) (U : Sh S) (i) :
    Function.Bijective (fun s (x : Σ p, U p) => (extractEval X U x.1 x.2).f i s) :=
  (Equiv.piCurry (fun p (_ : U p) => (X p).E i)).symm.bijective.comp (extractEval_bijective X U i)

lemma extractEval_bijective_H' (X : S.pt → Cx) (U : Sh S) (i) :
    Function.Bijective (fun s (x : Σ p, U p) => (extractEval X U x.1 x.2).H i s) :=
  Cx.pi_bijective_H _ (extractEval_bijective' X U) i

lemma extractEval_bijective_H (X : S.pt → Cx) (U : Sh S) (i) :
    Function.Bijective (fun s p x => (extractEval X U p x).H i s) :=
  (Equiv.piCurry (fun p (_ : U p) => (X p).H i)).bijective.comp (extractEval_bijective_H' X U i)

variable (f : ∀ p, X p ⟶ₖ Y p) (g : ∀ p, Y p ⟶ₖ Z p)

lemma extractEval_stageMap (U : Sh S) (p) (x : U p) :
    (extractEval Y U p x).comp ((stageMap 0 f).onSection U) =
      (f p).comp (extractEval X U p x) :=
  congrArg (·.comp ((coind X).sectionEval U p x)) (extract_stageMap f p)

lemma test_coind (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f p).f i) ((g p).f i)) :
    t.Holds (((stageMap 0 f).onSection U).f i) (((stageMap 0 g).onSection U).f i) :=
  t.of_pi _ _ _ (extractEval_bijective' X U i) (extractEval_bijective' Y U i)
    (extractEval_bijective' Z U i)
    (fun x => (f x.1).f i) (fun x => (g x.1).f i)
    (fun x s => by simpa using Cx.Hom.congr_f (extractEval_stageMap f U x.1 x.2) s)
    (fun x s => by simpa using Cx.Hom.congr_f (extractEval_stageMap g U x.1 x.2) s)
    (fun x => h x.1 x.2)

lemma test_coind_app (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f p).f i) ((g p).f i)) (p) (x : U p) :
    t.Holds (((stageMap 0 f).app p).f i) (((stageMap 0 g).app p).f i) :=
  Hom.test_of_often _ _ t p i ((U.often_hom x).mono fun V ⟨k⟩ =>
    test_coind f g (S.yon V) t i fun q y => h q (k q y))

lemma test_stageMap_app (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f p).f i) ((g p).f i)) (n : ℕ) :
    ∀ p, U p → t.Holds (((stageMap n f).app p).f i) (((stageMap n g).app p).f i) := by
  induction n with
  | zero => exact test_coind_app f g U t i h
  | succ n ih => exact test_coind_app (stageMap n f).app (stageMap n g).app U t i ih

lemma test_stageMap (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f p).f i) ((g p).f i)) (n : ℕ) :
    t.Holds (((stageMap n f).onSection U).f i) (((stageMap n g).onSection U).f i) := by
  cases n with
  | zero => exact test_coind f g U t i h
  | succ n =>
    exact test_coind (stageMap n f).app (stageMap n g).app U t i
      (test_stageMap_app f g U t i h n)

lemma test_H_coind (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f p).H i) ((g p).H i)) :
    t.Holds (((stageMap 0 f).onSection U).H i) (((stageMap 0 g).onSection U).H i) :=
  t.of_pi _ _ _ (extractEval_bijective_H' X U i) (extractEval_bijective_H' Y U i)
    (extractEval_bijective_H' Z U i)
    (fun x => (f x.1).H i) (fun x => (g x.1).H i)
    (fun x s => by simpa using Cx.Hom.congr_H (extractEval_stageMap f U x.1 x.2) s)
    (fun x s => by simpa using Cx.Hom.congr_H (extractEval_stageMap g U x.1 x.2) s)
    (fun x => h x.1 x.2)

lemma test_H_coind_app (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f p).H i) ((g p).H i)) (p) (x : U p) :
    t.Holds (((stageMap 0 f).app p).H i) (((stageMap 0 g).app p).H i) :=
  Hom.test_H_of_often _ _ t p i ((U.often_hom x).mono fun V ⟨k⟩ =>
    test_H_coind f g (S.yon V) t i fun q y => h q (k q y))

lemma test_H_stageMap_app (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f p).H i) ((g p).H i)) (n : ℕ) :
    ∀ p, U p → t.Holds (((stageMap n f).app p).H i) (((stageMap n g).app p).H i) := by
  induction n with
  | zero => exact test_H_coind_app f g U t i h
  | succ n ih => exact test_H_coind_app (stageMap n f).app (stageMap n g).app U t i ih

lemma test_H_stageMap (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f p).H i) ((g p).H i)) (n : ℕ) :
    t.Holds (((stageMap n f).onSection U).H i) (((stageMap n g).onSection U).H i) := by
  cases n with
  | zero => exact test_H_coind f g U t i h
  | succ n =>
    exact test_H_coind (stageMap n f).app (stageMap n g).app U t i
      (test_H_stageMap_app f g U t i h n)

end

open Cx.Tower (vdeg)
open scoped Cx.Tower

namespace Hom

variable (f : A.Hom B) (g : B.Hom C)

lemma test_step (t : ExactTest) (i)
    (h : ∀ p, t.Holds ((f.app p).f i) ((g.app p).f i)) (n : ℕ) (p) :
    t.Holds (((f.step n).app p).f i) (((g.step n).app p).f i) :=
  test_stageMap_app f.app g.app (Sh.const S Unit) t i (fun q _ => h q) n p ()

lemma test_step_onSection (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f.app p).f i) ((g.app p).f i)) (n : ℕ) :
    t.Holds (((f.step n).onSection U).f i) (((g.step n).onSection U).f i) :=
  test_stageMap f.app g.app U t i h n

lemma test_H_step (t : ExactTest) (i)
    (h : ∀ p, t.Holds ((f.app p).H i) ((g.app p).H i)) (n : ℕ) (p) :
    t.Holds (((f.step n).app p).H i) (((g.step n).app p).H i) :=
  test_H_stageMap_app f.app g.app (Sh.const S Unit) t i (fun q _ => h q) n p ()

lemma test_H_step_onSection (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f.app p).H i) ((g.app p).H i)) (n : ℕ) :
    t.Holds (((f.step n).onSection U).H i) (((g.step n).onSection U).H i) :=
  test_H_stageMap f.app g.app U t i h n

end Hom
end CxSh

namespace Cx.Tower

variable {X : ℕ → Cx} {Y : ℕ → Cx} {Z : ℕ → Cx}
variable {T : Tower X} {U : Tower Y} {V : Tower Z}

lemma eval_family_bijective (T : Tower X) (i) :
    Function.Bijective (fun x : T.tot.E i => fun p => eval p x) :=
  ⟨fun _ _ h => tot_ext (congrFun h), fun x => ⟨T.pack x, funext (eval_pack x)⟩⟩

lemma Hom.test_tot (f : T.Hom U) (g : U.Hom V) (t : ExactTest) (i)
    (h : ∀ p, t.Holds ((f.app p).f (vdeg i p)) ((g.app p).f (vdeg i p))) :
    t.Holds (f.tot.f i) (g.tot.f i) :=
  t.of_pi _ _ _ (T.eval_family_bijective i) (U.eval_family_bijective i)
    (V.eval_family_bijective i) _ _ (fun p => f.eval_tot p) (fun p => g.eval_tot p) h

end Cx.Tower

namespace CxSh
variable {A : CxSh S} {B : CxSh S} {C : CxSh S}

open Cx.Tower (vdeg)
open scoped Cx.Tower

lemma cochainUnpack_qiso (A : CxSh S) (U : Sh S) :
    (A.cochainUnpack U).Qiso :=
  (A.cochainUnpack U).qiso_of_bijective (A.cochainUnpack_bijective U)

namespace Hom
variable (f : A.Hom B) (g : B.Hom C)

lemma test_onCochains (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → ∀ j ≤ i, t.Holds ((f.app p).f j) ((g.app p).f j)) :
    t.Holds ((f.onCochains U).f i) ((g.onCochains U).f i) :=
  (t.across _ _ _ (A.cochainUnpack_bijective U i) (B.cochainUnpack_bijective U i)
      (C.cochainUnpack_bijective U i)
      (Cx.Hom.congr_f (f.unpack_onCochains U))
      (Cx.Hom.congr_f (g.unpack_onCochains U))).mpr <|
    (f.cosimp.sec U).tower.test_tot (g.cosimp.sec U).tower t i fun n =>
      f.test_step_onSection g U t _ (fun p x => h p x _ (by vomega)) n

lemma test_god (t : ExactTest) (i)
    (h : ∀ p j, j ≤ i → t.Holds ((f.app p).f j) ((g.app p).f j)) (p) :
    t.Holds ((f.god.app p).f i) ((g.god.app p).f i) :=
  test_of_chart _ _ t i (fun U => f.test_onCochains g (S.yon U) t i fun q _ => h q) p

lemma unpack_onCochains_H (U : Sh S) (i x) :
    (B.cochainUnpack U).H i ((f.onCochains U).H i x) =
      (f.cosimp.sec U).tot.H i ((A.cochainUnpack U).H i x) := by
  simpa using Cx.Hom.congr_H (f.unpack_onCochains U) x

lemma test_H_onCochains_iff (U : Sh S) (t : ExactTest) (i) :
    t.Holds ((f.onCochains U).H i) ((g.onCochains U).H i) ↔
      t.Holds ((f.cosimp.sec U).tot.H i) ((g.cosimp.sec U).tot.H i) :=
  t.across _ _ _ (A.cochainUnpack_qiso U i) (B.cochainUnpack_qiso U i)
    (C.cochainUnpack_qiso U i)
    (f.unpack_onCochains_H U i) (g.unpack_onCochains_H U i)

lemma injective_onCochains_H (U : Sh S) (i)
    (hs : ∀ p, U p → ∀ j < i, Function.Surjective ((f.app p).H j))
    (hi : ∀ p, U p → ∀ j ≤ i, Function.Injective ((f.app p).H j)) :
    Function.Injective ((f.onCochains U).H i) :=
  (f.test_H_onCochains_iff (.id B) U .inj i).mpr <|
    (f.cosimp.sec U).tower.injective_tot_H i
      (fun n => f.test_H_step_onSection (.id B) U .surj _
        (fun p x => hs p x _ (by vomega)) n)
      (fun n => f.test_H_step_onSection (.id B) U .inj _
        (fun p x => hi p x _ (by vomega)) n)

lemma injective_god_H (i)
    (hs : ∀ p j, j < i → Function.Surjective ((f.app p).H j))
    (hi : ∀ p j, j ≤ i → Function.Injective ((f.app p).H j)) (p) :
    Function.Injective ((f.god.app p).H i) :=
  f.god.test_H_of_chart (.id _) .inj i
    (fun U => f.injective_onCochains_H (S.yon U) i (fun q _ => hs q) (fun q _ => hi q)) p

def QisoLE (b : ℤ) : Prop :=
  ∀ p, (f.app p).QisoLE b

lemma qisoLE_onCochains (U : Sh S) {b}
    (h : ∀ p, U p → (f.app p).QisoLE b) :
    (f.onCochains U).QisoLE b := by
  intro i hi
  apply (f.test_H_onCochains_iff (.id _) U .bij i).mpr
  exact (f.cosimp.sec U).tower.qisoLE_tot
    (fun n j hj => f.test_H_step_onSection (.id B) U .bij j (fun p x => h p x j hj) n) i hi

lemma qiso_onCochains (U : Sh S) (h : ∀ p, U p → (f.app p).Qiso) :
    (f.onCochains U).Qiso :=
  fun i => f.qisoLE_onCochains U (fun p x => (h p x).qisoLE i) i le_rfl

variable {f g}

lemma Qiso.qisoLE (h : f.Qiso) (b : ℤ) : f.QisoLE b :=
  fun p => (h p).qisoLE b

namespace QisoLE

variable {b : ℤ}

lemma mono (h : f.QisoLE b) {a} (e : a ≤ b) : f.QisoLE a := fun p => (h p).mono e

lemma comp (hg : g.QisoLE b) (hf : f.QisoLE b) : (g.comp f).QisoLE b :=
  fun p => (hg p).comp (hf p)

lemma cancel_left (hg : g.QisoLE b) (h : (g.comp f).QisoLE b) : f.QisoLE b :=
  fun p => (hg p).cancel_left (h p)

lemma cancel_right (hf : f.QisoLE b) (h : (g.comp f).QisoLE b) : g.QisoLE b :=
  fun p => (hf p).cancel_right (h p)

lemma step (h : f.QisoLE b) (n : ℕ) : (f.step n).QisoLE b :=
  fun p i hi => f.test_H_step (.id B) .bij i (fun q => h q i hi) n p

lemma onCochains (h : f.QisoLE b) (U : Sh S) : (f.onCochains U).QisoLE b :=
  f.qisoLE_onCochains U fun p _ => h p

lemma rg (h : f.QisoLE b) : f.rg.QisoLE b := h.onCochains _

lemma god (h : f.QisoLE b) : f.god.QisoLE b :=
  fun p i hi => f.god.bijective_H_of_chart i (fun U => h.onCochains (S.yon U) i hi) p

end QisoLE

namespace Qiso

lemma step (h : f.Qiso) (n : ℕ) : (f.step n).Qiso :=
  fun p i => f.test_H_step (.id B) .bij i (fun q => h q i) n p

lemma onCochains (h : f.Qiso) (U : Sh S) : (f.onCochains U).Qiso :=
  f.qiso_onCochains U fun p _ => h p

lemma rg (h : f.Qiso) : f.rg.Qiso := h.onCochains _

lemma god (h : f.Qiso) : f.god.Qiso :=
  fun p i => f.god.bijective_H_of_chart i (fun U => h.onCochains (S.yon U) i) p

end Qiso
end Hom

section

variable (A)

lemma cochains_H_zero (U : Sh S) (i)
    (h : ∀ p, U p → ∀ j ≤ i, Subsingleton ((A.stalk p).H j)) :
    Subsingleton ((A.cochains U).H i) :=
  ((Hom.id A).test_H_onCochains_iff (.id A) U .trivial i).mpr <|
    (A.cosimp.sec U).tower.exact_of_columns i fun n =>
      (Hom.id A).test_H_step_onSection (.id A) U .trivial _ (fun p x => h p x _ (by vomega)) n

lemma god_H_zero (i)
    (h : ∀ p j, j ≤ i → Subsingleton ((A.stalk p).H j)) (p) :
    Subsingleton ((A.god.stalk p).H i) :=
  (Hom.id A.god).test_H_of_chart (.id _) .trivial i
    (fun U => A.cochains_H_zero (S.yon U) i fun q _ => h q) p

lemma subsingleton_step (i) (h : ∀ p, Subsingleton ((A.stalk p).E i)) (n : ℕ) (p) :
    Subsingleton (((A.step n).stalk p).E i) :=
  (Hom.id A).test_step (.id A) .trivial i h n p

end

namespace IsGE

variable {b : ℤ}

lemma step (h : A.IsGE b) (n : ℕ) : (A.step n).IsGE b :=
  fun p i hi => A.subsingleton_step i (fun q => h q i hi) n p

lemma god (h : A.IsGE b) : A.god.IsGE b :=
  fun p i hi => (Hom.id A).test_god (.id A) .trivial i
    (fun q j hj => h q j (lt_of_le_of_lt hj hi)) p

lemma cochains (h : A.IsGE b) (U : Sh S) : (A.cochains U).IsGE b :=
  h.god.sectionCx U

lemma Rsections (h : A.IsGE b) : A.Rsections.IsGE b :=
  h.cochains _

end IsGE

lemma BoundedBelow.god (h : A.BoundedBelow) : A.god.BoundedBelow :=
  h.imp fun _ => IsGE.god

namespace ShortExact

variable {f : A.Hom B} {g : B.Hom C}

lemma of_chart (h : ∀ U,
    Cx.ShortExact (f.onSection (S.yon U)) (g.onSection (S.yon U))) :
    ShortExact f g := fun p => {
  inj := fun i => f.test_of_chart g .inj i (fun U => (h U).inj i) p
  exact := fun i => f.test_of_chart g .exact i (fun U => (h U).exact i) p
  surj := fun i => g.test_of_chart (.id C) .surj i (fun U => (h U).surj i) p }

lemma step_onSection (h : ShortExact f g) (n : ℕ) (U : Sh S) :
    Cx.ShortExact ((f.step n).onSection U) ((g.step n).onSection U) where
  inj i := f.test_step_onSection g U .inj i (fun p _ => (h p).inj i) n
  exact i := f.test_step_onSection g U .exact i (fun p _ => (h p).exact i) n
  surj i := g.test_step_onSection (.id C) U .surj i (fun p _ => (h p).surj i) n

lemma step (h : ShortExact f g) (n : ℕ) : ShortExact (f.step n) (g.step n) :=
  of_chart fun _ => h.step_onSection n _

lemma of_local_onCochains (U : Sh S) (h : ∀ p, U p → Cx.ShortExact (f.app p) (g.app p)) :
    Cx.ShortExact (f.onCochains U) (g.onCochains U) where
  inj i := f.test_onCochains g U .inj i (fun p x j _ => (h p x).inj j)
  exact i := f.test_onCochains g U .exact i (fun p x j _ => (h p x).exact j)
  surj i := g.test_onCochains (.id C) U .surj i (fun p x j _ => (h p x).surj j)

lemma onCochains (h : ShortExact f g) (U : Sh S) :
    Cx.ShortExact (f.onCochains U) (g.onCochains U) :=
  of_local_onCochains U fun p _ => h p

lemma rg (h : ShortExact f g) : Cx.ShortExact f.rg g.rg :=
  h.onCochains _

lemma god (h : ShortExact f g) : ShortExact f.god g.god :=
  of_chart fun _ => h.onCochains _

end ShortExact
end CxSh
end OAI.NumberTheory.Transcendence
