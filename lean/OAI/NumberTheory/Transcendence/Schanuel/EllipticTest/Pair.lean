module

public import OAI.NumberTheory.Transcendence.Schanuel.Return.GaussianGL
public import OAI.NumberTheory.Transcendence.Schanuel.Return.Rotation
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Geodesics
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Root

/-!
# Label spaces and vertical actions

A `Strand` records label spaces at each scale and a Gaussian matrix action.
We define products, equivalences and the action of return maps on states.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticTest

open Growth Circuit Return CAT
open scoped Alphabet unitInterval

variable {ι : Type} {B : ScaledFamily ι}

structure Strand (B : ScaledFamily ι) where
  X : ι → Type
  alphabet : ∀ i, Alphabet (X i)
  rot : ∀ i, GaussianGL →* Equiv.Perm (X i)

attribute [instance] Strand.alphabet

variable {S T U V : Strand B}

namespace Strand

/-- StateFamily states on a strand -/
abbrev At (S : Strand B) := StateFamily B S.X

abbrev hot (S : Strand B) : S.At := StateFamily.anchor B S.X 1

/-- Vertical action on the states. -/
abbrev act (S : Strand B) (i : ι) (g : GaussianGL) : B.arena i (S.X i) → B.arena i (S.X i) :=
  run (S.rot i g)

lemma isometry_act (S : Strand B) (i : ι) (g : GaussianGL) : Isometry (S.act i g) :=
  isometry_run _

/-- Vertical action of a return script. -/
abbrev repaint (p : RotationTree ι GaussianGL) (x : S.At) : S.At :=
  fun i => p.run i (S.act i) (x i)

lemma repaint_apply (p : RotationTree ι GaussianGL) (x : S.At) (i : ι) :
    repaint p x i = p.run i (S.act i) (x i) := rfl

/-- A script applied with any family of gates fixes the hot point. -/
lemma run_hot {Γ : Type} (p : RotationTree ι Γ) (i : ι) (g : Γ → Equiv.Perm (S.X i)) :
    p.run i (fun a => run (g a)) (S.hot i) = S.hot i := by
  refine p.run_prop (P := (· = S.hot i)) ?_ ?_ ?_ i rfl
  · intro a x hx
    rw [hx]
    exact (B.arena i).run_anchor _ _
  · intro t x y hx hy
    rw [hx, hy, chord_same]
  · intro f hf
    rw [show f = ContinuousMap.const _ (S.hot i) from ContinuousMap.ext hf, wCenter_const]

lemma repaint_hot (S : Strand B) (p : RotationTree ι GaussianGL) :
    repaint p S.hot = S.hot :=
  funext fun i => run_hot p i (S.rot i)

abbrev prod (S T : Strand B) : Strand B where
  X i := S.X i × T.X i
  alphabet i := inferInstance
  rot i := {
    toFun g := Equiv.prodCongr (S.rot i g) (T.rot i g)
    map_one' := by rw [map_one, map_one]; rfl
    map_mul' := fun _ _ => by rw [map_mul, map_mul]; rfl }

abbrev mate (x : S.At) (y : T.At) : (S.prod T).At := x.pack y

lemma hot_prod (S T : Strand B) : (S.prod T).hot = mate S.hot T.hot :=
  funext fun i => (B.arena i).anchor_prod ..

lemma mate_apply (x : S.At) (y : T.At) (i : ι) : mate x y i = x i ⊠ y i := rfl

lemma sq_mate (x x' : S.At) (y y' : T.At) :
    StateFamily.sq (mate x y) (mate x' y') = x.sq x' + y.sq y' := by
  simp only [StateFamily.sq, ← Scale.eval_add]
  exact B.eval_congr (.of_forall fun i => Nice.sq_pack (x i) (x' i) (y i) (y' i))

lemma d_mate_right (x x' : S.At) (y : T.At) :
    StateFamily.distRoot (mate x y) (mate x' y) = x.distRoot x' :=
  B.root.eval_congr (.of_forall fun i => dist_pack_right (x i) (x' i) (y i))

lemma d_mate_left (x : S.At) (y y' : T.At) :
    StateFamily.distRoot (mate x y) (mate x y') = y.distRoot y' :=
  B.root.eval_congr (.of_forall fun i => dist_pack_left (x i) (y i) (y' i))

/-- Chord, typed. -/
abbrev weft (x y : S.At) (t : I) : S.At := x.geo y t

lemma weft_self (x : S.At) (t : I) : weft x x t = x :=
  funext fun _ => chord_same ..

lemma weft_mate (x x' : S.At) (y y' : T.At) (t : I) :
    weft (mate x y) (mate x' y') t = mate (weft x x' t) (weft y y' t) :=
  funext fun i => chord_pack (x i) (x' i) (y i) (y' i) t

lemma run_pair {Γ X Y : Type} {A : StateSpace} (p : RotationTree ι Γ) (i : ι)
    (e : Γ → Equiv.Perm X) (f : Γ → Equiv.Perm Y) (x : A X) (y : A Y) :
    p.run i (fun g => run (Equiv.prodCongr (e g) (f g))) (x ⊠ y) =
      p.run i (fun g => run (e g)) x ⊠ p.run i (fun g => run (f g)) y := by
  -- As in Return/Apply.
  refine p.run_rel₃ (R := fun u v w => u = v ⊠ w) ?_ ?_ ?_ i rfl
  · rintro g _ v w rfl
    exact run_par (e g) (f g) v w
  · rintro t _ v w _ v' w' rfl rfl
    exact chord_pack v v' w w' t
  · intro u v w hu
    exact (PreservesInterpolation.wMap_pack.map v w u (fun z => (hu z).symm)).symm

lemma repaint_mate (p : RotationTree ι GaussianGL) (x : S.At) (y : T.At) :
    repaint p (mate x y) = mate (repaint p x) (repaint p y) :=
  funext fun i => run_pair p i (S.rot i) (T.rot i) (x i) (y i)

/-- Equivalence of strands -/
structure Zip (S T : Strand B) where
  perm : ∀ i, S.X i ≃ T.X i
  rotates : ∀ i g a, perm i (S.rot i g a) = T.rot i g (perm i a)

namespace Zip

abbrev send (e : Zip S T) (x : S.At) : T.At := fun i => run (e.perm i) (x i)

lemma hot (e : Zip S T) : e.send S.hot = T.hot :=
  funext fun i => (B.arena i).run_anchor (e.perm i) 1

lemma send_sq (e : Zip S T) (x y : S.At) :
    StateFamily.sq (e.send x) (e.send y) = x.sq y :=
  B.eval_congr (.of_forall fun i => congrArg (· ^ 2) (dist_run (e.perm i) (x i) (y i)))

lemma repaint_send (e : Zip S T) (p : RotationTree ι GaussianGL) (x : S.At) :
    repaint p (e.send x) = e.send (repaint p x) := by
  funext i
  symm
  -- As in Return/Apply.
  refine p.run_rel (actX := S.act i) (actY := T.act i)
    (R := fun u v => run (e.perm i) u = v) ?_ ?_ ?_ i rfl
  · rintro g u _ rfl
    rw [act, act, ← run_seq, ← run_seq]
    congr 1
    exact Equiv.ext (e.rotates i g)
  · rintro t u _ u' _ rfl rfl
    exact run_chord (e.perm i) u u' t
  · intro u v h
    exact (PreservesInterpolation.wMap_run (e.perm i)).map u v h

abbrev refl (S : Strand B) : Zip S S where
  perm _ := Equiv.refl _
  rotates _ _ _ := rfl

lemma refl_send (x : S.At) : (refl S).send x = x :=
  funext fun i => run_id (x i)

abbrev symm (e : Zip S T) : Zip T S where
  perm i := (e.perm i).symm
  rotates i g a := (e.perm i).symm_apply_eq.mpr (by rw [e.rotates, Equiv.apply_symm_apply])

lemma symm_send (e : Zip S T) (x : S.At) : e.symm.send (e.send x) = x :=
  funext fun i => run_inv (e.perm i) (x i)

abbrev trans (e : Zip S T) (f : Zip T U) : Zip S U where
  perm i := (e.perm i).trans (f.perm i)
  rotates i g a := by rw [Equiv.trans_apply, e.rotates, f.rotates]; rfl

lemma trans_send (e : Zip S T) (f : Zip T U) (x : S.At) :
    (e.trans f).send x = f.send (e.send x) :=
  funext fun i => run_seq (e.perm i) (f.perm i) (x i)

abbrev prod (e : Zip S U) (f : Zip T V) : Zip (S.prod T) (U.prod V) where
  perm i := Equiv.prodCongr (e.perm i) (f.perm i)
  rotates i g a := Prod.ext (e.rotates i g a.1) (f.rotates i g a.2)

lemma prod_send (e : Zip S U) (f : Zip T V) (x : S.At) (y : T.At) :
    (e.prod f).send (mate x y) = mate (e.send x) (f.send y) :=
  funext fun i => run_par (e.perm i) (f.perm i) (x i) (y i)

end Zip

/-- Equivalence of states via equivalence of strands -/
def Alike (x : S.At) (y : T.At) : Prop :=
  ∃ e : Zip S T, e.send x = y

namespace Alike

variable {x : S.At} {y : T.At} {z : U.At}

lemma refl (x : S.At) : Alike x x :=
  ⟨_, Zip.refl_send x⟩

lemma symm : Alike x y → Alike y x := by
  rintro ⟨e, rfl⟩
  exact ⟨_, e.symm_send x⟩

lemma trans : Alike x y → Alike y z → Alike x z := by
  rintro ⟨e, rfl⟩ ⟨f, rfl⟩
  exact ⟨_, e.trans_send f x⟩

lemma prod {x' : U.At} {y' : V.At} :
    Alike x x' → Alike y y' → Alike (mate x y) (mate x' y') := by
  rintro ⟨e, rfl⟩ ⟨f, rfl⟩
  exact ⟨_, e.prod_send f x y⟩

variable (x y z)

lemma swap : Alike (mate x y) (mate y x) :=
  ⟨⟨fun _ => Equiv.prodComm .., fun _ _ _ => rfl⟩,
    funext fun i => run_swap (x i) (y i)⟩

lemma assoc : Alike (mate (mate x y) z) (mate x (mate y z)) :=
  ⟨⟨fun _ => Equiv.prodAssoc .., fun _ _ _ => rfl⟩,
    funext fun i => run_assoc (x i) (y i) (z i)⟩

lemma shuffle (w : V.At) :
    Alike (mate (mate x y) (mate z w)) (mate (mate x z) (mate y w)) := by
  refine (assoc ..).trans (.trans (.prod (.refl x) ?_) (.symm (.assoc ..)))
  exact (assoc ..).symm.trans (.trans (.prod (.swap y z) (.refl w)) (.assoc ..))

end Alike

/-- A family of commuting gates, e.g. for a "horizontal" action -/
structure Tow (S : Strand B) (Γ : Type) where
  gate : ∀ i, Γ → Equiv.Perm (S.X i)
  comm : ∀ i a g, Commute (gate i a) (S.rot i g)

namespace Tow

variable {Γ : Type} (e : Tow S Γ)

abbrev pull (p : RotationTree ι Γ) (x : S.At) : S.At :=
  fun i => p.run i (fun a => run (e.gate i a)) (x i)

lemma pull_hot (p : RotationTree ι Γ) : e.pull p S.hot = S.hot :=
  funext fun i => run_hot p i (e.gate i)

abbrev pad (T : Strand B) : Tow (S.prod T) Γ where
  gate i a := Equiv.prodCongr (e.gate i a) (Equiv.refl _)
  comm i a g := Equiv.ext fun x =>
    Prod.ext (DFunLike.congr_fun (e.comm i a g).eq x.1) rfl

lemma pad_pull_hot (T : Strand B) (p : RotationTree ι Γ) (x : S.At) :
    (e.pad T).pull p (mate x T.hot) = mate (e.pull p x) T.hot := by
  funext i
  refine (run_pair p i (e.gate i) (fun _ => Equiv.refl _) (x i) (T.hot i)).trans ?_
  rw [run_hot]
  rfl

end Tow

end Strand

end OAI.NumberTheory.Transcendence.Schanuel.EllipticTest
