module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle.Vest
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Flat

/-!
# Bundles from GL-transport
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle

open CategoryTheory

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}

variable {ι j n : Type}

open scoped Matrix
open Pre


variable [Fintype ι] [DecidableEq ι] [Fintype j] [DecidableEq j] [Fintype n] [DecidableEq n]

def hem (T : TransLaw D (FrameGL ι)) : Vest D where
  obj X := Vector X ι
  res f v := Vector.shift (T.trans f) (Vector.pull f v)
  res_id _ := Vector.ext fun _ => by simp
  res_comp _ _ _ := Vector.ext fun _ => by simp
  res_add _ v w := map_add _ (Vector.pull _ v) (Vector.pull _ w)
  res_smul f c v := map_smul _ (c.comp (locMap f)) (Vector.pull f v)


variable (T : TransLaw D (FrameGL ι))

def hemRail (X : D.Test) : (hem T).Rail ι X where
  run f := Vector.shift (T.trans f)
  natural g f v := by
    change Vector.shift _ (Vector.pull _ _) = Vector.shift _ _
    apply Vector.ext
    intro x
    simp
    exact Matrix.mulVec_mulVec _ _ _

theorem hem_rank [IsSite D] : (hem T).Rank ι := by
  refine ⟨?_, fun _ => Locally.all fun _ _ => ⟨hemRail T _⟩⟩
  let a : ActOn (FrameGL ι) (ι → ℂ) := {
    ap x v := x.val *ᵥ v
    ap_one := Matrix.one_mulVec
    ap_mul _ _ _ := (Matrix.mulVec_mulVec ..).symm
    continuous := (Units.continuous_val.comp continuous_fst).matrix_mulVec continuous_snd
  }
  exact (cloth T a).up_sheafy.mpr (cloth_sheafy _ _)

@[ext] structure Needle (U : TransLaw D (FrameGL j)) where
  val (X : D.Test) : C(X.base.space,Matrix j ι ℂ)
  natural {X Y : D.Test} (f : X ⟶ Y) (x) :
    val X x * (T.trans f x).val = (U.trans f x).val * val Y (locMap f x)


def Needle.id : Needle T T :=
  ⟨fun _ => .const _ 1, fun _ _ => (Matrix.one_mul _).trans (Matrix.mul_one _).symm⟩

variable {T} {U : TransLaw D (FrameGL j)} {W : TransLaw D (FrameGL n)}

def Needle.comp (b : Needle U W) (a : Needle T U) : Needle T W where
  val X := ⟨fun x => b.val X x * a.val X x,
    (b.val X).continuous.matrix_mul (a.val X).continuous⟩
  natural f x := by
    simp only [ContinuousMap.coe_mk]
    rw [Matrix.mul_assoc,a.natural, ← Matrix.mul_assoc,b.natural, Matrix.mul_assoc]

def stitch (a : Needle T U) : (hem T).Hom (hem U) where
  app X := Vector.useMat (a.val X)
  natural {X Y} f (v : Vector Y ι) := Vector.ext fun x => by
    change (U.trans f x).val *ᵥ a.val Y (locMap f x) *ᵥ v.down (locMap f x) =
      a.val X x *ᵥ (T.trans f x).val *ᵥ v.down (locMap f x)
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,a.natural]

theorem stitch_id : stitch (.id T) = .id (hem T) := by
  apply Vest.Hom.ext
  funext X
  exact LinearMap.ext fun _ => Vector.ext fun _ => Matrix.one_mulVec _

theorem stitch_comp (b : Needle U W) (a : Needle T U) :
    stitch (b.comp a) = (stitch b).comp (stitch a) := by
  apply Vest.Hom.ext
  funext X
  exact LinearMap.ext fun _ => Vector.ext fun _ => (Matrix.mulVec_mulVec ..).symm

theorem stitch_bijective (T : TransLaw D (FrameGL ι)) (U : TransLaw D (FrameGL j)) :
    Function.Bijective (stitch (T := T) (U := U)) := by
  constructor
  · intro a b e
    apply Needle.ext
    funext X
    refine ContinuousMap.ext fun x => Vector.mxext x fun v => ?_
    let k (a : (hem T).Hom (hem U)) : Vector X j := a.app X v
    exact congrArg (fun a => (k a).down x) e
  intro p
  let m (X : D.Test) : Vector X ι →ₗ[Scalar X] Vector X j := p.app X
  let a : Needle T U := {
    val X := Vector.matrix (m X)
    natural := by
      intro X Y f x
      refine Vector.mxext (locMap f x) fun v => ?_
      rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Vector.app_eq]
      let w := Vector.shift (T.trans f) (Vector.pull f v)
      change Vector.matrix _ _ *ᵥ w.down x =
        (Vector.shift (U.trans f) (Vector.pull f (m Y v))).down x
      rw [← Vector.app_eq]
      have e : Vector.shift (U.trans f) (Vector.pull f (m Y v)) = m X w :=
        p.natural f v
      rw [e]
  }
  refine ⟨a, Vest.Hom.ext ?_⟩
  funext X
  exact LinearMap.ext fun v => Vector.ext fun x => (Vector.app_eq (m X) v x).symm

variable [IsSite D] {M : Vest D}

def hemIso (h : M.Rank ι) (p : h.torsor.Frame T) : (hem T).Iso M where
  app X := Vest.Rail.run (p.val X) (𝟙 X)
  natural := by
    intro X Y f (v : Vector Y ι)
    let r (X : D.Test) : M.Rail ι X := p.val X
    have e : (M.rails ι).res f (r Y) = (r X).act (T.trans f) := p.natural f
    have j := congrArg (fun q => Vest.Rail.run q (𝟙 X) (Vector.pull f v)) e
    change (r Y).run (𝟙 X ≫ f) _ =
      (r X).run _ (Vector.shift ((T.trans f).comp (locMap (𝟙 X))) _) at j
    rw [Category.id_comp,locMap_id] at j
    change M.res f ((r Y).run _ _) = _
    rw [(r Y).natural,Category.comp_id,j]
    rfl


attribute [local instance] metriz_frame in
theorem hem_essSurj {G : Type} [Group G] [TopologicalSpace G] {L : TransLaw D G}
    (u : Universal L) (h : M.FLF) :
    ∃ (n : ℕ) (φ : G →ₜ* FrameGL (Fin n)), Nonempty ((hem (L.push φ)).Iso M) := by
  obtain ⟨n,r⟩ := h.uniform (monoColor u)
  obtain ⟨φ,⟨p⟩⟩ := u.versal r.torsor
  exact ⟨n,φ,⟨hemIso r p⟩⟩

/-- Single-sheet dictionary. -/
def single (T : TransLaw D (FrameGL ι)) (U : TransLaw D (FrameGL j)) :
    Needle T U ≃ T.single.Hom U.single where
  toFun a := {
    val X := ⟨fun x _ => a.val X x,continuous_pi fun _ => (a.val X).continuous⟩
    natural f x _ := a.natural f x
  }
  invFun b := {
    val X := ⟨fun x => b.val X x (), (continuous_apply ()).comp (b.val X).continuous⟩
    natural f x := b.natural f x ()
  }
  left_inv _ := rfl
  right_inv _ := rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle
