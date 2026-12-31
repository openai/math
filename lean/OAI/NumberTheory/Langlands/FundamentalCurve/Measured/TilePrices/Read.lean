module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices.Sound
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Realize

/-!
# Reading harmonic sections

Wide evaluations give readings with all naturality and smallness.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured

open CategoryTheory

variable {k : Type} [Field k] {R B C : CommAlgCat.{0} k} {P : Patch R} {A : Atlas R P}
  {s t u : P.Tile}

open Forms Sites Filter Topology
open scoped TensorProduct

namespace TilePrices

variable [Points k] [Uncountable k] [Points.HeightAPI k] [RatPSD.StepAction]
  (T : TilePrices A) {d : Deco B} {f : B ⟶ A.F s}
  {c : Deco C} {g : C ⟶ A.F t} {i : B ⟶ C}

variable [HaveOmega k]

/-- Value vector. -/
def raw (hf : Wide d f) (x : d.O) : T.H s := (T.exists_value hf x).choose

lemma value_raw (hf : Wide d f) (x : d.O) : T.Value f x (T.raw hf x) :=
  (T.exists_value hf x).choose_spec

lemma raw_realize (hf : Wide d f) (x : Expr d) :
    T.raw hf (Expr.realize x) = T.eval hf x :=
  Value.eq (T.value_raw hf _) hf rfl

lemma res_raw (hf : Wide d f) (h : t ≤ s) (hi : d.Hom c i) (hg : Wide c g)
    (sq : i ≫ g = f ≫ A.res h) (x) :
    T.res h (T.raw hf x) = T.raw hg (hi.omap x) :=
  Value.unique (Value.res (T.value_raw hf x) h hi sq) hg (T.value_raw hg _)

lemma raw_add (hf : Wide d f) (x y : d.O) :
    T.raw hf (x+y) = T.raw hf x + T.raw hf y := by
  apply T.eq_locally hf ((omega_locally x).and (omega_locally y))
  rintro t h a g hg sq ⟨⟨u,hu⟩,⟨v,hv⟩⟩
  let i := d.hom_push (toAway B a)
  change Expr.realize u = i.omap x at hu
  change Expr.realize v = i.omap y at hv
  rw [map_add]
  simp only [T.res_raw hf h i hg sq, map_add, ← hu, ← hv]
  rw [← map_add, raw_realize,raw_realize,raw_realize,map_add]

lemma raw_realize_act (hf : Wide d f) (a : Complexes B) (x : Expr d) :
    T.raw hf (d.act a (Expr.realize x)) = T.act f a (T.raw hf (Expr.realize x)) := by
  let re : Reals B := ⟨_,Complex.continuous_re.comp a.continuous⟩
  let im : Reals B := ⟨_,Complex.continuous_im.comp a.continuous⟩
  have e : a = toComplex re + Complex.I • toComplex im := ContinuousMap.ext (fun p => by
    change _ = (a p).re + Complex.I * (a p).im
    rw [mul_comm,Complex.re_add_im])
  rw [e,map_add,map_smul,map_add,map_smul,raw_realize,LinearMap.add_apply,LinearMap.smul_apply,
    raw_add,← Expr.realize_smul,← Expr.realize_smul,← Expr.realize_i,raw_realize,raw_realize,
    eval_smul,eval_i,eval_smul]
  rfl

lemma raw_act (hf : Wide d f) (a) (x : d.O) :
    T.raw hf (d.act a x) = T.act f a (T.raw hf x) := by
  apply T.eq_locally hf (omega_locally x)
  rintro t h b g hg sq ⟨u,hu⟩
  let i := d.hom_push (toAway B b)
  change Expr.realize u = i.omap x at hu
  rw [res_act,T.res_raw hf h i hg sq,T.res_raw hf h i hg sq,
    ← sq,act_comp,i.omap_act,← hu]
  exact T.raw_realize_act ..

/-- Linear reading. -/
def read (hf : Wide d f) : d.O →ₗ[ℂ] T.H s where
  toFun := T.raw hf
  map_add' := T.raw_add hf
  map_smul' a x := by
    have h := T.raw_act hf (algebraMap ℂ _ a) x
    rw [AlgHom.commutes,AlgHomClass.commutes] at h
    exact h

lemma read_realize (hf : Wide d f) (x : Expr d) :
    T.read hf (Expr.realize x) = T.eval hf x := T.raw_realize hf x

lemma read_symbol (hf : Wide d f) (x : Symbol d) :
    T.read hf (Symbol.realize x) = T.symbol hf x :=
  (T.read_realize hf (1 ⊗ₜ[ℚ] x)).trans (T.eval_one hf x)

lemma read_act (hf : Wide d f) (a) (x : d.O) :
    T.read hf (d.act a x) = T.act f a (T.read hf x) :=
  T.raw_act hf a x

lemma res_read (hf : Wide d f) (h : t ≤ s) (hi : d.Hom c i) (hg : Wide c g)
    (sq : i ≫ g = f ≫ A.res h) (x) :
    T.res h (T.read hf x) = T.read hg (hi.omap x) :=
  T.res_raw hf h hi hg sq x

lemma res_read_self (hf : Wide d f) (h : t ≤ s) (x) :
    T.res h (T.read hf x) = T.read (hf.res h) x := by
  simpa using T.res_read hf h d.hom_id (hf.res h) (by rw [Category.id_comp]) x

lemma map_read (hf : Wide d f) (hi : d.Hom c i) {g : C ⟶ A.F s} (hg : Wide c g)
    (sq : i ≫ g = f) (x) :
    T.read hf x = T.read hg (hi.omap x) := by
  simpa using T.res_read hf le_rfl hi hg (by rw [sq,A.id,Category.comp_id]) x

lemma tiny (hf : Wide d f) {x} (hx : d.Tiny x) :
    Tendsto (fun n => T.read hf (x n)) atTop (𝓝 0) := by
  obtain ⟨_,hb,N,r,hr,h⟩ := hx
  choose p hp using h
  apply pages hf hb hr p
  intro n i t h g sq
  rw [T.res_read hf h (d.hom_push _) ((hf.res h).away sq) sq]
  exact (congrArg _ (hp n i)).trans (T.read_realize ..)

lemma small (hf : Wide d f) {x} (hx : d.Small x) :
    Tendsto (fun n => T.read hf (x n)) atTop (𝓝 0) := by
  let v n := T.read hf (x n)
  let Q t (h : t ≤ s) := Tendsto (fun n => T.res h (v n)) atTop (𝓝 0)
  suffices Q s le_rfl by simpa [Q,v] using this
  apply hf.tile_locally hx Q
  · exact tendsto_const_nhds.congr (fun _ => Subsingleton.elim ..)
  · intro t l r h d hl hr
    have hd := (tendsto_zero_iff_norm_tendsto_zero.mp hl).add
      (tendsto_zero_iff_norm_tendsto_zero.mp hr)
    rw [add_zero] at hd
    apply squeeze_zero_norm _ hd
    intro n
    rw [← T.res_res h d.left,← T.res_res h d.right]
    exact T.norm_add_bound d _
  · intro t h a g hg sq ht
    dsimp only [Q,v]
    simp_rw [T.res_read hf h (d.hom_push _) hg sq]
    exact T.tiny hg ht

lemma reads (hf : Wide d f) (i : B ⟶ C) (g : C ⟶ A.F s)
    (sq : i ≫ g = f) :
    Reads i (T.act g) (T.put g) (T.read hf) where
  symbol x := by
    rw [T.read_realize,T.eval_one]
    simp only [put,LinearMap.comp_apply,← Phi.map_comp,sq]
    exact T.tendsto_symbol hf x
  coeff a x := by
    subst f
    rw [T.read_act,act_comp]
    rfl
  small := T.small hf

end TilePrices
end OAI.NumberTheory.Langlands.FundamentalCurve.Measured
