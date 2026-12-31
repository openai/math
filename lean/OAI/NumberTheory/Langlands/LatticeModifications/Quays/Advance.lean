module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quays.Traditional
public import OAI.NumberTheory.Langlands.LatticeModifications.Quays.Weld
public import OAI.AlgebraicGeometry.Langlands.Berk.CurvesAPI.CurveAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Harbor
public import OAI.NumberTheory.Langlands.AG.UltraCharted
import OAI.AlgebraicGeometry.Langlands.FrameSlope
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Microscope.Path
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints

/-!
# Potential from traditional comparison and tracking inputs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Quays

open AlgebraicGeometry.Langlands

open AG Space Wall Berk MulOpposite Sampling

variable {R : Roster} {S : Shape R} {O : Layer S}
  {Y : Wall.Deck O Empty} {D : Setting R} {r : Reading D O}
  {F : FieldOver R.toGround} {C : Scene S F}

/-- After shortening, arc tracks the BG (whenever the event occurs). -/
def Facing (ct : Y.Activation r C) : Prop :=
  ∀ {K : CFF.FunctionField R.k} {T : Finset K.Places}
    (g : BG Y.special K T) (j : Y.Chart g),
      j.OnShort ct fun a => ∀ d ∈ g.event r, Underway ct g a.Γ a.path.strings ∧
        ∀ z, ∃ f : C.Framed, f.strings = a.path.strings z ∧
          ct.root d f 0 = g.center (a.Γ.branch z).w

theorem advance [CurvesAPI] {ct : Y.Activation r C}
    (sig : Signals F Y.space) (face : Facing ct)
    {s : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {L : EPicR s.gd}
    (ring : Rings r L)
    {d : D.Stone} {b : EReal} {u : C.Strings → EReal}
    (h : Traditional ct s Z L d b u) :
    Potential ct s Z L d b u := by
  have rep : Stability.Represents R.k F.K := ⟨fun _ => F.norm_constant,F.approx⟩
  have : Curves F.K := (CurvesAPI.both rep R.periodic).1
  obtain ⟨c,hc⟩ := h.below
  refine ⟨h.below,h.location,?_,?_⟩
  · intro A _ _ _ _ _ _ hA a p hp red m x hx
    have he : d ∈ p.event r := by
      obtain ⟨z⟩ := Affinoid.nonempty_pt (A := A) F.K
      rw [← red z]
      exact ct.event ..
    have stat := stationary sig (ct := ct) (d := d) (p₀ := p) (v := a.tune)
      (fun z => ⟨0,1,_,p.act_one.trans (red z).symm⟩)
    obtain ⟨b',le,low⟩ := h.flat hA p hp he _ stat red x hx m
    simpa using Low.stopped (fun _ => hc _)
      ((HarmAt.const 0).wpshAt (hA.covered hx)) (by simpa using! low) le
  · intro K T g hg moving j m hm
    refine (face g j).mono ?_
    intro U δ a ha i he ρ hs hf q hq x hx
    obtain ⟨q₀,hq₀,b',le,low⟩ := h.sweep g hg moving i he ρ hs _ hf _ (ha _ he).1
      (ha _ he).2 x hx m hm
    have cx := hf.curve.covered (hf.inside hx)
    have pos : 0 ≤ ∑ w ∈ U, q₀ w := hq₀ ▸ (ring g hg ⟨_,he⟩ moving).le
    have h₀ := Low.stopped (fun _ => hc _) (a.Γ.wpsh_slope cx R.p R.periodic pos)
      low le
    have pos' : 0 ≤ ∑ w ∈ U, (q-q₀) w := by
      simpa only [Pi.sub_apply, Finset.sum_sub_distrib, sub_nonneg, hq₀]
    have h₁ := a.Γ.wpsh_slope cx R.p R.periodic pos'
    convert h₁.add h₀ using 1
    ext
    simp [CFF.Frame.slope, sub_mul, Finset.sum_sub_distrib, ← add_sub_assoc]

/-- Harbor furnishes analytic arcs. -/
lemma yard {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid F.K A] [Nontrivial A] {u : C.Path A} {b : ℝ} {n : ℕ}
    (h : u.Harbor b n) : Yard u.strings := by
  classical
  obtain ⟨cover,film⟩ := Microscope.harbor_frame h
  choose area dom using cover.domain
  choose v hv using film
  let x (j) : Aisle C A := ⟨area j, (cover.B j).toAffinoidAlg, cover.f j, dom j, v j⟩
  let s := Set.finite_range x
  refine ⟨s.toFinset,?_⟩
  simp only [Set.Finite.mem_toFinset, Set.forall_mem_range]
  refine ⟨?_, fun j z i => congrFun ((hv j).point z).symm i, ?_⟩
  · intro p
    obtain ⟨j,y,rfl⟩ := cover.covers p
    exact ⟨x j, Set.mem_range_self _, (dom j).mem y⟩
  · intro j k Q f g e i
    obtain ⟨_,tr,_⟩ := (hv j).overlap (hv k) f g e
    refine ⟨_, tr.act i, fun b hb =>
      Tags.Framed.act_injective ((v j).map f i) Witt.Frame.algebraMap_injective ?_⟩
    exact hb.trans (tr.act i).symm

/-- Use classical tracking, harbor, and compatibility to get spectral tracking. -/
lemma facing_of
    (sig : Signals F Y.space) {ct : Y.Activation r C}
    (compat : ∀ d (f f' : C.Framed), f.strings = f'.strings →
      Reach (ct.root d f 0) (ct.root d f' 0))
    (tracks : ∀ {K : CFF.FunctionField R.k} {T : Finset K.Places}
      (g : BG Y.special K T) (j : Y.Chart g),
      j.OnShort ct fun a =>
        (∃ b N, a.path.Harbor b N) ∧ ∀ d ∈ g.event r, ∀ z,
          ∃ f : C.Framed, f.strings = a.path.strings z ∧
            ct.root d f 0 = g.center (a.Γ.branch z).w) :
    Facing ct := by
  intro K T g j
  refine ((tracks g j).and .conditions).mono ?_
  rintro U δ a ⟨⟨⟨b,N,harbor⟩,track⟩,nonempty,-⟩ d he
  refine ⟨⟨a.sub,nonempty,yard harbor,?_⟩, track d he⟩
  intro x hx
  refine beacon sig a.sub _ _ (d := d) fun z => ⟨0,?_⟩
  obtain ⟨f,hf,hr⟩ := track d he (z.comp x.map)
  change Reach (g.center (a.Γ.branch (z.comp x.map)).w) _
  rw [← hr]
  exact compat d _ _ (hf.trans (funext (hx z)))

open AG _root_.CategoryTheory

private lemma factor {A B D : CommAlgCat.{0} R.k} (f : A ⟶ B) (s : A ⟶ D)
    (sur : Function.Surjective f.hom) (ker : RingHom.ker f.hom ≤ RingHom.ker s.hom) :
    ∃ g, s = f ≫ g := by
  refine ⟨CommAlgCat.ofHom (f.hom.liftOfSurjective sur s.hom ker), ?_⟩
  ext
  exact (f.hom.liftOfSurjective_apply sur s.hom ker _).symm

lemma signals [UltraCharted R.k] {X : Space R.k}
    (h : Charted X) : Signals F X where
  realize {J} u p := by
    let U : UFrame J := ⟨u⟩
    have vc : VClosed F.ring := show VClosed (integers F.K) from VClosed.of_frac F.K
    obtain ⟨_,x,-,hx⟩ := (h.repExact U vc).realize p
    exact ⟨_,hx⟩
  equal {J} u {x y} he := by
    let U : UFrame J := ⟨u⟩
    let f := U.ult R.home
    let s := spec u (R := R)
    have sur : Function.Surjective f.hom := U.cls_surjective
    have ker : RingHom.ker f.hom ≤ RingHom.ker s.hom := fun p hp =>
      (spec_iff u _).mpr (U.cls_eq.mp hp)
    obtain ⟨g,fac⟩ := factor f s sur ker
    have vc : VClosed R.home := VClosed.field R.k
    unfold s at fac
    have hx : U.Rep (X.map f x) (fun i => X.map (proj _ i) y) := ⟨x,rfl,.of_forall he⟩
    have hy : U.Rep (X.map f y) (fun i => X.map (proj _ i) y) := ⟨y,rfl,.of_forall fun _ => rfl⟩
    rw [fac, X.map_comp, X.map_comp,
      ((h.repExact U vc).eq_iff hx hy).mpr .rfl]

end OAI.NumberTheory.Langlands.LatticeModifications.Quays
